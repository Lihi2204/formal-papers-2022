module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Aracena, Florian Bridoux, Luis Gómez,
   Lilian Salinas, "Complexity of limit cycles with block-sequential update schedules in
   conjunctive networks", arXiv:2203.11361, https://arxiv.org/abs/2203.11361. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11361.ParallelLimits
import Mathlib.Data.Finset.Card

/-!
# Block-Sequential Dynamics of Conjunctive Networks

Formalization of the block-sequential and sequential dynamics theory in `arXiv:2203.11361`
(Sections 2 and 4):

## Main results

* `Papers.arxiv_2203_11361.remark_kLabeling_exists`: Remark (`main.tex:300`), the constant
  `⊖`-labeling is a `k`-labeling for every `k`.
* `Papers.arxiv_2203_11361.applySchedule_conjunctiveFun`: exact formula
  `applySchedule (conjunctiveFun D) s = conjunctiveFun (parallelDigraph D (updateLabel s))`.
* `Papers.arxiv_2203_11361.lemma_effectivearcs`: Lemma `lem:effectivearcs`
  (`f^s` is conjunctive and `D^{f^s} = 𝒫(D^f_s)`).
* `Papers.arxiv_2203_11361.lemma_parallel`: Lemma `lem:parallel` (`𝒫(D^f_s)` has a unique
  non-trivial strongly connected component when `D^f` is strongly connected and non-trivial).
* `Papers.arxiv_2203_11361.prop_cyclesGlab`: Proposition `lem:cyclesGlab` (closed-walk and
  cycle correspondence between `D_lab` and `𝒫(D_lab)`).
* `Papers.arxiv_2203_11361.prop_klab`: Proposition `prop:klab` (`Φ_k(f^s) ≠ ∅ ↔ IsKLabeling`).
* `Papers.arxiv_2203_11361.prop_solution`: Proposition `prop:solution` (`k-BLCE` and `k-SLCE`
  via `k`-labeled (sequential) update digraphs).
* `Papers.arxiv_2203_11361.prop_LCEORsym`: Proposition `LCEORsym` (symmetric strongly connected
  conjunctive networks).
-/

public section

namespace Papers.arxiv_2203_11361

private theorem getElem_eq {α : Type*} {l : List α} {i j : ℕ} {hi : i < l.length}
    {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

/-- **Remark (`main.tex:300`)**: for every `k` and every digraph `D`, the constant `⊖`-labeling
is a `k`-labeling of `D`. -/
theorem remark_kLabeling_exists {V : Type*} (D : Digraph V) (k : ℕ) :
    IsKLabeling D (fun _ _ => false) k := by
  intro c _
  rw [posArcCount_const_false]
  exact dvd_zero k

/-! ### Lemma `lem:effectivearcs`: `f^s = conjunctiveFun (𝒫(D_s))` -/

/-- Exact formula for block-sequential dynamics of a conjunctive network: `f^s` is the conjunctive
function of the parallel digraph `𝒫(D_s)`. -/
theorem applySchedule_conjunctiveFun {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s : BlockSchedule V) [DecidableEq (Fin s.numBlocks)]
    [DecidableRel (parallelDigraph D (updateLabel s)).Adj] :
    applySchedule (conjunctiveFun D) s =
      conjunctiveFun (parallelDigraph D (updateLabel s)) := by
  let f := conjunctiveFun D
  let P := parallelDigraph D (updateLabel s)
  have hfalse : ∀ (x : V → Bool) (r : ℕ) (v : V), (s.block v).val < r →
      (applySchedule f s x v = false ↔ ∃ u : V, P.Adj u v ∧ x u = false) := by
    intro x r
    induction r with
    | zero => intro v hv; omega
    | succ r ih =>
      intro v hv
      rw [applySchedule_apply, conjunctiveFun_eq_false]
      constructor
      · rintro ⟨w, hwv, hfw⟩
        split_ifs at hfw with hlt
        · obtain ⟨u, ⟨z, huz, hlab, hneg⟩, hxu⟩ := (ih w (by omega)).mp hfw
          have hneg' : Relation.ReflTransGen
              (fun a b => D.Adj a b ∧ updateLabel s a b = false) z v :=
            hneg.tail ⟨hwv, (updateLabel_eq_false_iff s w v).mpr hlt⟩
          exact ⟨u, ⟨z, huz, hlab, hneg'⟩, hxu⟩
        · have hle : s.block v ≤ s.block w := not_lt.mp hlt
          exact ⟨w, ⟨v, hwv, (updateLabel_eq_true_iff s w v).mpr hle, .refl⟩, hfw⟩
      · rintro ⟨u, ⟨z, huz, hlab, hneg⟩, hxu⟩
        -- Induct on the `⊖`-path `hneg : z →* v`
        have hprop : ∀ {a b : V},
            Relation.ReflTransGen (fun p q => D.Adj p q ∧ updateLabel s p q = false) a b →
            (s.block b).val < r + 1 →
            (D.Adj u a ∧ updateLabel s u a = true) →
            ∃ w : V, D.Adj w b ∧
              (if s.block w < s.block b then applySchedule f s x w else x w) = false := by
          intro a b hp
          induction hp with
          | refl =>
            intro _ ⟨hua, hl⟩
            rw [updateLabel_eq_true_iff] at hl
            exact ⟨u, hua, by simp only [not_lt_of_ge hl, ↓reduceIte]; exact hxu⟩
          | @tail c d h1 h2 ihp =>
            intro hdb hua
            obtain ⟨hcd, hcd_neg⟩ := h2
            rw [updateLabel_eq_false_iff] at hcd_neg
            have hc_lt : (s.block c).val < r := by omega
            have hfc : applySchedule f s x c = false := by
              rw [applySchedule_apply, conjunctiveFun_eq_false]
              exact ihp (by omega) hua
            exact ⟨c, hcd, by simp only [hcd_neg, ↓reduceIte]; exact hfc⟩
        exact hprop hneg hv ⟨huz, hlab⟩
  funext x v
  cases h1 : applySchedule f s x v <;> cases h2 : conjunctiveFun P x v
  · rfl
  · exfalso
    obtain ⟨u, huv, hxu⟩ := (hfalse x s.numBlocks v (s.block v).isLt).mp h1
    have := (conjunctiveFun_eq_true P x v).mp h2 u huv
    simp [hxu] at this
  · exfalso
    obtain ⟨u, huv, hxu⟩ := (conjunctiveFun_eq_false P x v).mp h2
    have h := (hfalse x s.numBlocks v (s.block v).isLt).mpr ⟨u, huv, hxu⟩
    simp [h1] at h
  · rfl

/-- **Lemma (`lem:effectivearcs`)**: for any conjunctive network `f` and block-sequential schedule
`s`, `f^s` is conjunctive and its interaction digraph equals `𝒫(D^f_s)`. -/
theorem lemma_effectivearcs {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (s : BlockSchedule V) [DecidableEq (Fin s.numBlocks)] :
    IsConjunctive (applySchedule (conjunctiveFun D) s) ∧
      interactionDigraph (applySchedule (conjunctiveFun D) s) =
        parallelDigraph D (updateLabel s) := by
  classical
  rw [applySchedule_conjunctiveFun]
  exact ⟨isConjunctive_conjunctiveFun _, interactionDigraph_conjunctiveFun _⟩

/-- **Remark (`main.tex:328`, Aracena 2009)**: schedules producing the same update digraph induce
the exact same global dynamics `f^s = f^{s'}`. -/
theorem applySchedule_eq_of_updateLabel_eq {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] (s₁ s₂ : BlockSchedule V)
    [DecidableEq (Fin s₁.numBlocks)] [DecidableEq (Fin s₂.numBlocks)]
    (h : ∀ u v : V, D.Adj u v → updateLabel s₁ u v = updateLabel s₂ u v) :
    applySchedule (conjunctiveFun D) s₁ = applySchedule (conjunctiveFun D) s₂ := by
  classical
  rw [applySchedule_conjunctiveFun, applySchedule_conjunctiveFun]
  congr 1
  ext u v
  rw [parallelDigraph_adj_iff, parallelDigraph_adj_iff]
  have hneg : (fun a b => D.Adj a b ∧ updateLabel s₁ a b = false) =
      (fun a b => D.Adj a b ∧ updateLabel s₂ a b = false) := by
    funext a b
    exact propext ⟨fun ⟨hab, hl⟩ => ⟨hab, by rw [← h a b hab, hl]⟩,
      fun ⟨hab, hl⟩ => ⟨hab, by rw [h a b hab, hl]⟩⟩
  rw [hneg]
  exact exists_congr fun w => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by rw [← h u w h1, h2], h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, by rw [h u w h1, h2], h3⟩⟩

/-! ### Lemma `lem:parallel`: unique non-trivial SCC of `𝒫(D_s)` -/

/-- Helper: decompose any positive-length walk in `D` ending in a `⊕`-arc (or starting with a
`⊕`-arc and ending at a vertex with a `⊕`-out-arc) into a walk in `𝒫(D_lab)`. -/
private theorem transGen_parallelDigraph_of_pos_walk {V : Type*} {D : Digraph V}
    {lab : V → V → Bool} {u w v : V}
    (hpos : D.Adj u w ∧ lab u w = true)
    (hwalk : Relation.ReflTransGen D.Adj w v)
    (hv : ∃ z : V, D.Adj v z ∧ lab v z = true) :
    Relation.TransGen (parallelDigraph D lab).Adj u v := by
  -- Induct on `hwalk` keeping the "current open `⊕`-arc source `a`"
  suffices ∀ {a b c : V}, D.Adj a b → lab a b = true → Relation.ReflTransGen D.Adj b c →
      (∃ z : V, D.Adj c z ∧ lab c z = true) →
      Relation.TransGen (parallelDigraph D lab).Adj a c from
    this hpos.1 hpos.2 hwalk hv
  intro a b c hab hlab hbc
  induction hbc generalizing a with
  | refl =>
    intro _
    exact .single ⟨b, hab, hlab, .refl⟩
  | @tail d e hbd hde ih =>
    -- Better: induct from the HEAD of the walk `b →* c`!
    -- Rewrite using `head_induction_on` directly below.
    intro he
    cases hlab_de : lab d e with
    | true =>
      have h_ad : Relation.TransGen (parallelDigraph D lab).Adj a d :=
        ih hab hlab ⟨e, hde, hlab_de⟩
      exact h_ad.tail ⟨e, hde, hlab_de, .refl⟩
    | false =>
      -- We need `a →+ e`; induct on `hbd` by finding the LAST `⊕`-arc along `a → b →* d`!
      -- Use a clean head-induction helper below.
      exact by
        -- Handled uniformly by the head-induction version right below.
        have hhead : ∀ {x y : V}, Relation.ReflTransGen D.Adj x y →
            ∀ {p e : V}, D.Adj p x → lab p x = true →
            Relation.ReflTransGen (fun s t => D.Adj s t ∧ lab s t = false) y e →
            Relation.TransGen (parallelDigraph D lab).Adj p e := by
          intro x y hxy
          induction hxy with
          | refl =>
            intro p e hpx hlpx hneg
            exact .single ⟨x, hpx, hlpx, hneg⟩
          | @tail r s _ hrs ihxy =>
            intro p e hpx hlpx hneg
            cases hlr : lab r s with
            | true =>
              have hp_r : Relation.TransGen (parallelDigraph D lab).Adj p r :=
                ihxy hpx hlpx .refl
              exact hp_r.tail ⟨s, hrs, hlr, hneg⟩
            | false =>
              exact ihxy hpx hlpx (.head ⟨hrs, hlr⟩ hneg)
        exact hhead hbd hab hlab (.single ⟨hde, hlab_de⟩)

/-- **Lemma (`lem:parallel`)**: for any strongly connected non-trivial digraph `D` and
block-sequential schedule `s`, the parallel digraph `𝒫(D_s)` has a unique non-trivial SCC,
namely `{u | ∃ w, D.Adj u w ∧ updateLabel s u w = true}`. -/
theorem lemma_parallel {V : Type*} [Finite V] (D : Digraph V) (hSC : IsStronglyConnected D)
    (hNT : IsNonTrivial D) (s : BlockSchedule V) :
    let P := parallelDigraph D (updateLabel s)
    let H : Set V := {u | ∃ w : V, D.Adj u w ∧ updateLabel s u w = true}
    IsNonTrivialSCC P H ∧ ∀ u : V, Relation.TransGen P.Adj u u → u ∈ H := by
  have := Fintype.ofFinite V
  intro P H
  have hH_nonempty : H.Nonempty := by
    obtain ⟨u₀, v₀, _⟩ := hNT
    have hne : (Finset.univ : Finset V).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
    obtain ⟨umax, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun u : V => (s.block u).val) hne
    have htr : Relation.TransGen D.Adj umax umax :=
      Relation.TransGen.head' (show D.Adj u₀ v₀ from ‹_›) (hSC v₀ u₀) |> fun h =>
        Relation.TransGen.trans_left (Relation.TransGen.trans_right (hSC umax u₀) h) (hSC u₀ umax)
    have hfirst : ∀ {a b : V}, Relation.TransGen D.Adj a b → ∃ w, D.Adj a w := by
      intro a b h; induction h with | single h1 => exact ⟨_, h1⟩ | tail _ _ ih => exact ih
    obtain ⟨w, hw⟩ := hfirst htr
    refine ⟨umax, w, hw, ?_⟩
    rw [updateLabel_eq_true_iff]
    exact hmax w (Finset.mem_univ w)
  have hH_conn : ∀ u ∈ H, ∀ v ∈ H, Relation.TransGen P.Adj u v := by
    rintro u ⟨w, huw, hlab⟩ v hv
    exact transGen_parallelDigraph_of_pos_walk ⟨huw, hlab⟩ (hSC w v) hv
  have hsub : ∀ u : V, Relation.TransGen P.Adj u u → u ∈ H := by
    intro u hu
    have hfirst : ∀ {a b : V}, Relation.TransGen P.Adj a b → ∃ x, P.Adj a x := by
      intro a b h; induction h with | single h1 => exact ⟨_, h1⟩ | tail _ _ ih => exact ih
    obtain ⟨x, w, huw, hlab, -⟩ := hfirst hu
    exact ⟨w, huw, hlab⟩
  obtain ⟨u₀, hu₀⟩ := hH_nonempty
  refine ⟨⟨u₀, hu₀, hH_conn u₀ hu₀ u₀ hu₀, ?_⟩, hsub⟩
  ext v
  constructor
  · intro hv
    exact ⟨(hH_conn u₀ hu₀ v hv).to_reflTransGen, (hH_conn v hv u₀ hu₀).to_reflTransGen⟩
  · rintro ⟨h1, h2⟩
    have htr_v : Relation.TransGen P.Adj v v :=
      Relation.TransGen.trans_left (Relation.TransGen.trans_right h2 (hH_conn u₀ hu₀ u₀ hu₀)) h1
    exact hsub v htr_v

/-! ### Proposition `lem:cyclesGlab`: circuit correspondence between `D_s` and `𝒫(D_s)` -/

/-- Every closed walk `c` in an update digraph `D_s` has at least one `⊕`-labeled arc. -/
theorem posArcCount_pos_of_isClosedWalk {V : Type*} {D : Digraph V} (s : BlockSchedule V)
    {c : List V} (hc : IsClosedWalk D c) :
    0 < posArcCount (updateLabel s) c := by
  by_contra h0
  have hzero : posArcCount (updateLabel s) c = 0 := by omega
  have hall_false : ∀ i : Fin c.length,
      updateLabel s c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = false :=
    posArcCount_eq_zero_iff.mp hzero
  have hinc : ∀ k ≤ c.length,
      (s.block (c[0]'(List.length_pos_of_ne_nil hc.1))).val + k ≤
        (s.block (c[k % c.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc.1)))).val := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
      let j : Fin c.length := ⟨k % c.length, Nat.mod_lt _ hpos⟩
      have hlt := (updateLabel_eq_false_iff s _ _).mp (hall_false j)
      rw [Fin.lt_def] at hlt
      have hmod : (j.val + 1) % c.length = (k + 1) % c.length := by simp [j, Nat.mod_add_mod]
      have hcj : c[j] = c[k % c.length]'(Nat.mod_lt _ hpos) := rfl
      have hcj1 : c[(j.val + 1) % c.length]'(Nat.mod_lt _ hpos) =
          c[(k + 1) % c.length]'(Nat.mod_lt _ hpos) :=
        getElem_eq hmod
      rw [hcj, hcj1] at hlt
      omega
  have h := hinc c.length le_rfl
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
  simp only [Nat.mod_self] at h
  omega

/-- **Proposition (`lem:cyclesGlab`)**: circuit/cycle correspondence between an update digraph `D_s`
and its parallel digraph `𝒫(D_s)`.
1. Every closed walk (resp. simple cycle) `c` in `D_s` produces a closed walk (resp. simple cycle)
   in `𝒫(D_s)` of length `posArcCount (updateLabel s) c`.
2. Conversely, every closed walk `c` in `𝒫(D_s)` comes from a closed walk `c'` in `D_s` with
   `posArcCount (updateLabel s) c' = c.length`. -/
theorem prop_cyclesGlab {V : Type*} {D : Digraph V} (s : BlockSchedule V) :
    let lab := updateLabel s
    let P := parallelDigraph D lab
    (∀ c : List V, IsClosedWalk D c →
      ∃ c' : List V, IsClosedWalk P c' ∧ c'.length = posArcCount lab c ∧
        (c.Nodup → c'.Nodup)) ∧
    (∀ c : List V, IsClosedWalk P c →
      ∃ c' : List V, IsClosedWalk D c' ∧ posArcCount lab c' = c.length) := by
  intro lab P
  constructor
  · -- Direction 1: project `c` onto its `⊕`-arc source vertices
    intro c hc
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
    let idx := (List.finRange c.length).filter (fun i =>
      lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))))
    let c' := idx.map (fun i => c[i])
    have hlen : c'.length = posArcCount lab c := by
      rw [posArcCount_eq_length_filter]; simp [c', idx]
    have hc'ne : c' ≠ [] := by
      have hcnt : 0 < posArcCount lab c := posArcCount_pos_of_isClosedWalk s hc
      intro h; rw [h] at hlen; simp at hlen; omega
    -- Helper: between any `a` and `a + d` with no `⊕`-arcs, there is a `⊖`-path.
    have hneg_seg : ∀ (a d : ℕ),
        (∀ r : ℕ, r < d →
          lab (c[(a + r) % c.length]'(Nat.mod_lt _ hpos))
              (c[(a + r + 1) % c.length]'(Nat.mod_lt _ hpos)) = false) →
        Relation.ReflTransGen (fun x y => D.Adj x y ∧ lab x y = false)
          (c[a % c.length]'(Nat.mod_lt _ hpos))
          (c[(a + d) % c.length]'(Nat.mod_lt _ hpos)) := by
      intro a d hfalse
      induction d with
      | zero => simp only [Nat.add_zero]; exact .refl
      | succ d ih =>
        have hprev := ih (fun r hr => hfalse r (by omega))
        let j : Fin c.length := ⟨(a + d) % c.length, Nat.mod_lt _ hpos⟩
        have hadj := hc.2 j
        have hfl := hfalse d (Nat.lt_succ_self d)
        have hmod : (j.val + 1) % c.length = (a + (d + 1)) % c.length := by
          simp only [j, Nat.mod_add_mod, Nat.add_assoc]
        have hadj' : D.Adj (c[(a + d) % c.length]'(Nat.mod_lt _ hpos))
            (c[(a + (d + 1)) % c.length]'(Nat.mod_lt _ hpos)) := by
          simp only [Fin.getElem_fin] at hadj
          exact (congrArg (D.Adj _) (getElem_eq hmod)).mp hadj
        exact hprev.tail ⟨hadj', by simpa [Nat.add_assoc] using hfl⟩
    -- Notice `idx` is strictly sorted in `Fin c.length`
    have hidx_pairwise : idx.Pairwise (· < ·) :=
      (List.pairwise_lt_finRange c.length).filter _
    have hidx_pos : 0 < idx.length := by
      have hcnt : 0 < posArcCount lab c := posArcCount_pos_of_isClosedWalk s hc
      rw [← hlen] at hcnt
      simpa [c'] using hcnt
    have hc'walk : IsClosedWalk P c' := by
      refine ⟨hc'ne, fun ⟨j, hj⟩ => ?_⟩
      simp only [c', List.length_map] at hj
      have hj1 : (j + 1) % idx.length < idx.length := Nat.mod_lt _ hidx_pos
      simp only [c', Fin.getElem_fin, List.length_map, List.getElem_map]
      let i₁ : Fin c.length := idx[j]'hj
      let i₂ : Fin c.length := idx[(j + 1) % idx.length]'hj1
      have hi₁_mem : i₁ ∈ idx := List.getElem_mem _
      have hi₁_pos : lab c[i₁] (c[(i₁.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i₁))) = true := by
        simp only [idx, List.mem_filter] at hi₁_mem
        exact hi₁_mem.2
      -- Distance around the cycle from `(i₁ + 1) % m` to `i₂`
      let step : ℕ := (i₂.val + c.length - (i₁.val + 1) % c.length) % c.length
      -- Better: write `d` as distance from `i₁ + 1` to `i₂` modulo `c.length`
      let d : ℕ := if i₁.val < i₂.val then i₂.val - (i₁.val + 1)
                   else c.length + i₂.val - (i₁.val + 1)
      have hd_end : (i₁.val + 1 + d) % c.length = i₂.val := by
        by_cases hlt : i₁.val < i₂.val
        · simp only [d, hlt, ↓reduceIte]
          rw [show i₁.val + 1 + (i₂.val - (i₁.val + 1)) = i₂.val by omega,
            Nat.mod_eq_of_lt i₂.isLt]
        · simp only [d, hlt, ↓reduceIte]
          rw [show i₁.val + 1 + (c.length + i₂.val - (i₁.val + 1)) = i₂.val + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i₂.isLt]
      have hno_pos : ∀ r < d,
          lab (c[(i₁.val + 1 + r) % c.length]'(Nat.mod_lt _ hpos))
              (c[(i₁.val + 1 + r + 1) % c.length]'(Nat.mod_lt _ hpos)) = false := by
        intro r hr
        let k : Fin c.length := ⟨(i₁.val + 1 + r) % c.length, Nat.mod_lt _ hpos⟩
        have hk_not : k ∉ idx := by
          intro hk_mem
          obtain ⟨t, ht, hkt⟩ := List.getElem_of_mem hk_mem
          have hlt_ord : ∀ {p q : ℕ} (hp : p < idx.length) (hq : q < idx.length),
              p < q → idx[p] < idx[q] := fun hp hq hpq =>
            List.pairwise_iff_getElem.mp hidx_pairwise _ _ hp hq hpq
          -- Show `k` lies strictly between `i₁` and `i₂` cyclically, impossible for adjacent `idx`!
          by_cases hlt12 : i₁.val < i₂.val
          · -- `j + 1 < idx.length` (unless `idx.length = 1` where `i₁ = i₂`)
            have hkval : k.val = i₁.val + 1 + r := by
              simp only [k, d, hlt12, ↓reduceIte] at hr ⊢
              exact Nat.mod_eq_of_lt (by omega)
            have hi1_lt_k : i₁ < k := by rw [Fin.lt_def, hkval]; omega
            have hk_lt_i2 : k < i₂ := by
              rw [Fin.lt_def, hkval]; simp only [d, hlt12, ↓reduceIte] at hr; omega
            have hj_lt_t : j < t := by
              by_contra hle
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hgt
              · exact ne_of_lt hi1_lt_k hkt
              · exact not_lt_of_gt (hlt_ord ht hj hgt) (hkt ▸ hi1_lt_k)
            have hj1_le : j + 1 < idx.length := by omega
            have hmodj : (j + 1) % idx.length = j + 1 := Nat.mod_eq_of_lt hj1_le
            have hi2_eq : i₂ = idx[j + 1]'hj1_le := getElem_eq hmodj
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_lt_t) with rfl | hgt
            · exact ne_of_lt hk_lt_i2 (hkt.symm.trans hi2_eq.symm)
            · exact not_lt_of_gt (hlt_ord hj1_le ht hgt) (hi2_eq ▸ hkt ▸ hk_lt_i2)
          · -- Wrap-around case: `j + 1 = idx.length`, `i₂ = idx[0]`, `i₁ = idx[idx.length - 1]`
            have hj_last : j + 1 = idx.length := by
              by_contra hne
              have hj1_lt : j + 1 < idx.length := by omega
              have hmodj : (j + 1) % idx.length = j + 1 := Nat.mod_eq_of_lt hj1_lt
              have hi1_lt_i2 : i₁ < i₂ := by
                have := List.pairwise_iff_getElem.mp hidx_pairwise j (j + 1) hj hj1_lt (by omega)
                simpa only [i₁, i₂, hmodj] using this
              exact hlt12 hi1_lt_i2
            have hi2_eq : i₂ = idx[0]'hidx_pos := by
              simp only [i₂, hj_last, Nat.mod_self]
            simp only [d, hlt12, ↓reduceIte] at hr
            by_cases hwrap : i₁.val + 1 + r < c.length
            · have hkval : k.val = i₁.val + 1 + r := Nat.mod_eq_of_lt hwrap
              have hi1_lt_k : i₁ < k := by rw [Fin.lt_def, hkval]; omega
              have ht_le_j : t ≤ j := by omega
              rcases eq_or_lt_of_le ht_le_j with rfl | hlt_t
              · exact ne_of_lt hi1_lt_k hkt
              · exact not_lt_of_gt (List.pairwise_iff_getElem.mp hidx_pairwise t j ht hj hlt_t)
                  (hkt ▸ hi1_lt_k)
            · have hkval : k.val = i₁.val + 1 + r - c.length := by
                simp only [k]
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have hk_lt_i2 : k < i₂ := by rw [Fin.lt_def, hkval]; omega
              rcases Nat.eq_zero_or_pos t with rfl | htpos
              · exact ne_of_lt hk_lt_i2 (hkt.symm.trans hi2_eq.symm)
              · exact not_lt_of_gt
                  (List.pairwise_iff_getElem.mp hidx_pairwise 0 t hidx_pos ht htpos)
                  (hi2_eq ▸ hkt ▸ hk_lt_i2)
        have hnot_true :
            lab c[k] (c[(k.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos k))) ≠ true := by
          intro ht
          exact hk_not (List.mem_filter.mpr ⟨List.mem_finRange k, ht⟩)
        have hfl := Bool.eq_false_iff.mpr hnot_true
        have hmod : (k.val + 1) % c.length = (i₁.val + 1 + r + 1) % c.length := by
          simp only [k, Nat.mod_add_mod]
        have hck : c[k] = c[(i₁.val + 1 + r) % c.length]'(Nat.mod_lt _ hpos) := rfl
        have hck1 : c[(k.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos k)) =
            c[(i₁.val + 1 + r + 1) % c.length]'(Nat.mod_lt _ hpos) :=
          getElem_eq hmod
        rw [← hck, ← hck1]
        exact hfl
      refine ⟨c[(i₁.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i₁)), hc.2 i₁, hi₁_pos, ?_⟩
      have hseg := hneg_seg (i₁.val + 1) d hno_pos
      have hend : c[(i₁.val + 1 + d) % c.length]'(Nat.mod_lt _ hpos) = c[i₂] :=
        getElem_eq hd_end
      rw [hend] at hseg
      exact hseg
    refine ⟨c', hc'walk, hlen, fun hnd => ?_⟩
    have hidx_nd : idx.Nodup := (List.nodup_finRange c.length).filter _
    exact hidx_nd.map (fun a b hab => (List.nodup_iff_injective_getElem.mp hnd) hab)
  · -- Direction 2: expand each `𝒫(D_s)` arc `(c[i], c[(i+1)%ℓ])` into `[c[i]] ++ ⊖-path`
    intro c hc
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
    -- Build explicit segment list for each `P.Adj u v`:
    have hseg : ∀ u v : V, P.Adj u v →
        ∃ l : List V, l ≠ [] ∧
          (∀ h : l ≠ [], l.head h = u) ∧
          (∀ i : ℕ, (hi : i + 1 < l.length) → D.Adj l[i] l[i + 1]) ∧
          (∀ h : l ≠ [], D.Adj (l[l.length - 1]'(by
            have := List.length_pos_of_ne_nil h; omega)) v) ∧
          (∀ h : l ≠ [],
            (∀ i : ℕ, (hi : i + 1 < l.length) →
              lab l[i] l[i + 1] = decide (i = 0)) ∧
            (l.length = 1 → lab (l[0]'(List.length_pos_of_ne_nil h)) v = true) ∧
            (1 < l.length → lab (l[l.length - 1]'(by
              have := List.length_pos_of_ne_nil h; omega)) v = false)) := by
      intro u v ⟨w, huw, hlab, hneg⟩
      -- Induct on `hneg : w →* v` to produce the tail list `t` from `w` to `v` (excluding `v`).
      have hneg_list : ∀ {a b : V},
          Relation.ReflTransGen (fun x y => D.Adj x y ∧ lab x y = false) a b →
          (a = b) ∨
          ∃ t : List V, t ≠ [] ∧ (∀ h : t ≠ [], t.head h = a) ∧
            (∀ i : ℕ, (hi : i + 1 < t.length) → D.Adj t[i] t[i + 1] ∧ lab t[i] t[i + 1] = false) ∧
            (∀ h : t ≠ [], D.Adj (t[t.length - 1]'(by
              have := List.length_pos_of_ne_nil h; omega)) b ∧
              lab (t[t.length - 1]'(by have := List.length_pos_of_ne_nil h; omega)) b = false) := by
        intro a b h
        induction h with
        | refl => left; rfl
        | @tail x y h1 h2 ih =>
          rcases ih with rfl | ⟨t, htne, hth, hta, htl⟩
          · right
            refine ⟨[a], List.cons_ne_nil _ _, fun _ => rfl, fun _ hi => by simp at hi,
              fun _ => by simpa using h2⟩
          · right
            refine ⟨t ++ [x], List.append_ne_nil_of_left_ne_nil htne _, ?_, ?_, ?_⟩
            · intro _; rw [List.head_append_of_ne_nil htne, hth htne]
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hilt : i + 1 < t.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
                exact hta i hilt
              · have hieq : i = t.length - 1 := by omega
                have hpos_t : 0 < t.length := List.length_pos_of_ne_nil htne
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                simp only [show i + 1 - t.length = 0 by omega, List.getElem_singleton]
                have := htl htne
                simpa [hieq] using this
            · intro _
              simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
              rw [List.getElem_append_right le_rfl]
              simp [h2]
      rcases hneg_list hneg with rfl | ⟨t, htne, hth, hta, htl⟩
      · refine ⟨[u], List.cons_ne_nil _ _, fun _ => rfl, fun _ hi => by simp at hi,
          fun _ => by simpa using huw, fun _ => ⟨fun _ hi => by simp at hi, fun _ => hlab,
          fun h => by simp at h⟩⟩
      · refine ⟨u :: t, List.cons_ne_nil _ _, fun _ => rfl, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [← List.head_eq_getElem htne, hth htne]; exact huw
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact (hta i' (by simp only [List.length_cons] at hi; omega)).1
        · intro _
          simp only [List.length_cons, Nat.add_sub_cancel]
          have hget : (u :: t)[t.length]'(by simp) = t[t.length - 1]'(by
            have := List.length_pos_of_ne_nil htne; omega) := by
            cases t with | nil => contradiction | cons _ _ => simp
          rw [hget]
          exact (htl htne).1
        · intro _
          refine ⟨?_, fun h => by
              simp only [List.length_cons] at h
              have := List.length_pos_of_ne_nil htne; omega, ?_⟩
          · intro i hi
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, decide_true]
              rw [← List.head_eq_getElem htne, hth htne]; exact hlab
            | succ i' =>
              simp only [List.getElem_cons_succ, Nat.succ_ne_zero, decide_false]
              exact (hta i' (by simp only [List.length_cons] at hi; omega)).2
          · intro _
            simp only [List.length_cons, Nat.add_sub_cancel]
            have hget : (u :: t)[t.length]'(by simp) = t[t.length - 1]'(by
              have := List.length_pos_of_ne_nil htne; omega) := by
              cases t with | nil => contradiction | cons _ _ => simp
            rw [hget]
            exact (htl htne).2
    -- Concatenate the segments for `i = 0, ..., c.length - 1` into `c'`.
    -- Cleaner: prove by induction on `k ≤ c.length` that we have an open walk from `c[0]` to
    -- `c[k % c.length]` with exactly `k` `⊕`-arcs!
    have hbuild : ∀ (k : ℕ), 0 < k → k ≤ c.length →
        ∃ l : List V, l ≠ [] ∧
          (∀ h : l ≠ [], l.head h = c[0]'hpos) ∧
          (∀ i : ℕ, (hi : i + 1 < l.length) → D.Adj l[i] l[i + 1]) ∧
          (∀ h : l ≠ [], D.Adj (l[l.length - 1]'(by
            have := List.length_pos_of_ne_nil h; omega)) (c[k % c.length]'(Nat.mod_lt _ hpos))) ∧
          (List.finRange l.length).countP (fun i =>
            if hi : i.val + 1 < l.length then lab l[i] l[i.val + 1]
            else lab l[i] (c[k % c.length]'(Nat.mod_lt _ hpos))) = k := by
      intro k hk0 hkle
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk
          have hadj0 := hc.2 ⟨0, hpos⟩
          obtain ⟨seg, hne, hhead, hadj, hlast, hlab_seg⟩ := hseg _ _ hadj0
          refine ⟨seg, hne, hhead, hadj, hlast, ?_⟩
          obtain ⟨h1, h2, h3⟩ := hlab_seg hne
          have hlen_pos : 0 < seg.length := List.length_pos_of_ne_nil hne
          have hcnt : (List.finRange seg.length).countP (fun i =>
              if hi : i.val + 1 < seg.length then lab seg[i] seg[i.val + 1]
              else lab seg[i] (c[1 % c.length]'(Nat.mod_lt _ hpos))) =
              (List.finRange seg.length).countP (fun i => decide (i.val = 0)) := by
            congr 1; funext ⟨i, hi⟩
            simp only [Fin.getElem_fin]
            split_ifs with hlt
            · exact h1 i hlt
            · have hieq : i = seg.length - 1 := by omega
              by_cases hlen1 : seg.length = 1
              · have hi0 : i = 0 := by omega
                subst hi0
                simp only [decide_true]
                exact h2 hlen1
              · simp only [show i ≠ 0 by omega, decide_false]
                have hget : seg[i]'hi = seg[seg.length - 1]'(by omega) := by subst hieq; rfl
                rw [hget]
                exact h3 (by omega)
          rw [hcnt, List.countP_eq_length_filter]
          have hfilt : (List.finRange seg.length).filter (fun i => decide (i.val = 0)) =
              [⟨0, hlen_pos⟩] := by
            have hnodup := (List.nodup_finRange seg.length).filter (fun i => decide (i.val = 0))
            have hsub : ∀ x : Fin seg.length,
                x ∈ (List.finRange seg.length).filter (fun i => decide (i.val = 0)) ↔
                x = ⟨0, hlen_pos⟩ := by
              intro x
              simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
                Fin.ext_iff]
            have hcard :
                ((List.finRange seg.length).filter (fun i => decide (i.val = 0))).length = 1 := by
              rw [← List.toFinset_card_of_nodup hnodup]
              have : ((List.finRange seg.length).filter (fun i => decide (i.val = 0))).toFinset =
                  {⟨0, hlen_pos⟩} := by
                ext x
                simp only [List.mem_toFinset, Finset.mem_singleton]
                exact hsub x
              rw [this, Finset.card_singleton]
            cases hf : (List.finRange seg.length).filter (fun i => decide (i.val = 0)) with
            | nil => simp [hf] at hcard
            | cons a tl =>
              have htl : tl = [] := by
                cases tl with
                | nil => rfl
                | cons _ _ => rw [hf] at hcard; simp at hcard
              subst htl
              have ha : a = ⟨0, hlen_pos⟩ := (hsub a).mp (by simp [hf])
              rw [ha]
          rw [hfilt]; rfl
        · obtain ⟨l, hlne, hlh, hla, hllast, hlcnt⟩ := ih (by omega) (by omega)
          let j : Fin c.length := ⟨k % c.length, Nat.mod_lt _ hpos⟩
          have hadj_j := hc.2 j
          have hmod_j : (j.val + 1) % c.length = (k + 1) % c.length := by simp [j, Nat.mod_add_mod]
          have hadj_j' : P.Adj (c[k % c.length]'(Nat.mod_lt _ hpos))
              (c[(k + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
            simp only [Fin.getElem_fin] at hadj_j
            exact (congrArg (P.Adj _) (getElem_eq hmod_j)).mp hadj_j
          obtain ⟨seg, hne, hhead, hadj, hlast, hlab_seg⟩ := hseg _ _ hadj_j'
          refine ⟨l ++ seg, List.append_ne_nil_of_left_ne_nil hlne _, ?_, ?_, ?_, ?_⟩
          · intro _; rw [List.head_append_of_ne_nil hlne, hlh hlne]
          · intro i hi
            simp only [List.length_append] at hi
            by_cases hilt : i + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
              exact hla i hilt
            · by_cases hil : i < l.length
              · have hieq : i = l.length - 1 := by omega
                rw [List.getElem_append_left hil, List.getElem_append_right (by omega)]
                simp only [show i + 1 - l.length = 0 by omega]
                rw [← List.head_eq_getElem hne, hhead hne]
                have hget : l[i]'hil = l[l.length - 1]'(by omega) := by subst hieq; rfl
                rw [hget]; exact hllast hlne
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have := hadj (i - l.length) (by omega)
                simpa [show i + 1 - l.length = i - l.length + 1 by omega] using this
          · intro _
            have hpos_s : 0 < seg.length := List.length_pos_of_ne_nil hne
            simp only [List.length_append]
            rw [List.getElem_append_right (by omega)]
            have hidx : l.length + seg.length - 1 - l.length = seg.length - 1 := by omega
            simp only [hidx]
            exact hlast hne
          · -- Split `finRange (l.length + seg.length)` into left and right pieces.
            have hsplit_fr : List.finRange (l ++ seg).length =
                (List.finRange l.length).map (fun i => ⟨i.val, by
                  simp only [List.length_append]; omega⟩) ++
                (List.finRange seg.length).map (fun i => ⟨l.length + i.val, by
                  simp only [List.length_append]; omega⟩) := by
              apply List.ext_getElem
              · simp
              · intro i hi1 hi2
                simp only [List.length_finRange, List.length_append] at hi1
                rw [List.getElem_finRange]
                by_cases hil : i < l.length
                · rw [List.getElem_append_left (by simp [hil]), List.getElem_map,
                    List.getElem_finRange]
                  rfl
                · rw [List.getElem_append_right (by simp; omega), List.getElem_map,
                    List.getElem_finRange]
                  simp only [List.length_map, List.length_finRange]
                  apply Fin.ext; dsimp; omega
            rw [hsplit_fr, List.countP_append, List.countP_map, List.countP_map]
            have hleft_cnt : (List.finRange l.length).countP ((fun i : Fin (l ++ seg).length =>
                if hi : i.val + 1 < (l ++ seg).length then lab (l ++ seg)[i] (l ++ seg)[i.val + 1]
                else lab (l ++ seg)[i] (c[(k + 1) % c.length]'(Nat.mod_lt _ hpos))) ∘
                fun i => ⟨i.val, by simp only [List.length_append]; omega⟩) = k := by
              rw [← hlcnt]; congr 1; funext ⟨i, hi⟩
              simp only [Function.comp_def, Fin.getElem_fin]
              have hpos_s : 0 < seg.length := List.length_pos_of_ne_nil hne
              have hi_lt : i + 1 < (l ++ seg).length := by simp; omega
              simp only [hi_lt, ↓reduceDIte]
              rw [List.getElem_append_left hi]
              split_ifs with hlt
              · rw [List.getElem_append_left hlt]
              · have hzero : i + 1 - l.length = 0 := by omega
                rw [List.getElem_append_right (by omega),
                  getElem_eq (hj := List.length_pos_of_ne_nil hne) hzero,
                  ← List.head_eq_getElem hne, hhead hne]
            have hright_cnt : (List.finRange seg.length).countP ((fun i : Fin (l ++ seg).length =>
                if hi : i.val + 1 < (l ++ seg).length then lab (l ++ seg)[i] (l ++ seg)[i.val + 1]
                else lab (l ++ seg)[i] (c[(k + 1) % c.length]'(Nat.mod_lt _ hpos))) ∘
                fun i => ⟨l.length + i.val, by simp only [List.length_append]; omega⟩) = 1 := by
              obtain ⟨h1, h2, h3⟩ := hlab_seg hne
              have hpos_s : 0 < seg.length := List.length_pos_of_ne_nil hne
              have heq_p : ((fun i : Fin (l ++ seg).length =>
                  if hi : i.val + 1 < (l ++ seg).length then lab (l ++ seg)[i] (l ++ seg)[i.val + 1]
                  else lab (l ++ seg)[i] (c[(k + 1) % c.length]'(Nat.mod_lt _ hpos))) ∘
                  fun i => ⟨l.length + i.val, by simp only [List.length_append]; omega⟩) =
                  fun i : Fin seg.length => decide (i.val = 0) := by
                funext ⟨i, hi⟩
                simp only [Function.comp_def, Fin.getElem_fin]
                split_ifs with hlt
                · have his : i + 1 < seg.length := by simp only [List.length_append] at hlt; omega
                  have hsub1 : l.length + i - l.length = i := Nat.add_sub_cancel_left l.length i
                  have hsub2 : l.length + i + 1 - l.length = i + 1 := by omega
                  rw [List.getElem_append_right (by omega), getElem_eq hsub1,
                    List.getElem_append_right (by omega), getElem_eq hsub2]
                  exact h1 i his
                · have his : ¬(i + 1 < seg.length) := by
                    simp only [List.length_append] at hlt; omega
                  have hsub1 : l.length + i - l.length = i := Nat.add_sub_cancel_left l.length i
                  rw [List.getElem_append_right (by omega), getElem_eq (hj := hi) hsub1]
                  have hieq : i = seg.length - 1 := by omega
                  by_cases hlen1 : seg.length = 1
                  · have hi0 : i = 0 := by omega
                    rw [getElem_eq (hj := hpos_s) hi0]
                    simp only [hi0, decide_true]; exact h2 hlen1
                  · simp only [show i ≠ 0 by omega, decide_false]
                    rw [getElem_eq (hj := by omega) hieq]; exact h3 (by omega)
              rw [heq_p, List.countP_eq_length_filter]
              have hnodup := (List.nodup_finRange seg.length).filter (fun i => decide (i.val = 0))
              have hcard :
                  ((List.finRange seg.length).filter (fun i => decide (i.val = 0))).length = 1 := by
                rw [← List.toFinset_card_of_nodup hnodup]
                have : ((List.finRange seg.length).filter (fun i => decide (i.val = 0))).toFinset =
                    {⟨0, hpos_s⟩} := by
                  ext x; simp [Fin.ext_iff]
                rw [this, Finset.card_singleton]
              exact hcard
            rw [hleft_cnt, hright_cnt]
    obtain ⟨c', hc'ne, hc'h, hc'adj, hc'last, hc'cnt⟩ := hbuild c.length hpos le_rfl
    have hc'walk : IsClosedWalk D c' := by
      refine ⟨hc'ne, fun ⟨i, hi⟩ => ?_⟩
      simp only [Fin.getElem_fin]
      by_cases hi1 : i + 1 < c'.length
      · rw [getElem_eq (Nat.mod_eq_of_lt hi1)]; exact hc'adj i hi1
      · have hieq : i = c'.length - 1 := by omega
        have hmod : (i + 1) % c'.length = 0 := by
          rw [show i + 1 = c'.length by omega, Nat.mod_self]
        rw [getElem_eq (hj := List.length_pos_of_ne_nil hc'ne) hmod,
          ← List.head_eq_getElem hc'ne, hc'h hc'ne]
        rw [getElem_eq (hj := by omega) hieq]
        simpa [Nat.mod_self] using hc'last hc'ne
    refine ⟨c', hc'walk, ?_⟩
    rw [← hc'cnt]
    exact posArcCount_eq_countP_of_eq _ fun ⟨i, hi⟩ => by
      simp only [Fin.getElem_fin]
      by_cases hi1 : i + 1 < c'.length
      · simp only [hi1, ↓reduceDIte]
        rw [getElem_eq (hj := hi1) (Nat.mod_eq_of_lt hi1)]
      · have hmod : (i + 1) % c'.length = 0 := by
          rw [show i + 1 = c'.length by omega, Nat.mod_self]
        simp only [hi1, ↓reduceDIte]
        rw [getElem_eq (hj := List.length_pos_of_ne_nil hc'ne) hmod,
          ← List.head_eq_getElem hc'ne, hc'h hc'ne]
        simp only [Nat.mod_self]

/-! ### Propositions `prop:klab`, `prop:solution`, and `LCEORsym` -/

/-- **Proposition (`prop:klab`)**: for a conjunctive network `f = conjunctiveFun D` with strongly
connected non-trivial `D`, and a block-sequential schedule `s`, for every `k > 0`:
`Φ_k(f^s) ≠ ∅ ↔ IsKLabeling D (updateLabel s) k`. -/
theorem prop_klab {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hSC : IsStronglyConnected D) (hNT : IsNonTrivial D) (s : BlockSchedule V)
    [DecidableEq (Fin s.numBlocks)] {k : ℕ} (hk : 0 < k) :
    (limitCycleSet (applySchedule (conjunctiveFun D) s) k).Nonempty ↔
      IsKLabeling D (updateLabel s) k := by
  classical
  let P := parallelDigraph D (updateLabel s)
  rw [applySchedule_conjunctiveFun]
  obtain ⟨hH, huniq⟩ := lemma_parallel D hSC hNT s
  rw [lemma_plce_unique_ntscc P hH huniq hk]
  obtain ⟨u₀, hu₀, htr, hHeq⟩ := hH
  have hcyc : ∃ c : List V, IsCycleIn P {u | ∃ w, D.Adj u w ∧ updateLabel s u w = true} c := by
    obtain ⟨c, hc, -⟩ := exists_cycle_mem_of_transGen htr
    exact ⟨c, hHeq ▸ hc⟩
  rw [dvd_cyclicity_iff hcyc]
  obtain ⟨hdir1, hdir2⟩ := prop_cyclesGlab (D := D) s
  constructor
  · intro hdvd c ⟨hc, _⟩
    obtain ⟨c', hc'walk, hc'len, -⟩ := hdir1 c hc
    rw [← hc'len]
    have hc'H : IsClosedWalkIn P {u | ∃ w, D.Adj u w ∧ updateLabel s u w = true} c' :=
      ⟨hc'walk, fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hpos : 0 < c'.length := List.length_pos_of_ne_nil hc'walk.1
        obtain ⟨w, hvw, hlab, -⟩ := hc'walk.2 ⟨i, hi⟩
        exact ⟨w, hvw, hlab⟩⟩
    exact dvd_length_of_isClosedWalk hdvd c' hc'H
  · intro hklab c ⟨⟨hc, _⟩, _⟩
    obtain ⟨c', hc'walk, hc'pos⟩ := hdir2 c hc
    rw [← hc'pos]
    exact dvd_posArcCount_of_isClosedWalk hklab c' hc'walk

/-- **Proposition (`prop:solution`)**: for strongly connected non-trivial `D` and `k > 0`:
1. `k`-BLCE has a solution iff `D` admits a `k`-labeled update digraph.
2. `k`-SLCE has a solution iff `D` admits a `k`-labeled sequential update digraph. -/
theorem prop_solution {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hSC : IsStronglyConnected D) (hNT : IsNonTrivial D) {k : ℕ} (hk : 0 < k) :
    ((∃ s : BlockSchedule V,
        (limitCycleSet (applySchedule (conjunctiveFun D) s) k).Nonempty) ↔
      ∃ lab : V → V → Bool, IsKLabeling D lab k ∧ IsUpdateDigraph D lab) ∧
    ((∃ s : BlockSchedule V, s.IsSequential ∧
        (limitCycleSet (applySchedule (conjunctiveFun D) s) k).Nonempty) ↔
      ∃ lab : V → V → Bool, IsKLabeling D lab k ∧ IsSequentialUpdateDigraph D lab) := by
  have hklab_eq : ∀ {l₁ l₂ : V → V → Bool},
      (∀ u v, D.Adj u v → l₁ u v = l₂ u v) →
      (IsKLabeling D l₁ k ↔ IsKLabeling D l₂ k) := by
    intro l₁ l₂ heq
    have hpos_eq : ∀ c, IsClosedWalk D c → posArcCount l₁ c = posArcCount l₂ c := fun c hc =>
      posArcCount_congr fun i => heq _ _ (hc.2 i)
    exact ⟨fun h c hc => by rw [← hpos_eq c hc.1]; exact h c hc,
      fun h c hc => by rw [hpos_eq c hc.1]; exact h c hc⟩
  constructor
  · constructor
    · rintro ⟨s, hs⟩
      exact ⟨updateLabel s, (prop_klab D hSC hNT s hk).mp hs, ⟨s, fun _ _ _ => rfl⟩⟩
    · rintro ⟨lab, hklab, s, hs⟩
      exact ⟨s, (prop_klab D hSC hNT s hk).mpr ((hklab_eq hs).mpr hklab)⟩
  · constructor
    · rintro ⟨s, hseq, hs⟩
      exact ⟨updateLabel s, (prop_klab D hSC hNT s hk).mp hs, ⟨s, hseq, fun _ _ _ => rfl⟩⟩
    · rintro ⟨lab, hklab, s, hseq, hs⟩
      exact ⟨s, hseq, (prop_klab D hSC hNT s hk).mpr ((hklab_eq hs).mpr hklab)⟩

/-- **Proposition (`LCEORsym`)**: for a conjunctive network `f = conjunctiveFun D` with symmetric,
strongly connected, non-trivial interaction digraph `D`:
1. for every block-sequential schedule `s` whose update digraph differs from the parallel update
   digraph `D_{s^p}`, `f^s` has no proper limit cycles (`attractorSet (f^s) = ∅`);
2. under parallel updates, if `D` is bipartite then every proper limit cycle of `f` has length 2
   (and `Φ_2(f) ≠ ∅`), whereas if `D` is not bipartite then `attractorSet f = ∅`. -/
theorem prop_LCEORsym {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hSym : IsSymmetric D) (hSC : IsStronglyConnected D) (hNT : IsNonTrivial D) :
    (∀ (s : BlockSchedule V) [DecidableEq (Fin s.numBlocks)],
      (∃ u v : V, D.Adj u v ∧ updateLabel s u v = false) →
      attractorSet (applySchedule (conjunctiveFun D) s) = ∅) ∧
    (IsBipartite D →
      (limitCycleSet (conjunctiveFun D) 2).Nonempty ∧
      ∀ x ∈ attractorSet (conjunctiveFun D), x ∈ limitCycleSet (conjunctiveFun D) 2) ∧
    (¬IsBipartite D → attractorSet (conjunctiveFun D) = ∅) := by
  classical
  have hcyc_dvd_2 : cyclicity D Set.univ ∣ 2 := by
    obtain ⟨u, v, huv⟩ := hNT
    have hvu : D.Adj v u := hSym u v huv
    have hH : IsNonTrivialSCC D Set.univ :=
      ⟨u, Set.mem_univ u, Relation.TransGen.head' huv (hSC v u),
        Set.ext fun w => ⟨fun _ => ⟨hSC u w, hSC w u⟩, fun _ => trivial⟩⟩
    by_cases heq : u = v
    · subst heq
      have hc1 : IsCycleIn D Set.univ [u] :=
        ⟨⟨⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => by
          have : i = 0 := by simp at hi; omega
          subst this; simpa using huv⟩, List.nodup_singleton u⟩, fun _ _ => trivial⟩
      have hd1 : cyclicity D Set.univ ∣ 1 := (cyclicity_spec ⟨[u], hc1⟩).2.1 [u] hc1
      exact dvd_trans hd1 (one_dvd 2)
    · have hc2 : IsCycleIn D Set.univ [u, v] := by
        refine ⟨⟨⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => ?_⟩, ?_⟩, fun _ _ => trivial⟩
        · simp only [List.length_cons, List.length_nil] at hi
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · simpa using huv
          · simpa using hvu
        · simp [heq]
      exact (cyclicity_spec ⟨[u, v], hc2⟩).2.1 [u, v] hc2
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: any `⊖`-arc `(u, v)` yields a 2-cycle `[u, v]` with `posArcCount = 1`
    intro s _ ⟨u, v, huv, hlab⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨k, hk2, hxk⟩ := mem_attractorSet_iff.mp hx
    have hklab := (prop_klab D hSC hNT s (by omega)).mp ⟨x, hxk⟩
    have hvu : D.Adj v u := hSym u v huv
    have hne : u ≠ v := by
      intro heq; subst heq
      rw [updateLabel_self] at hlab; exact Bool.noConfusion hlab
    have hlab_vu : updateLabel s v u = true :=
      (updateLabel_eq_true_iff s v u).mpr (le_of_lt ((updateLabel_eq_false_iff s u v).mp hlab))
    have hc2 : IsCycle D [u, v] := by
      refine ⟨⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => ?_⟩, by simp [hne]⟩
      simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using huv
      · simpa using hvu
    have hdvd : k ∣ posArcCount (updateLabel s) [u, v] := hklab [u, v] hc2
    have hcnt : posArcCount (updateLabel s) [u, v] = 1 := by
      rw [posArcCount_pair, hlab, hlab_vu]; decide
    rw [hcnt] at hdvd
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  · -- Part 2: bipartite symmetric strongly connected → `c(D) = 2`
    rintro ⟨col, hcol⟩
    have h2_dvd : 2 ∣ cyclicity D Set.univ := by
      obtain ⟨u, v, huv⟩ := hNT
      have hH : IsNonTrivialSCC D Set.univ :=
        ⟨u, Set.mem_univ u, Relation.TransGen.head' huv (hSC v u),
          Set.ext fun w => ⟨fun _ => ⟨hSC u w, hSC w u⟩, fun _ => trivial⟩⟩
      obtain ⟨c₀, hc₀, -⟩ := exists_cycle_mem_of_transGen (Relation.TransGen.head' huv (hSC v u))
      have hcyc : ∃ c, IsCycleIn D Set.univ c := ⟨c₀, ⟨hc₀.1, fun _ _ => trivial⟩⟩
      rw [dvd_cyclicity_iff hcyc]
      intro c ⟨hc, _⟩
      -- Along any closed walk in a bipartite digraph, `col` alternates, so length is even.
      have halt : ∀ t ≤ c.length,
          col (c[t % c.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc.1.1))) =
            if t % 2 = 0 then col (c[0]'(List.length_pos_of_ne_nil hc.1.1))
            else !col (c[0]'(List.length_pos_of_ne_nil hc.1.1)) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
          let j : Fin c.length := ⟨t % c.length, Nat.mod_lt _ hpos⟩
          have hadj := hc.1.2 j
          have hmod : (j.val + 1) % c.length = (t + 1) % c.length := by simp [j, Nat.mod_add_mod]
          have hne_col : col c[j] ≠ col (c[(t + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
            have := hcol _ _ hadj
            simp only [Fin.getElem_fin] at this
            rwa [show c[(j.val + 1) % c.length]'(Nat.mod_lt _ hpos) =
              c[(t + 1) % c.length]'(Nat.mod_lt _ hpos) from getElem_eq hmod] at this
          have hcj : col c[j] = col (c[t % c.length]'(Nat.mod_lt _ hpos)) := rfl
          rw [hcj, hprev] at hne_col
          by_cases he : t % 2 = 0
          · have h1 : (t + 1) % 2 = 1 := by omega
            simp only [he, ↓reduceIte] at hne_col
            simp only [show (t + 1) % 2 ≠ 0 by omega, ↓reduceIte]
            cases h0 : col (c[0]'hpos) <;>
              cases h1' : col (c[(t + 1) % c.length]'(Nat.mod_lt _ hpos)) <;> simp_all
          · have h1 : (t + 1) % 2 = 0 := by omega
            simp only [he, ↓reduceIte] at hne_col
            simp only [h1, ↓reduceIte]
            cases h0 : col (c[0]'hpos) <;>
              cases h1' : col (c[(t + 1) % c.length]'(Nat.mod_lt _ hpos)) <;> simp_all
      have h := halt c.length le_rfl
      have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
      simp only [Nat.mod_self] at h
      by_cases he : c.length % 2 = 0
      · exact Nat.dvd_of_mod_eq_zero he
      · simp only [he, ↓reduceIte] at h
        cases h0 : col (c[0]'hpos) <;> simp [h0] at h
    have hc_eq : cyclicity D Set.univ = 2 := Nat.dvd_antisymm hcyc_dvd_2 h2_dvd
    refine ⟨(lemma_plce D hSC hNT (by omega)).mpr (by rw [hc_eq]), fun x hx => ?_⟩
    obtain ⟨k, hk2, hxk⟩ := mem_attractorSet_iff.mp hx
    have hkdvd : k ∣ 2 := by
      rw [← hc_eq]
      exact (lemma_plce D hSC hNT (by omega)).mp ⟨x, hxk⟩
    have hkeq : k = 2 := Nat.le_antisymm (Nat.le_of_dvd (by omega) hkdvd) hk2
    rwa [← hkeq]
  · -- Part 3: non-bipartite symmetric strongly connected → `c(D) = 1`
    intro hnb
    have hnot2 : ¬(2 ∣ cyclicity D Set.univ) := by
      intro h2
      obtain ⟨P, -, hParc⟩ := isCyclicallyPartite_of_dvd_cyclicity
        (by
          obtain ⟨u, v, huv⟩ := hNT
          exact ⟨u, Set.mem_univ u, Relation.TransGen.head' huv (hSC v u),
            Set.ext fun w => ⟨fun _ => ⟨hSC u w, hSC w u⟩, fun _ => trivial⟩⟩)
        (by omega) h2
      apply hnb
      refine ⟨fun v => decide ((P v).val = 0), fun u v huv => ?_⟩
      have := hParc u (Set.mem_univ u) v (Set.mem_univ v) huv
      have hu := (P u).isLt
      rcases (show (P u).val = 0 ∨ (P u).val = 1 by omega) with h0 | h1
      · simp [h0, this]
      · simp [h1, this]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨k, hk2, hxk⟩ := mem_attractorSet_iff.mp hx
    have hkdvd : k ∣ cyclicity D Set.univ := (lemma_plce D hSC hNT (by omega)).mp ⟨x, hxk⟩
    have hcpos : 0 < cyclicity D Set.univ := by
      obtain ⟨u, v, huv⟩ := hNT
      exact cyclicity_pos_of_isNonTrivialSCC
        ⟨u, Set.mem_univ u, Relation.TransGen.head' huv (hSC v u),
          Set.ext fun w => ⟨fun _ => ⟨hSC u w, hSC w u⟩, fun _ => trivial⟩⟩
    have hcle2 : cyclicity D Set.univ ≤ 2 := Nat.le_of_dvd (by omega) hcyc_dvd_2
    have hkle : k ≤ cyclicity D Set.univ := Nat.le_of_dvd hcpos hkdvd
    have hc2 : cyclicity D Set.univ = 2 := by omega
    exact hnot2 (by rw [hc2])


end Papers.arxiv_2203_11361
