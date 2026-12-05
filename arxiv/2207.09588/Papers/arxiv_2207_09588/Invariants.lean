module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09588.Defs

/-!
# Auction Path Construction (APC/AWPC): Invariants and Monotonicity

Preservation of `AWPCInvariant` (Downhill Path Property, walk simplicity, upward closure of `⊤`)
and price monotonicity across `AWPCStep`, `APCStep`, `ModAWPCStep`, and full runs.

## Main declarations
- `Papers.arxiv_2207_09588.TopClosed`, `Papers.arxiv_2207_09588.AWPCInvariant`
- `Papers.arxiv_2207_09588.AWPCStep.price_mono`,
  `Papers.arxiv_2207_09588.AWPCStep.invariant_preserve`,
  `Papers.arxiv_2207_09588.AWPCStep.contract_price_add_le`
- `Papers.arxiv_2207_09588.ModAWPCStep.epsCS_preserve`,
  `Papers.arxiv_2207_09588.ModAWPCStep.price_mono`
- `Papers.arxiv_2207_09588.IsAWPCRun.invariant`,
  `Papers.arxiv_2207_09588.IsAWPCRun.price_mono_of_le`,
  `Papers.arxiv_2207_09588.IsModAWPCRun.epsCS`,
  `Papers.arxiv_2207_09588.IsModAWPCRun.price_mono_of_le`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Section 2.1 (L150-160, L205): Downhill Path Property, non-cycling, price increases.
  - Section 3 (L270-279): weighted invariants and price monotonicity.
  - Section 3.3 (L452-459, footnote): preservation of `ε`-CS by modified AWPC.
-/

public section

namespace Papers.arxiv_2207_09588

open TauCeti

section Invariants
variable {V : Type*}

/-- Upward closure of infinite prices `⊤` along outgoing arcs. -/
def TopClosed (D : Digraph V) (p : V → WithTop ℝ) : Prop :=
  ∀ ⦃x y : V⦄, p x = ⊤ → D.Adj x y → p y = ⊤

@[simp, grind =] lemma topClosed_iff (D : Digraph V) (p : V → WithTop ℝ) :
    TopClosed D p ↔ ∀ ⦃x y : V⦄, p x = ⊤ → D.Adj x y → p y = ⊤ := Iff.rfl

/-- Combined AWPC iterate invariant: `DownhillPathProperty`, path simplicity (`IsPath`), and
`TopClosed`. -/
def AWPCInvariant {D : Digraph V} (a : V → V → ℝ) {s : V} (it : AuctionIterate D s) : Prop :=
  DownhillPathProperty a it.price it.walk ∧ it.walk.IsPath ∧ TopClosed D it.price

@[simp, grind =] lemma awpcInvariant_iff {D : Digraph V} (a : V → V → ℝ) {s : V}
    (it : AuctionIterate D s) :
    AWPCInvariant a it ↔
      DownhillPathProperty a it.price it.walk ∧ it.walk.IsPath ∧ TopClosed D it.price := Iff.rfl

/-- Every initial iterate `AuctionIterate.init D s p₀` satisfies `AWPCInvariant`. -/
theorem awpcInvariant_init (D : Digraph V) (a : V → V → ℝ) (s : V) (p₀ : V → ℝ) :
    AWPCInvariant a (AuctionIterate.init D s p₀) := by
  refine ⟨by simp, ArrowWalk.isPath_nil s, fun x _ hx _ ↦ ?_⟩
  simp at hx

private lemma withTop_sub_coe_le_iff {x y : WithTop ℝ} {r : ℝ} :
    x ≤ (r : WithTop ℝ) + y ↔ x + ((-r : ℝ) : WithTop ℝ) ≤ y := by
  cases x with
  | top => simp
  | coe a =>
    cases y with
    | top => simp
    | coe b =>
      simp only [← WithTop.coe_add, WithTop.coe_le_coe]
      constructor <;> intro h <;> linarith

private lemma withTop_coe_le_sub_iff {x y : WithTop ℝ} {r : ℝ} :
    (r : WithTop ℝ) + y ≤ x ↔ y ≤ x + ((-r : ℝ) : WithTop ℝ) := by
  cases x with
  | top => simp
  | coe a =>
    cases y with
    | top => simp
    | coe b =>
      simp only [← WithTop.coe_add, WithTop.coe_le_coe]
      constructor <;> intro h <;> linarith

private lemma withTop_add_coe_sub_cancel (x : WithTop ℝ) (r : ℝ) :
    (r : WithTop ℝ) + (x + ((-r : ℝ) : WithTop ℝ)) = x := by
  cases x with
  | top => simp
  | coe a =>
    simp only [← WithTop.coe_add, WithTop.coe_inj]
    ring

private lemma withTop_add_le_self_of_nonneg (x : WithTop ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    x ≤ x + (ε : WithTop ℝ) := by
  cases x with
  | top => simp
  | coe a =>
    simp only [← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

private lemma no_cycle_on_extend {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {p : V → WithTop ℝ} {s u n j : V}
    {q : ArrowWalk D.AdjHom s u} (e : D.AdjHom u n)
    (hq_all : AllLevel a p q) (hadj : D.Adj n j)
    (hcond : (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j < p u) :
    j ∉ (q.cons e).vertices := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  intro hj
  rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hj
  rcases hj with hjq | hjn
  · obtain ⟨q₁, q₂, hq_eq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices q hjq
    have hq₂_all : AllLevel a p q₂ := by
      rw [hq_eq] at hq_all
      exact hq_all.of_comp_right
    have htel := hq₂_all.telescoping
    have hcyc_w : walkWeight a ((q₂.cons e).cons ⟨hadj⟩) ≥ 0 :=
      (nonnegCycleWeights_iff D a).mp hcyc j ((q₂.cons e).cons ⟨hadj⟩)
    rw [walkWeight_cons, walkWeight_cons] at hcyc_w
    cases hpu : p u with
    | top =>
      rw [hpu, add_top] at htel
      rw [htel] at hcond
      exact not_lt_of_ge le_top hcond
    | coe pu =>
      cases hpj : p j with
      | top =>
        rw [hpj, add_top] at hcond
        exact not_lt_of_ge le_top hcond
      | coe pj =>
        rw [hpu, hpj, ← WithTop.coe_add, WithTop.coe_inj] at htel
        rw [hpu, hpj, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hcond
        linarith
  · rw [hjn] at hadj
    exact hloop.not_adj_self n hadj

/-- Every valid `AWPCStep` does not decrease any node price. -/
theorem AWPCStep.price_mono {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {s t : V}
    {it it' : AuctionIterate D s} (hinv : DownhillPathProperty a it.price it.walk)
    (hstep : AWPCStep D a ε s t it it') (v : V) :
    it.price v ≤ it'.price v := by
  cases hstep with
  | extendOrigin p _ hj _ =>
    by_cases hv : v = s
    · simp [hv, Function.update_self]
    · simp [Function.update_of_ne hv]
  | deadendOrigin p _ _ =>
    by_cases hv : v = s
    · simp [hv, Function.update_self]
    · simp [Function.update_of_ne hv]
  | @deadendContract p u n q e _ _ =>
    by_cases hv : v = n
    · simp [hv, Function.update_self]
    · simp [Function.update_of_ne hv]
  | @extend p u n j q e _ hj _ _ =>
    simp only [AuctionIterate.mkWalk_walk, AuctionIterate.mkWalk_term] at hinv
    by_cases hv : v = n
    · rw [AuctionIterate.mkWalk_price, AuctionIterate.mkWalk_price, hv, Function.update_self]
      rw [downhillPathProperty_cons, isLevelOrDownhill_iff] at hinv
      exact withTop_coe_le_sub_iff.mp hinv.2
    · simp [Function.update_of_ne hv]
  | @contract p u n j q e _ hj hcond =>
    simp only [AuctionIterate.mkWalk_walk, AuctionIterate.mkWalk_term] at hinv
    by_cases hv : v = n
    · rw [AuctionIterate.mkWalk_price, AuctionIterate.mkWalk_price, hv, Function.update_self]
      rw [downhillPathProperty_cons, isLevelOrDownhill_iff] at hinv
      have h1 : p n ≤ p u + ((-a u n : ℝ) : WithTop ℝ) := withTop_coe_le_sub_iff.mp hinv.2
      have h2 : p u + ((-a u n : ℝ) : WithTop ℝ) ≤ (a n j : WithTop ℝ) + p j :=
        withTop_sub_coe_le_iff.mp (by simpa [add_assoc] using hcond)
      exact (h1.trans h2).trans (withTop_add_le_self_of_nonneg _ hε)
    · simp [Function.update_of_ne hv]

/-- `AWPCInvariant` is preserved by every `AWPCStep` under `D.IsLoopless`,
`NonnegCycleWeights D a`, and `0 ≤ ε`. -/
theorem AWPCStep.invariant_preserve {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V}
    {it it' : AuctionIterate D s} (hinv : AWPCInvariant a it)
    (hstep : AWPCStep D a ε s t it it') : AWPCInvariant a it' := by
  rw [awpcInvariant_iff] at hinv ⊢
  rcases hinv with ⟨hdh, hpath, htop⟩
  cases hstep with
  | @extendOrigin p hst j hj e =>
    rw [isMinSucc_iff] at hj
    simp only [AuctionIterate.mkWalk_walk] at hdh hpath ⊢
    have hsj : s ≠ j := hloop.ne_of_adj hj.1
    refine ⟨?_, ?_, ?_⟩
    · rw [downhillPathProperty_cons, allLevel_nil, isLevelOrDownhill_iff, Function.update_self,
        Function.update_of_ne hsj.symm]
      exact ⟨trivial, (withTop_add_le_self_of_nonneg _ hε).trans (le_max_right _ _)⟩
    · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
        List.concat_eq_append, List.singleton_append, List.nodup_cons, List.mem_singleton]
      exact ⟨hsj, List.nodup_singleton _⟩
    · intro x y hx hxy
      rw [topClosed_iff] at htop
      by_cases hy : y = s
      · rw [hy] at hxy ⊢
        rw [Function.update_self]
        by_cases hx_s : x = s
        · rw [hx_s] at hxy; exact absurd hxy (hloop.not_adj_self s)
        · rw [Function.update_of_ne hx_s] at hx
          exact top_unique ((htop hx hxy).ge.trans (le_max_left _ _))
      · rw [Function.update_of_ne hy]
        by_cases hx_s : x = s
        · rw [hx_s] at hxy hx
          rw [Function.update_self, max_eq_iff] at hx
          rcases hx with ⟨hpx, _⟩ | ⟨hpx, _⟩
          · exact htop hpx hxy
          · have hmin := hj.2 y hxy
            have htop_j : (a s j : WithTop ℝ) + p j = ⊤ := by
              rw [WithTop.add_eq_top] at hpx
              exact hpx.resolve_right WithTop.coe_ne_top
            rw [htop_j, top_le_iff, WithTop.add_eq_top] at hmin
            exact hmin.resolve_left WithTop.coe_ne_top
        · rw [Function.update_of_ne hx_s] at hx
          exact htop hx hxy
  | deadendOrigin p hst hsink =>
    simp only [AuctionIterate.mkWalk_walk]
    rw [topClosed_iff] at htop ⊢
    refine ⟨by simp, ArrowWalk.isPath_nil s, fun x y hx hxy ↦ ?_⟩
    by_cases hx_s : x = s
    · rw [hx_s] at hxy; exact (hsink y hxy).elim
    · rw [Function.update_of_ne hx_s] at hx
      by_cases hy : y = s
      · simp [hy, Function.update_self]
      · rw [Function.update_of_ne hy]; exact htop hx hxy
  | @deadendContract p u n q e hnt hsink =>
    simp only [AuctionIterate.mkWalk_walk] at hdh hpath ⊢
    rw [downhillPathProperty_cons] at hdh
    rw [topClosed_iff] at htop ⊢
    have hn_notin : n ∉ q.vertices := hpath.target_notMem_vertices_of_cons
    refine ⟨?_, hpath.of_cons, fun x y hx hxy ↦ ?_⟩
    · exact (hdh.1.of_eqOn_vertices fun x hx ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hx hn_notin) _ _).downhillPathProperty
    · by_cases hx_n : x = n
      · rw [hx_n] at hxy; exact (hsink y hxy).elim
      · rw [Function.update_of_ne hx_n] at hx
        by_cases hy : y = n
        · simp [hy, Function.update_self]
        · rw [Function.update_of_ne hy]; exact htop hx hxy
  | @extend p u n j q e hnt hj e' hcond =>
    rw [isMinSucc_iff] at hj
    simp only [AuctionIterate.mkWalk_walk] at hdh hpath ⊢
    rw [downhillPathProperty_cons] at hdh
    rw [topClosed_iff] at htop ⊢
    have hn_notin : n ∉ q.vertices := hpath.target_notMem_vertices_of_cons
    have hj_notin : j ∉ (q.cons e).vertices := no_cycle_on_extend hloop hcyc e hdh.1 hj.1 hcond
    refine ⟨?_, ?_, ?_⟩
    · rw [downhillPathProperty_cons, allLevel_cons]
      have hq_all : AllLevel a (Function.update p n (p u + ((-a u n : ℝ) : WithTop ℝ))) q :=
        hdh.1.of_eqOn_vertices fun x hx ↦ Function.update_of_ne
          (ne_of_mem_of_not_mem hx hn_notin) _ _
      have hu_ne : u ≠ n := hloop.ne_of_adj e.down
      have hj_ne : j ≠ n := (hloop.ne_of_adj hj.1).symm
      refine ⟨⟨hq_all, ?_⟩, ?_⟩
      · rw [isLevel_iff, Function.update_of_ne hu_ne, Function.update_self,
          withTop_add_coe_sub_cancel]
      · rw [isLevelOrDownhill_iff, Function.update_of_ne hj_ne, Function.update_self]
        exact withTop_coe_le_sub_iff.mp (by simpa [add_assoc] using hcond.le)
    · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
      exact ⟨(ArrowWalk.isPath_def _).mp hpath, List.nodup_singleton _,
        fun x hx y hy hxy ↦ by
          rw [List.mem_singleton] at hy
          simp only [AuctionIterate.mkWalk_term] at hy
          rw [← hy, ← hxy] at hj_notin
          exact hj_notin hx⟩
    · intro x y hx hxy
      by_cases hy_n : y = n
      · rw [hy_n] at hxy ⊢
        simp only [Function.update_self]
        by_cases hx_n : x = n
        · rw [hx_n] at hxy; exact absurd hxy (hloop.not_adj_self n)
        · rw [Function.update_of_ne hx_n] at hx
          have hpu_top : p n = ⊤ := htop hx hxy
          have hpj_top : p j = ⊤ := htop hpu_top hj.1
          rw [hpj_top, add_top] at hcond
          exact absurd hcond (not_lt_of_ge le_top)
      · rw [Function.update_of_ne hy_n]
        by_cases hx_n : x = n
        · rw [hx_n] at hxy hx
          rw [Function.update_self] at hx
          have hpu_top : p u = ⊤ := by
            cases hpu : p u with
            | top => rfl
            | coe r =>
              rw [hpu, ← WithTop.coe_add] at hx
              exact absurd hx WithTop.coe_ne_top
          exact htop (htop hpu_top e.down) hxy
        · rw [Function.update_of_ne hx_n] at hx
          exact htop hx hxy
  | @contract p u n j q e hnt hj hcond =>
    rw [isMinSucc_iff] at hj
    simp only [AuctionIterate.mkWalk_walk] at hdh hpath ⊢
    rw [downhillPathProperty_cons] at hdh
    rw [topClosed_iff] at htop ⊢
    have hn_notin : n ∉ q.vertices := hpath.target_notMem_vertices_of_cons
    refine ⟨?_, hpath.of_cons, fun x y hx hxy ↦ ?_⟩
    · exact (hdh.1.of_eqOn_vertices fun x hx ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hx hn_notin) _ _).downhillPathProperty
    · by_cases hy : y = n
      · rw [hy] at hxy ⊢
        by_cases hx_n : x = n
        · rw [hx_n] at hxy; exact absurd hxy (hloop.not_adj_self n)
        · rw [Function.update_of_ne hx_n] at hx
          have hpn : p n = ⊤ := htop hx hxy
          have hpj : p j = ⊤ := htop hpn hj.1
          simp [Function.update_self, hpj]
      · rw [Function.update_of_ne hy]
        by_cases hx_n : x = n
        · rw [hx_n] at hxy hx
          rw [Function.update_self, WithTop.add_eq_top] at hx
          rcases hx with h | h
          · rw [WithTop.add_eq_top] at h
            have hpj : p j = ⊤ := h.resolve_left WithTop.coe_ne_top
            have hmin := hj.2 y hxy
            rw [hpj, add_top, top_le_iff, WithTop.add_eq_top] at hmin
            exact hmin.resolve_left WithTop.coe_ne_top
          · exact absurd h WithTop.coe_ne_top
        · rw [Function.update_of_ne hx_n] at hx
          exact htop hx hxy

/-- In a valid `AWPCStep` contraction (c2), if `p j < ⊤` and `0 < ε`, the price of `n` strictly
increases by at least `ε`. -/
theorem AWPCStep.contract_price_add_le {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {p : V → WithTop ℝ} {s u n j : V} {q : ArrowWalk D.AdjHom s u} {e : D.AdjHom u n}
    (hinv : DownhillPathProperty a p (q.cons e))
    (hcond : p u ≤ (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j) :
    p n + (ε : WithTop ℝ) ≤ (a n j : WithTop ℝ) + p j + (ε : WithTop ℝ) := by
  rw [downhillPathProperty_cons, isLevelOrDownhill_iff] at hinv
  have h1 : p n ≤ p u + ((-a u n : ℝ) : WithTop ℝ) := withTop_coe_le_sub_iff.mp hinv.2
  have h2 : p u + ((-a u n : ℝ) : WithTop ℝ) ≤ (a n j : WithTop ℝ) + p j :=
    withTop_sub_coe_le_iff.mp (by simpa [add_assoc] using hcond)
  exact add_le_add (h1.trans h2) le_rfl

/-- `EpsCS`, `IsPath`, and `TopClosed` are preserved by every `ModAWPCStep` (Section 3.3,
footnote L456). -/
theorem ModAWPCStep.epsCS_preserve {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V}
    {it it' : AuctionIterate D s} (hcs : EpsCS a ε it.price it.walk)
    (hpath : it.walk.IsPath) (htop : TopClosed D it.price)
    (hstep : ModAWPCStep D a ε s t it it') :
    EpsCS a ε it'.price it'.walk ∧ it'.walk.IsPath ∧ TopClosed D it'.price := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  rw [epsCS_iff] at hcs ⊢
  rcases hcs with ⟨harc, hmod⟩
  rw [topClosed_iff] at htop
  cases hstep with
  | @extendOrigin p hst j hj e =>
    rw [isMinSucc_iff] at hj
    simp only [AuctionIterate.mkWalk_walk] at hmod hpath ⊢
    have hsj : s ≠ j := hloop.ne_of_adj hj.1
    refine ⟨⟨fun x y hxy ↦ ?_, ?_⟩, ?_, ?_⟩
    · by_cases hx : x = s
      · rw [hx] at hxy ⊢
        rw [Function.update_self]
        have hy : y ≠ s := (hloop.ne_of_adj hxy).symm
        rw [Function.update_of_ne hy]
        exact max_le (harc s y hxy) (add_le_add (hj.2 y hxy) le_rfl)
      · rw [Function.update_of_ne hx]
        by_cases hy : y = s
        · rw [hy] at hxy ⊢
          rw [Function.update_self]
          exact (harc x s hxy).trans (add_le_add (add_le_add le_rfl (le_max_left _ _)) le_rfl)
        · rw [Function.update_of_ne hy]; exact harc x y hxy
    · rw [modDownhillPathProperty_cons, modDownhillPathProperty_nil, isLevelOrDownhill_iff,
        Function.update_self, Function.update_of_ne hsj.symm]
      exact ⟨trivial, (withTop_add_le_self_of_nonneg _ hε).trans (le_max_right _ _)⟩
    · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
        List.concat_eq_append, List.singleton_append, List.nodup_cons, List.mem_singleton]
      exact ⟨hsj, List.nodup_singleton _⟩
    · intro x y hx hxy
      by_cases hy : y = s
      · rw [hy] at hxy ⊢
        rw [Function.update_self]
        by_cases hx_s : x = s
        · rw [hx_s] at hxy; exact absurd hxy (hloop.not_adj_self s)
        · rw [Function.update_of_ne hx_s] at hx
          exact top_unique ((htop hx hxy).ge.trans (le_max_left _ _))
      · rw [Function.update_of_ne hy]
        by_cases hx_s : x = s
        · rw [hx_s] at hxy hx
          rw [Function.update_self, max_eq_iff] at hx
          rcases hx with ⟨hpx, _⟩ | ⟨hpx, _⟩
          · exact htop hpx hxy
          · have hmin := hj.2 y hxy
            rw [WithTop.add_eq_top] at hpx
            have htop_j : (a s j : WithTop ℝ) + p j = ⊤ :=
              hpx.resolve_right WithTop.coe_ne_top
            rw [htop_j, top_le_iff, WithTop.add_eq_top] at hmin
            exact hmin.resolve_left WithTop.coe_ne_top
        · rw [Function.update_of_ne hx_s] at hx
          exact htop hx hxy
  | deadendOrigin p hst hsink =>
    simp only [AuctionIterate.mkWalk_walk]
    refine ⟨⟨fun x y hxy ↦ ?_, by simp⟩, ArrowWalk.isPath_nil s, fun x y hx hxy ↦ ?_⟩
    · by_cases hx : x = s
      · rw [hx] at hxy; exact (hsink y hxy).elim
      · rw [Function.update_of_ne hx]
        by_cases hy : y = s
        · simp [hy, Function.update_self]
        · rw [Function.update_of_ne hy]; exact harc x y hxy
    · by_cases hx_s : x = s
      · rw [hx_s] at hxy; exact (hsink y hxy).elim
      · rw [Function.update_of_ne hx_s] at hx
        by_cases hy : y = s
        · simp [hy, Function.update_self]
        · rw [Function.update_of_ne hy]; exact htop hx hxy
  | @deadendContract p u n q e hnt hsink =>
    simp only [AuctionIterate.mkWalk_walk] at hmod hpath ⊢
    rw [modDownhillPathProperty_cons] at hmod
    have hn_notin : n ∉ q.vertices := hpath.target_notMem_vertices_of_cons
    refine ⟨⟨fun x y hxy ↦ ?_, ?_⟩, hpath.of_cons, fun x y hx hxy ↦ ?_⟩
    · by_cases hx : x = n
      · rw [hx] at hxy; exact (hsink y hxy).elim
      · rw [Function.update_of_ne hx]
        by_cases hy : y = n
        · simp [hy, Function.update_self]
        · rw [Function.update_of_ne hy]; exact harc x y hxy
    · exact hmod.1.of_eqOn_vertices fun x hx ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hx hn_notin) _ _
    · by_cases hx_n : x = n
      · rw [hx_n] at hxy; exact (hsink y hxy).elim
      · rw [Function.update_of_ne hx_n] at hx
        by_cases hy : y = n
        · simp [hy, Function.update_self]
        · rw [Function.update_of_ne hy]; exact htop hx hxy
  | @extend p u n j q e hnt hj e' hcond =>
    rw [isMinSucc_iff] at hj
    simp only [AuctionIterate.mkWalk_walk] at hmod hpath ⊢
    rw [modDownhillPathProperty_cons] at hmod
    have hn_notin : n ∉ q.vertices := hpath.target_notMem_vertices_of_cons
    have hno_cyc : j ∉ (q.cons e).vertices := by
      intro hj_mem
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hj_mem
      rcases hj_mem with hjq | hjn
      · obtain ⟨q₁, q₂, hq_eq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices q hjq
        have hq₂_mod : ModDownhillPathProperty a p q₂ := by
          rw [hq_eq] at hmod
          exact hmod.1.of_comp_right
        have htel := hq₂_mod.telescoping
        have hcyc_w : walkWeight a ((q₂.cons e).cons ⟨hj.1⟩) ≥ 0 :=
          (nonnegCycleWeights_iff D a).mp hcyc j ((q₂.cons e).cons ⟨hj.1⟩)
        rw [walkWeight_cons, walkWeight_cons] at hcyc_w
        cases hpu : p u with
        | top =>
          have hpn : p n = ⊤ := htop hpu e.down
          have hpj : p j = ⊤ := htop hpn hj.1
          rw [hpj, add_top] at hcond
          exact not_lt_of_ge le_top hcond
        | coe pu =>
          cases hpj : p j with
          | top =>
            rw [hpj, add_top] at hcond
            exact not_lt_of_ge le_top hcond
          | coe pj =>
            rw [hpu, hpj, ← WithTop.coe_add, WithTop.coe_le_coe] at htel
            rw [hpu, hpj, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hcond
            linarith
      · rw [hjn] at hj
        exact hloop.not_adj_self n hj.1
    have hpn_le : p n ≤ min (p u + ((-a u n : ℝ) : WithTop ℝ))
        ((a n j : WithTop ℝ) + p j + (ε : WithTop ℝ)) :=
      le_min (withTop_coe_le_sub_iff.mp ((isLevelOrDownhill_iff _ _ _ _).mp hmod.2))
        (harc n j hj.1)
    have hu_ne : u ≠ n := hloop.ne_of_adj e.down
    have hj_ne : j ≠ n := (hloop.ne_of_adj hj.1).symm
    refine ⟨⟨fun x y hxy ↦ ?_, ?_⟩, ?_, ?_⟩
    · by_cases hx : x = n
      · rw [hx] at hxy ⊢
        rw [Function.update_self]
        have hy : y ≠ n := (hloop.ne_of_adj hxy).symm
        rw [Function.update_of_ne hy]
        exact (min_le_right _ _).trans (add_le_add (hj.2 y hxy) le_rfl)
      · rw [Function.update_of_ne hx]
        by_cases hy : y = n
        · rw [hy] at hxy ⊢
          rw [Function.update_self]
          exact (harc x n hxy).trans (add_le_add (add_le_add le_rfl hpn_le) le_rfl)
        · rw [Function.update_of_ne hy]; exact harc x y hxy
    · rw [modDownhillPathProperty_cons, modDownhillPathProperty_cons]
      have hq_mod : ModDownhillPathProperty a
          (Function.update p n (min (p u + ((-a u n : ℝ) : WithTop ℝ))
            ((a n j : WithTop ℝ) + p j + (ε : WithTop ℝ)))) q :=
        hmod.1.of_eqOn_vertices fun x hx ↦
          Function.update_of_ne (ne_of_mem_of_not_mem hx hn_notin) _ _
      refine ⟨⟨hq_mod, ?_⟩, ?_⟩
      · rw [isLevelOrDownhill_iff, Function.update_of_ne hu_ne, Function.update_self]
        exact withTop_coe_le_sub_iff.mpr (min_le_left _ _)
      · rw [isLevelOrDownhill_iff, Function.update_of_ne hj_ne, Function.update_self]
        refine le_min ?_ (withTop_add_le_self_of_nonneg _ hε)
        exact withTop_coe_le_sub_iff.mp (by simpa [add_assoc] using hcond.le)
    · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
      exact ⟨(ArrowWalk.isPath_def _).mp hpath, List.nodup_singleton _,
        fun x hx y hy hxy ↦ by
          rw [List.mem_singleton] at hy
          simp only [AuctionIterate.mkWalk_term] at hy
          rw [← hy, ← hxy] at hno_cyc
          exact hno_cyc hx⟩
    · intro x y hx hxy
      by_cases hy : y = n
      · rw [hy] at hxy ⊢
        rw [Function.update_self]
        by_cases hx_n : x = n
        · rw [hx_n] at hxy; exact absurd hxy (hloop.not_adj_self n)
        · rw [Function.update_of_ne hx_n] at hx
          exact top_unique ((htop hx hxy).ge.trans hpn_le)
      · rw [Function.update_of_ne hy]
        by_cases hx_n : x = n
        · rw [hx_n] at hxy hx
          rw [Function.update_self, min_eq_top] at hx
          have hpu : p u = ⊤ := by
            cases h : p u with
            | top => rfl
            | coe r =>
              have h1 := hx.1
              simp [h] at h1
          exact htop (htop hpu e.down) hxy
        · rw [Function.update_of_ne hx_n] at hx
          exact htop hx hxy
  | @contract p u n j q e hnt hj hcond =>
    rw [isMinSucc_iff] at hj
    simp only [AuctionIterate.mkWalk_walk] at hmod hpath ⊢
    rw [modDownhillPathProperty_cons] at hmod
    have hn_notin : n ∉ q.vertices := hpath.target_notMem_vertices_of_cons
    have hpn_le : p n ≤ (a n j : WithTop ℝ) + p j + (ε : WithTop ℝ) := harc n j hj.1
    refine ⟨⟨fun x y hxy ↦ ?_, ?_⟩, hpath.of_cons, fun x y hx hxy ↦ ?_⟩
    · by_cases hx : x = n
      · rw [hx] at hxy ⊢
        rw [Function.update_self]
        have hy : y ≠ n := (hloop.ne_of_adj hxy).symm
        rw [Function.update_of_ne hy]
        exact add_le_add (hj.2 y hxy) le_rfl
      · rw [Function.update_of_ne hx]
        by_cases hy : y = n
        · rw [hy] at hxy ⊢
          rw [Function.update_self]
          exact (harc x n hxy).trans (add_le_add (add_le_add le_rfl hpn_le) le_rfl)
        · rw [Function.update_of_ne hy]; exact harc x y hxy
    · exact hmod.1.of_eqOn_vertices fun x hx ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hx hn_notin) _ _
    · by_cases hy : y = n
      · rw [hy] at hxy ⊢
        rw [Function.update_self]
        by_cases hx_n : x = n
        · rw [hx_n] at hxy; exact absurd hxy (hloop.not_adj_self n)
        · rw [Function.update_of_ne hx_n] at hx
          exact top_unique ((htop hx hxy).ge.trans hpn_le)
      · rw [Function.update_of_ne hy]
        by_cases hx_n : x = n
        · rw [hx_n] at hxy hx
          rw [Function.update_self, WithTop.add_eq_top] at hx
          rcases hx with h | h
          · rw [WithTop.add_eq_top] at h
            have hpj : p j = ⊤ := h.resolve_left WithTop.coe_ne_top
            have hmin := hj.2 y hxy
            rw [hpj, add_top, top_le_iff, WithTop.add_eq_top] at hmin
            exact hmin.resolve_left WithTop.coe_ne_top
          · exact absurd h WithTop.coe_ne_top
        · rw [Function.update_of_ne hx_n] at hx
          exact htop hx hxy

/-- Every valid `ModAWPCStep` does not decrease any node price when `EpsCS` holds. -/
theorem ModAWPCStep.price_mono {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (hcs : EpsCS a ε it.price it.walk)
    (hstep : ModAWPCStep D a ε s t it it') (v : V) :
    it.price v ≤ it'.price v := by
  rw [epsCS_iff] at hcs
  rcases hcs with ⟨harc, hmod⟩
  cases hstep with
  | extendOrigin p _ hj _ =>
    by_cases hv : v = s
    · simp [hv, Function.update_self]
    · simp [Function.update_of_ne hv]
  | deadendOrigin p _ _ =>
    by_cases hv : v = s
    · simp [hv, Function.update_self]
    · simp [Function.update_of_ne hv]
  | @deadendContract p u n q e _ _ =>
    by_cases hv : v = n
    · simp [hv, Function.update_self]
    · simp [Function.update_of_ne hv]
  | @extend p u n j q e _ hj _ _ =>
    rw [isMinSucc_iff] at hj
    simp only [AuctionIterate.mkWalk_walk, AuctionIterate.mkWalk_term] at hmod
    by_cases hv : v = n
    · rw [AuctionIterate.mkWalk_price, AuctionIterate.mkWalk_price, hv, Function.update_self]
      rw [modDownhillPathProperty_cons, isLevelOrDownhill_iff] at hmod
      exact le_min (withTop_coe_le_sub_iff.mp hmod.2) (harc n j hj.1)
    · simp [Function.update_of_ne hv]
  | @contract p u n j q e _ hj _ =>
    rw [isMinSucc_iff] at hj
    by_cases hv : v = n
    · rw [AuctionIterate.mkWalk_price, AuctionIterate.mkWalk_price, hv, Function.update_self]
      exact harc n j hj.1
    · simp [Function.update_of_ne hv]

/-- Along any `IsAWPCRun`, `AWPCInvariant` holds at every step. -/
theorem IsAWPCRun.invariant {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V} {p₀ : V → ℝ}
    {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq) (m : ℕ) :
    AWPCInvariant a (seq m) := by
  rw [isAWPCRun_iff] at hrun
  induction m with
  | zero =>
    rw [hrun.1]
    exact awpcInvariant_init D a s p₀
  | succ m ih =>
    rcases hrun.2 m with ⟨_, hst⟩ | hstep
    · rw [hst]; exact ih
    · exact hstep.invariant_preserve hloop hcyc hε ih

/-- Along any `IsAWPCRun`, node prices are monotone nondecreasing (`k ≤ m → p_k ≤ p_m`). -/
theorem IsAWPCRun.price_mono_of_le {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V} {p₀ : V → ℝ}
    {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq) {k m : ℕ}
    (hkm : k ≤ m) (v : V) :
    (seq k).price v ≤ (seq m).price v := by
  have hinv := fun n ↦ hrun.invariant hloop hcyc hε n
  rw [isAWPCRun_iff] at hrun
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rcases hrun.2 m with ⟨_, hst⟩ | hstep
    · rw [hst]
    · exact hstep.price_mono hε ((awpcInvariant_iff _ _).mp (hinv m)).1 v

/-- Along any `IsModAWPCRun` starting from `ε`-CS prices at `s`, `EpsCS`, `IsPath`, and
`TopClosed` hold at every step. -/
theorem IsModAWPCRun.invariant {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V} {p₀ : V → ℝ}
    (hp₀ : ∀ i j : V, D.Adj i j → p₀ i ≤ a i j + p₀ j + ε)
    {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq) (m : ℕ) :
    EpsCS a ε (seq m).price (seq m).walk ∧ (seq m).walk.IsPath ∧ TopClosed D (seq m).price := by
  rw [isModAWPCRun_iff] at hrun
  induction m with
  | zero =>
    rw [hrun.1, epsCS_iff, topClosed_iff]
    refine ⟨⟨fun i j hij ↦ ?_, by simp⟩, ArrowWalk.isPath_nil s, fun x _ hx _ ↦ ?_⟩
    · change (p₀ i : WithTop ℝ) ≤ (a i j : WithTop ℝ) + (p₀ j : WithTop ℝ) + (ε : WithTop ℝ)
      exact_mod_cast hp₀ i j hij
    · exact absurd hx WithTop.coe_ne_top
  | succ m ih =>
    rcases hrun.2 m with ⟨_, hst⟩ | hstep
    · rw [hst]; exact ih
    · exact hstep.epsCS_preserve hloop hcyc hε ih.1 ih.2.1 ih.2.2

/-- Along any `IsModAWPCRun` starting from `ε`-CS prices, node prices are monotone nondecreasing. -/
theorem IsModAWPCRun.price_mono_of_le {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V} {p₀ : V → ℝ}
    (hp₀ : ∀ i j : V, D.Adj i j → p₀ i ≤ a i j + p₀ j + ε)
    {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq) {k m : ℕ}
    (hkm : k ≤ m) (v : V) :
    (seq k).price v ≤ (seq m).price v := by
  have hinv := fun n ↦ hrun.invariant hloop hcyc hε hp₀ n
  rw [isModAWPCRun_iff] at hrun
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rcases hrun.2 m with ⟨_, hst⟩ | hstep
    · rw [hst]
    · exact hstep.price_mono (hinv m).1 v

end Invariants

end Papers.arxiv_2207_09588
