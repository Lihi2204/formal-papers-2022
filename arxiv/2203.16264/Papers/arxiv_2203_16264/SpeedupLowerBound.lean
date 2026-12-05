module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Speedup Lower Bound for Adversarial Evolvers (`thm:twominus`)

This module formalizes Subsection 5.3 (`thm:twominus`, `main.tex:409-437`) of Aditya Acharya and
David M. Mount, *Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`), via an
explicit, self-contained formalization of the Biniaz et al. winged-tree construction and optimal
adjacent-swap schedule (proved unconditionally under standard Lean axioms).

## Main definitions

* `WingedVertex`: vertices of the `(α, β, r)` winged tree (`1 + β * α + α + r` vertices: a central
  vertex, `β` path wings of length `α`, `α` tail leaves, and `r` extra leaves).
* `wingedTree`: the tree graph on `WingedVertex α β r`.
* `wingedTarget`: the cyclically wing-permuted target labeling `T₁`.
* `cyclicShiftSwaps`: explicit sequence of `(β + 1) * (α * (α + 1) / 2 + 2 * α)` adjacent edge
  swaps transforming `Equiv.refl _` (`T₀`) into `wingedTarget` (`T₁`) for odd `β ≥ 3`.

## Main results

* `isTree_wingedTree`: `wingedTree α β r` is a tree.
* `overallDist_wingedTarget_refl`: `overallDist (wingedTree α β r) (wingedTarget α β r)
  (Equiv.refl _) = β * α * (α + 1)` for `β ≥ 2`.
* `applySwapList_cyclicShiftSwaps`: `cyclicShiftSwaps` transforms `T₀` into `T₁` in exactly
  `(β + 1) * (α * (α + 1) / 2 + 2 * α)` swaps.
* `speedup_lower_bound_of_exact_at_t0`: Theorem `thm:twominus` at fixed `t₁ > t₀` when
  `D(t₀) = 0` (`main.tex:424-436`).
* `speedup_lower_bound`: unconditional Theorem `thm:twominus` for any `δ ∈ (0, 2)`, any `t₀`,
  any tree size `n ≥ N₀(δ)`, any finite label type `L`, any class-`C` algorithm `A`, and any
  initial state `st₀` (arbitrary initial true and hypothesized labelings).
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph

section WingedTreeConstruction

/-- Vertices of the winged tree with `β` wings of length `α`, `α` tail leaves, a central vertex,
and `r` additional dummy leaves attached to the center (allowing every sufficiently large `n`). -/
inductive WingedVertex (α β r : ℕ) : Type
  | center : WingedVertex α β r
  | wing : Fin β → Fin α → WingedVertex α β r
  | tail : Fin α → WingedVertex α β r
  | extra : Fin r → WingedVertex α β r
  deriving DecidableEq

/-- Equivalence packaging `WingedVertex α β r` as a finite sum of standard types. -/
def wingedVertexEquiv (α β r : ℕ) :
    WingedVertex α β r ≃ Unit ⊕ (Fin β × Fin α) ⊕ Fin α ⊕ Fin r where
  toFun
    | .center => Sum.inl ()
    | .wing b i => Sum.inr (Sum.inl (b, i))
    | .tail i => Sum.inr (Sum.inr (Sum.inl i))
    | .extra j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl () => .center
    | Sum.inr (Sum.inl (b, i)) => .wing b i
    | Sum.inr (Sum.inr (Sum.inl i)) => .tail i
    | Sum.inr (Sum.inr (Sum.inr j)) => .extra j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟨_, _⟩⟩ | _ | _ <;> rfl

instance instFintypeWingedVertex (α β r : ℕ) : Fintype (WingedVertex α β r) :=
  Fintype.ofEquiv _ (wingedVertexEquiv α β r).symm

instance instNonemptyWingedVertex (α β r : ℕ) : Nonempty (WingedVertex α β r) :=
  ⟨.center⟩

/-- Number of vertices in `WingedVertex α β r` is `1 + β * α + α + r`. -/
theorem card_wingedVertex (α β r : ℕ) :
    Fintype.card (WingedVertex α β r) = 1 + β * α + α + r := by
  rw [Fintype.card_congr (wingedVertexEquiv α β r)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Distance from `center` in the winged tree. -/
def wingedDepth {α β r : ℕ} : WingedVertex α β r → ℕ
  | .center => 0
  | .wing _ i => i.val + 1
  | .tail _ => 1
  | .extra _ => 1

/-- Parent pointer toward `center` in the winged tree. -/
def wingedParent {α β r : ℕ} : WingedVertex α β r → WingedVertex α β r
  | .center => .center
  | .wing b i =>
      if h : i.val = 0 then .center else .wing b ⟨i.val - 1, by omega⟩
  | .tail _ => .center
  | .extra _ => .center

/-- Parent strictly decreases depth on every non-center vertex. -/
theorem wingedDepth_parent_lt {α β r : ℕ} {u : WingedVertex α β r} (hu : u ≠ .center) :
    wingedDepth (wingedParent u) + 1 = wingedDepth u := by
  cases u with
  | center => exact absurd rfl hu
  | wing b i =>
    simp only [wingedParent, wingedDepth]
    split_ifs with h
    · simp [h]
    · dsimp only; omega
  | tail i => rfl
  | extra j => rfl

/-- The winged tree graph `wingedTree α β r` (`main.tex:416`). -/
def wingedTree (α β r : ℕ) : SimpleGraph (WingedVertex α β r) where
  Adj u v := (u ≠ .center ∧ wingedParent u = v) ∨ (v ≠ .center ∧ wingedParent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · have := wingedDepth_parent_lt hu; rw [hp] at this; omega
    · have := wingedDepth_parent_lt hu; rw [hp] at this; omega⟩

private instance instDecidableRelWingedTreeAdj (α β r : ℕ) :
    DecidableRel (wingedTree α β r).Adj := fun u v ↦ by
  unfold wingedTree
  infer_instance

/-- Every edge in `wingedTree` connects a vertex to its parent, so `wingedDepth` changes by `1`. -/
theorem wingedTree_adj_depth {α β r : ℕ} {u v : WingedVertex α β r}
    (h : (wingedTree α β r).Adj u v) :
    wingedDepth u + 1 = wingedDepth v ∨ wingedDepth v + 1 = wingedDepth u := by
  rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
  · right; have := wingedDepth_parent_lt hu; rw [hp] at this; exact this
  · left; have := wingedDepth_parent_lt hv; rw [hp] at this; exact this

/-- `wingedTree α β r` is a finite tree. -/
theorem isTree_wingedTree (α β r : ℕ) : (wingedTree α β r).IsTree := by
  classical
  have : Fintype (wingedTree α β r).edgeSet := Fintype.ofFinite _
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach_center : ∀ u : WingedVertex α β r, (wingedTree α β r).Reachable u .center := by
    intro u
    induction hd : wingedDepth u generalizing u with
    | zero =>
      cases u with
      | center => exact SimpleGraph.Reachable.refl _
      | wing _ _ => simp [wingedDepth] at hd
      | tail _ => simp [wingedDepth] at hd
      | extra _ => simp [wingedDepth] at hd
    | succ d ih =>
      have hu : u ≠ .center := by intro h; subst h; simp [wingedDepth] at hd
      have hadj : (wingedTree α β r).Adj u (wingedParent u) := Or.inl ⟨hu, rfl⟩
      have hdp : wingedDepth (wingedParent u) = d := by
        have := wingedDepth_parent_lt hu; omega
      exact hadj.reachable.trans (ih (wingedParent u) hdp)
  refine ⟨⟨fun u v ↦ (hreach_center u).trans (hreach_center v).symm⟩, ?_⟩
  simp only [Nat.card_eq_fintype_card]
  -- Biject non-center vertices with edges via `u ↦ s(u, wingedParent u)`.
  have hbij :
      (Finset.univ.filter fun u : WingedVertex α β r ↦ u ≠ .center).card =
        (Finset.univ : Finset (wingedTree α β r).edgeSet).card := by
    refine Finset.card_bij
      (fun u hu ↦ ⟨s(u, wingedParent u), (mem_edgeSet (G := wingedTree α β r)).mpr
        (Or.inl ⟨(Finset.mem_filter.mp hu).2, rfl⟩)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne1 : u₁ ≠ .center := (Finset.mem_filter.mp hu₁).2
      have hne2 : u₂ ≠ .center := (Finset.mem_filter.mp hu₂).2
      have hd1 := wingedDepth_parent_lt hne1
      have hd2 := wingedDepth_parent_lt hne2
      have hsym : s(u₁, wingedParent u₁) = s(u₂, wingedParent u₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · rfl
      · rw [h2, h1] at hd1; omega
    · intro e _
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        have hadj : (wingedTree α β r).Adj u v := (mem_edgeSet (G := wingedTree α β r)).mp hes
        rcases hadj with ⟨hu, hp⟩ | ⟨hv, hp⟩
        · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
          apply Subtype.ext; dsimp; rw [hp]
        · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
          apply Subtype.ext; dsimp; rw [hp]; exact Sym2.eq_swap
  have hcard_nonc :
      (Finset.univ.filter fun u : WingedVertex α β r ↦ u ≠ .center).card + 1 =
        Fintype.card (WingedVertex α β r) := by
    have h1 := Finset.card_erase_of_mem
      (Finset.mem_univ (WingedVertex.center (α := α) (β := β) (r := r)))
    have hfilt : (Finset.univ.filter fun u : WingedVertex α β r ↦ u ≠ .center) =
        Finset.univ.erase .center := by
      ext u; simp
    rw [hfilt, h1, Finset.card_univ]
    have hpos : 0 < Fintype.card (WingedVertex α β r) := by rw [card_wingedVertex]; omega
    omega
  rw [← Finset.card_univ, ← hbij]
  exact hcard_nonc

/-- Exact distance from any vertex `u` to `center` in `wingedTree` equals `wingedDepth u`. -/
theorem dist_wingedTree_center {α β r : ℕ} (u : WingedVertex α β r) :
    (wingedTree α β r).dist u .center = wingedDepth u := by
  have hle : (wingedTree α β r).dist u .center ≤ wingedDepth u := by
    induction hd : wingedDepth u generalizing u with
    | zero =>
      cases u with
      | center => simp
      | wing _ _ => simp [wingedDepth] at hd
      | tail _ => simp [wingedDepth] at hd
      | extra _ => simp [wingedDepth] at hd
    | succ d ih =>
      have hu : u ≠ .center := by intro h; subst h; simp [wingedDepth] at hd
      have hadj : (wingedTree α β r).Adj u (wingedParent u) := Or.inl ⟨hu, rfl⟩
      have hdp : wingedDepth (wingedParent u) = d := by
        have := wingedDepth_parent_lt hu; omega
      have htri := (isTree_wingedTree α β r).connected.dist_triangle
        (u := u) (v := wingedParent u) (w := .center)
      have h1 : (wingedTree α β r).dist u (wingedParent u) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h2 := ih (wingedParent u) hdp
      omega
  have hge : wingedDepth u ≤ (wingedTree α β r).dist u .center := by
    have hwalk : ∀ {x y : WingedVertex α β r} (p : (wingedTree α β r).Walk x y),
        wingedDepth x ≤ wingedDepth y + p.length := by
      intro x y p
      induction p with
      | nil => simp
      | @cons a b c hadj p ih =>
        have hstep := wingedTree_adj_depth hadj
        simp only [SimpleGraph.Walk.length_cons]
        omega
    obtain ⟨p, hp⟩ := (isTree_wingedTree α β r).connected.exists_walk_length_eq_dist u .center
    have h := hwalk p
    rw [hp] at h
    simpa [wingedDepth] using h
  omega

/-- Exact distance between two vertices on distinct wings `b ≠ b'` in `wingedTree`. -/
theorem dist_wingedTree_wing_ne {α β r : ℕ} {b b' : Fin β} (hbb' : b ≠ b') (i j : Fin α) :
    (wingedTree α β r).dist (.wing b i) (.wing b' j) = (i.val + 1) + (j.val + 1) := by
  have hle : (wingedTree α β r).dist (.wing b i) (.wing b' j) ≤ (i.val + 1) + (j.val + 1) := by
    have htri := (isTree_wingedTree α β r).connected.dist_triangle
      (u := .wing b i) (v := .center) (w := .wing b' j)
    rw [dist_wingedTree_center, SimpleGraph.dist_comm (u := WingedVertex.center),
      dist_wingedTree_center] at htri
    simpa [wingedDepth] using htri
  have hge : (i.val + 1) + (j.val + 1) ≤ (wingedTree α β r).dist (.wing b i) (.wing b' j) := by
    -- Any walk starting in wing `b` and ending outside wing `b` visits `center`.
    let inWing : WingedVertex α β r → Bool
      | .wing b₀ _ => decide (b₀ = b)
      | _ => false
    have hedge_exit : ∀ {x y : WingedVertex α β r}, (wingedTree α β r).Adj x y →
        inWing x = true → inWing y = false → y = .center := by
      intro x y hadj hx hy
      cases x with
      | center => simp [inWing] at hx
      | tail _ => simp [inWing] at hx
      | extra _ => simp [inWing] at hx
      | wing bx ix =>
        have hbx : bx = b := of_decide_eq_true hx
        subst hbx
        rcases hadj with ⟨_, hp⟩ | ⟨hyne, hp⟩
        · simp only [wingedParent] at hp
          split_ifs at hp with h0
          · exact hp.symm
          · subst hp; simp [inWing] at hy
        · cases y with
          | center => rfl
          | tail _ => simp [wingedParent] at hp
          | extra _ => simp [wingedParent] at hp
          | wing by_ iy =>
            simp only [wingedParent] at hp
            split_ifs at hp; cases hp
            simp [inWing] at hy
    have hvis : ∀ {x y : WingedVertex α β r} (p : (wingedTree α β r).Walk x y),
        inWing x = true → inWing y = false → WingedVertex.center ∈ p.support := by
      intro x y p
      induction p with
      | nil => intro h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
      | @cons a b₀ c hadj p ih =>
        intro ha hc
        by_cases hb : inWing b₀ = true
        · exact List.mem_cons_of_mem a (ih hb hc)
        · have hbf : inWing b₀ = false := by cases h : inWing b₀ <;> simp_all
          have hcent := hedge_exit hadj ha hbf
          subst hcent
          exact List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support p)
    obtain ⟨p, hp⟩ := (isTree_wingedTree α β r).connected.exists_walk_length_eq_dist
      (.wing b i) (.wing b' j)
    have hcent : WingedVertex.center ∈ p.support :=
      hvis p (by simp [inWing]) (by simp [inWing, hbb'.symm])
    let p₁ := p.takeUntil .center hcent
    let p₂ := p.dropUntil .center hcent
    have hlen : p₁.length + p₂.length = p.length := by
      have hcat := SimpleGraph.Walk.take_spec p hcent
      have := congrArg SimpleGraph.Walk.length hcat
      rw [SimpleGraph.Walk.length_append] at this
      exact this
    have hd1 : (wingedTree α β r).dist (.wing b i) .center ≤ p₁.length :=
      SimpleGraph.dist_le p₁
    have hd2 : (wingedTree α β r).dist .center (.wing b' j) ≤ p₂.length :=
      SimpleGraph.dist_le p₂
    rw [dist_wingedTree_center] at hd1
    rw [SimpleGraph.dist_comm, dist_wingedTree_center] at hd2
    simp only [wingedDepth] at hd1 hd2
    omega
  omega

/-- Target labeling `T₁` (`main.tex:416`): cyclically shifts wing `b` to `(b + 1) % β`, leaving
`center`, `tail`, and `extra` fixed. -/
def wingedTarget (α β r : ℕ) (hβ : 0 < β) :
    WingedVertex α β r ≃ WingedVertex α β r where
  toFun
    | .center => .center
    | .wing b i => .wing ⟨(b.val + 1) % β, Nat.mod_lt _ hβ⟩ i
    | .tail i => .tail i
    | .extra j => .extra j
  invFun
    | .center => .center
    | .wing b i => .wing ⟨(b.val + β - 1) % β, Nat.mod_lt _ hβ⟩ i
    | .tail i => .tail i
    | .extra j => .extra j
  left_inv x := by
    cases x with
    | center => rfl
    | tail _ => rfl
    | extra _ => rfl
    | wing b i =>
      dsimp only
      congr 1; apply Fin.ext; dsimp
      have hb := b.isLt
      by_cases h : b.val + 1 < β
      · rw [Nat.mod_eq_of_lt h, show b.val + 1 + β - 1 = b.val + β by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      · have heq : b.val + 1 = β := by omega
        rw [heq, Nat.mod_self, zero_add, show β - 1 = b.val by omega, Nat.mod_eq_of_lt hb]
  right_inv x := by
    cases x with
    | center => rfl
    | tail _ => rfl
    | extra _ => rfl
    | wing b i =>
      dsimp only
      congr 1; apply Fin.ext; dsimp
      have hb := b.isLt
      by_cases h0 : b.val = 0
      · have hinner : (β - 1) % β = β - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h0, zero_add, hinner, show β - 1 + 1 = β by omega, Nat.mod_self]
      · have hinner : (b.val + β - 1) % β = b.val - 1 := by
          rw [show b.val + β - 1 = (b.val - 1) + β by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hinner, show b.val - 1 + 1 = b.val by omega, Nat.mod_eq_of_lt hb]

/-- Exact overall distance `D(T₁, T₀) = β * α * (α + 1)` (`main.tex:416`) for `β ≥ 2`. -/
theorem overallDist_wingedTarget_refl (α β r : ℕ) (hβ : 2 ≤ β) :
    overallDist (wingedTree α β r) (wingedTarget α β r (by omega))
      (Equiv.refl (WingedVertex α β r)) = β * α * (α + 1) := by
  rw [overallDist_eq_sum]
  rw [Fintype.sum_equiv (wingedVertexEquiv α β r) _ (fun x ↦
    (wingedTree α β r).dist (wingedTarget α β r (by omega) ((wingedVertexEquiv α β r).symm x))
      ((wingedVertexEquiv α β r).symm x)) (fun x ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  have hcenter : (wingedTree α β r).dist
      (wingedTarget α β r (by omega) .center) .center = 0 := by
    simp [wingedTarget]
  have htail : ∀ i : Fin α, (wingedTree α β r).dist
      (wingedTarget α β r (by omega) (.tail i)) (.tail i) = 0 := fun i ↦ by
    simp [wingedTarget]
  have hextra : ∀ j : Fin r, (wingedTree α β r).dist
      (wingedTarget α β r (by omega) (.extra j)) (.extra j) = 0 := fun j ↦ by
    simp [wingedTarget]
  have hwing (b : Fin β) (i : Fin α) :
      (wingedTree α β r).dist
        (wingedTarget α β r (by omega) (.wing b i)) (.wing b i) = 2 * (i.val + 1) := by
    have hne : (⟨(b.val + 1) % β, Nat.mod_lt _ (by omega)⟩ : Fin β) ≠ b := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      have hb := b.isLt
      by_cases h : b.val + 1 < β
      · rw [Nat.mod_eq_of_lt h] at hval; omega
      · have : b.val + 1 = β := by omega
        rw [this, Nat.mod_self] at hval; omega
    dsimp [wingedTarget]
    rw [dist_wingedTree_wing_ne hne i i]
    omega
  simp only [wingedVertexEquiv, Equiv.coe_fn_symm_mk, hcenter, htail, hextra,
    Finset.sum_const_zero, add_zero, zero_add]
  have hinner : ∑ i : Fin α, 2 * (i.val + 1) = α * (α + 1) := by
    have hsum : ∀ a : ℕ, ∑ k ∈ Finset.range a, 2 * (k + 1) = a * (a + 1) := by
      intro a
      induction a with
      | zero => simp
      | succ a ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 * (k + 1)) α, hsum α]
  have hcongr : ∀ b : Fin β,
      ∑ i : Fin α, (wingedTree α β r).dist
        (wingedTarget α β r (by omega) (.wing b i)) (.wing b i) = α * (α + 1) := fun b ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ hwing b i, hinner]
  rw [Finset.sum_congr rfl fun b _ ↦ hcongr b]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end WingedTreeConstruction

section ExplicitSwapSchedule

/-- Apply a finite list of adjacent edge swaps sequentially to a labeling `M : L ≃ V`. -/
def applySwapList {V L : Type*} [DecidableEq V] {T : SimpleGraph V} :
    List T.edgeSet → (L ≃ V) → (L ≃ V)
  | [], M => M
  | e :: es, M => applySwapList es (swapLabels e.1 M)

/-- `applySwapList` composes over list concatenation. -/
theorem applySwapList_append {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    (l₁ l₂ : List T.edgeSet) (M : L ≃ V) :
    applySwapList (l₁ ++ l₂) M = applySwapList l₂ (applySwapList l₁ M) := by
  induction l₁ generalizing M with
  | nil => rfl
  | cons e es ih => exact ih (swapLabels e.1 M)

/-- `applySwapList` operates purely on vertices by post-composing a vertex permutation:
if `f : V → V` is the action on vertex positions (`applySwapList es M l = f (M l)`), then
equivalently `M.symm` updates by pre-composing transpositions. -/
private theorem swapLabels_symm_apply {V L : Type*} [DecidableEq V] (e : Sym2 V) (M : L ≃ V)
    (v : V) :
    (swapLabels e M).symm v = M.symm (swapSym2 e v) := by
  apply M.injective
  have h1 : swapLabels e M ((swapLabels e M).symm v) = v := (swapLabels e M).apply_symm_apply v
  rw [swapLabels_apply] at h1
  have h2 := congrArg (swapSym2 e) h1
  rw [swapSym2_involutive] at h2
  simpa using h2

/-- Edge between `center` and `tail k` in `wingedTree`. -/
private def edgeCenterTail {α β r : ℕ} (k : Fin α) : (wingedTree α β r).edgeSet :=
  ⟨s(.tail k, .center), (mem_edgeSet (G := wingedTree α β r)).mpr
    (Or.inl ⟨by simp, rfl⟩)⟩

/-- Edge between `center` and `wing b 0` in `wingedTree` (for `0 < α`). -/
private def edgeCenterWing {α β r : ℕ} (hα : 0 < α) (b : Fin β) : (wingedTree α β r).edgeSet :=
  ⟨s(.wing b ⟨0, hα⟩, .center), (mem_edgeSet (G := wingedTree α β r)).mpr
    (Or.inl ⟨by simp, by simp [wingedParent]⟩)⟩

/-- Edge between `wing b j` and `wing b (j + 1)` in `wingedTree`. -/
private def edgeWingStep {α β r : ℕ} (b : Fin β) (j : ℕ) (hj : j + 1 < α) :
    (wingedTree α β r).edgeSet :=
  ⟨s(.wing b ⟨j + 1, hj⟩, .wing b ⟨j, by omega⟩), (mem_edgeSet (G := wingedTree α β r)).mpr
    (Or.inl ⟨by simp, by simp [wingedParent]⟩)⟩

/-- Bubble-down swap list along wing `b` from `center` to depth `k`:
`[(center, wing b 0), (wing b 0, wing b 1), ..., (wing b (k - 1), wing b k)]` (`k + 1` swaps). -/
private def bubbleSwaps {α β r : ℕ} (b : Fin β) : (k : ℕ) → k < α → List (wingedTree α β r).edgeSet
  | 0, hk => [edgeCenterWing (by omega) b]
  | k + 1, hk => bubbleSwaps b k (by omega) ++ [edgeWingStep b k hk]

private theorem length_bubbleSwaps {α β r : ℕ} (b : Fin β) (k : ℕ) (hk : k < α) :
    (bubbleSwaps (r := r) b k hk).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bubbleSwaps, ih (by omega)]

/-- Exact token-position effect of `bubbleSwaps b k`:
the token originally at `center` lands at `wing b k`; for `j < k`, the token originally at
`wing b (j + 1)` shifts to `wing b j`; the token originally at `wing b 0` pops into `center`;
and all other vertices are unchanged. -/
private theorem applySwapList_bubbleSwaps_symm {α β r : ℕ} {L : Type*}
    (b : Fin β) (k : ℕ) (hk : k < α) (M : L ≃ WingedVertex α β r) :
    let M' := applySwapList (bubbleSwaps b k hk) M
    M'.symm .center = M.symm (.wing b ⟨0, by omega⟩) ∧
    M'.symm (.wing b ⟨k, hk⟩) = M.symm .center ∧
    (∀ j : Fin α, (hj : j.val < k) →
      M'.symm (.wing b j) = M.symm (.wing b ⟨j.val + 1, by omega⟩)) ∧
    (∀ u : WingedVertex α β r, u ≠ .center → (∀ j : Fin α, j.val ≤ k → u ≠ .wing b j) →
      M'.symm u = M.symm u) := by
  induction k with
  | zero =>
    dsimp only [bubbleSwaps, applySwapList, edgeCenterWing]
    refine ⟨?_, ?_, fun j hj ↦ by omega, ?_⟩
    · rw [swapLabels_symm_apply, swapSym2_mk, Equiv.swap_apply_right]
    · rw [swapLabels_symm_apply, swapSym2_mk, Equiv.swap_apply_left]
    · intro u hu hnw
      rw [swapLabels_symm_apply]
      have hnot : u ∉ s(WingedVertex.wing (r := r) b ⟨0, hk⟩, WingedVertex.center) := by
        rw [Sym2.mem_iff]; push Not; exact ⟨hnw ⟨0, hk⟩ le_rfl, hu⟩
      rw [swapSym2_apply_of_not_mem hnot]
  | succ k ih =>
    have hk' : k < α := by omega
    obtain ⟨hcent, htop, hshift, hrest⟩ := ih hk'
    let M1 := applySwapList (bubbleSwaps b k hk') M
    have hM' : applySwapList (bubbleSwaps b (k + 1) hk) M =
        swapLabels (edgeWingStep b k hk).1 M1 := by
      simp [bubbleSwaps, applySwapList_append, applySwapList, M1]
    dsimp only
    rw [hM']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [swapLabels_symm_apply]
      have hnot : (WingedVertex.center (α := α) (β := β) (r := r)) ∉ (edgeWingStep b k hk).1 := by
        simp [edgeWingStep]
      rw [swapSym2_apply_of_not_mem hnot]
      exact hcent
    · rw [swapLabels_symm_apply, edgeWingStep, swapSym2_mk, Equiv.swap_apply_left]
      exact htop
    · intro j hj
      by_cases hjk : j.val = k
      · have hj_eq : j = ⟨k, hk'⟩ := Fin.ext hjk
        have heq_idx : (⟨j.val + 1, by omega⟩ : Fin α) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
        rw [heq_idx, hj_eq, swapLabels_symm_apply, edgeWingStep, swapSym2_mk,
          Equiv.swap_apply_right]
        exact hrest (.wing b ⟨k + 1, hk⟩) (by simp) (fun j' hj' heq ↦ by
          have := congrArg Fin.val (by injections : (⟨k + 1, hk⟩ : Fin α) = j')
          dsimp at this; omega)
      · rw [swapLabels_symm_apply]
        have hnot : WingedVertex.wing (r := r) b j ∉ (edgeWingStep b k hk).1 := by
          simp only [edgeWingStep, Sym2.mem_iff]; push Not
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have := congrArg Fin.val (by injections : j = ⟨k + 1, hk⟩); dsimp at this; omega
          · have := congrArg Fin.val (by injections : j = ⟨k, hk'⟩); dsimp at this; omega
        rw [swapSym2_apply_of_not_mem hnot]
        exact hshift j (by omega)
    · intro u hu hnw
      rw [swapLabels_symm_apply]
      have hnot : u ∉ (edgeWingStep b k hk).1 := by
        simp only [edgeWingStep, Sym2.mem_iff]; push Not
        exact ⟨hnw ⟨k + 1, hk⟩ le_rfl, hnw ⟨k, hk'⟩ (by dsimp; omega)⟩
      rw [swapSym2_apply_of_not_mem hnot]
      exact hrest u hu (fun j hj ↦ hnw j (by omega))

/-- Single exchange step at depth `k` using tail index `tIdx`:
`[(center, tail tIdx)] ++ bubbleSwaps b k ++ [(center, tail tIdx)]` (`k + 3` swaps). -/
private def exchangeStepSwaps {α β r : ℕ} (b : Fin β) (k : ℕ) (hk : k < α) (tIdx : Fin α) :
    List (wingedTree α β r).edgeSet :=
  [edgeCenterTail tIdx] ++ bubbleSwaps b k hk ++ [edgeCenterTail tIdx]

private theorem length_exchangeStepSwaps {α β r : ℕ} (b : Fin β) (k : ℕ) (hk : k < α)
    (tIdx : Fin α) :
    (exchangeStepSwaps (r := r) b k hk tIdx).length = k + 3 := by
  simp [exchangeStepSwaps, length_bubbleSwaps]

/-- Exact effect of `exchangeStepSwaps b k hk tIdx`: `center` is preserved, `wing b k` receives
`tail tIdx`, `tail tIdx` receives `wing b 0`, `wing b 0..k-1` shift down from `1..k`, and all
other vertices are unchanged. -/
private theorem applySwapList_exchangeStep_symm {α β r : ℕ} {L : Type*}
    (b : Fin β) (k : ℕ) (hk : k < α) (tIdx : Fin α) (M : L ≃ WingedVertex α β r) :
    let M' := applySwapList (exchangeStepSwaps b k hk tIdx) M
    M'.symm .center = M.symm .center ∧
    M'.symm (.wing b ⟨k, hk⟩) = M.symm (.tail tIdx) ∧
    M'.symm (.tail tIdx) = M.symm (.wing b ⟨0, by omega⟩) ∧
    (∀ j : Fin α, (hj : j.val < k) →
      M'.symm (.wing b j) = M.symm (.wing b ⟨j.val + 1, by omega⟩)) ∧
    (∀ u : WingedVertex α β r, u ≠ .center → u ≠ .tail tIdx →
      (∀ j : Fin α, j.val ≤ k → u ≠ .wing b j) → M'.symm u = M.symm u) := by
  let M1 := swapLabels (edgeCenterTail (r := r) tIdx).1 M
  let M2 := applySwapList (bubbleSwaps b k hk) M1
  have hM' : applySwapList (exchangeStepSwaps b k hk tIdx) M =
      swapLabels (edgeCenterTail tIdx).1 M2 := by
    simp [exchangeStepSwaps, applySwapList_append, applySwapList, M1, M2]
  obtain ⟨hcent2, htop2, hshift2, hrest2⟩ := applySwapList_bubbleSwaps_symm b k hk M1
  have hM1_cent : M1.symm .center = M.symm (.tail tIdx) := by
    rw [swapLabels_symm_apply, edgeCenterTail, swapSym2_mk, Equiv.swap_apply_right]
  have hM1_tail : M1.symm (.tail tIdx) = M.symm .center := by
    rw [swapLabels_symm_apply, edgeCenterTail, swapSym2_mk, Equiv.swap_apply_left]
  have hM1_other :
      ∀ u : WingedVertex α β r, u ≠ .center → u ≠ .tail tIdx → M1.symm u = M.symm u := by
    intro u h1 h2
    rw [swapLabels_symm_apply]
    have hnot : u ∉ (edgeCenterTail (r := r) tIdx).1 := by
      simp only [edgeCenterTail, Sym2.mem_iff]; push Not; exact ⟨h2, h1⟩
    rw [swapSym2_apply_of_not_mem hnot]
  dsimp only
  rw [hM']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [swapLabels_symm_apply, edgeCenterTail, swapSym2_mk, Equiv.swap_apply_right,
      hrest2 (.tail tIdx) (by simp) (fun _ _ h ↦ by simp at h), hM1_tail]
  · rw [swapLabels_symm_apply]
    have hnot : WingedVertex.wing (r := r) b ⟨k, hk⟩ ∉ (edgeCenterTail tIdx).1 := by
      simp [edgeCenterTail]
    rw [swapSym2_apply_of_not_mem hnot, htop2, hM1_cent]
  · rw [swapLabels_symm_apply, edgeCenterTail, swapSym2_mk, Equiv.swap_apply_left, hcent2,
      hM1_other _ (by simp) (by simp)]
  · intro j hj
    rw [swapLabels_symm_apply]
    have hnot : WingedVertex.wing (r := r) b j ∉ (edgeCenterTail tIdx).1 := by
      simp [edgeCenterTail]
    rw [swapSym2_apply_of_not_mem hnot, hshift2 j hj, hM1_other _ (by simp) (by simp)]
  · intro u h1 h2 hnw
    rw [swapLabels_symm_apply]
    have hnot : u ∉ (edgeCenterTail (r := r) tIdx).1 := by
      simp only [edgeCenterTail, Sym2.mem_iff]; push Not; exact ⟨h2, h1⟩
    rw [swapSym2_apply_of_not_mem hnot, hrest2 u h1 hnw, hM1_other u h1 h2]

/-- Wing-buffer exchange helper running `k = m - 1, m - 2, ..., 0` on wing `b`, pairing step `k`
with tail `tailFn k`. -/
private def exchangeWingAux {α β r : ℕ} (b : Fin β) (tailFn : Fin α → Fin α) :
    (m : ℕ) → m ≤ α → List (wingedTree α β r).edgeSet
  | 0, _ => []
  | m + 1, hm =>
      exchangeStepSwaps b m (by omega) (tailFn ⟨m, by omega⟩) ++
        exchangeWingAux b tailFn m (by omega)

private theorem length_exchangeWingAux {α β r : ℕ} (b : Fin β) (tailFn : Fin α → Fin α)
    (m : ℕ) (hm : m ≤ α) :
    (exchangeWingAux (r := r) b tailFn m hm).length = m * (m + 1) / 2 + 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [exchangeWingAux, List.length_append, length_exchangeStepSwaps, ih (by omega)]
    have heven : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have heven2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

/-- Exact effect of `exchangeWingAux b tailFn m`: when `tailFn` is injective, after running
`k = m - 1, ..., 0`:
- `wing b j` (for `j < m`) holds `M.symm (tail (tailFn j))`,
- `tail (tailFn j)` (for `j < m`) holds `M.symm (wing b (m - 1 - j))`,
- all other vertices (including `center`, other wings, `extra`, `wing b j` for `j ≥ m`, and
  `tail t` outside `tailFn '' {0..m-1}`) are unchanged! -/
private theorem applySwapList_exchangeWingAux_symm {α β r : ℕ} {L : Type*}
    (b : Fin β) (tailFn : Fin α → Fin α) (hinj : Function.Injective tailFn)
    (m : ℕ) (hm : m ≤ α) (M : L ≃ WingedVertex α β r) :
    let M' := applySwapList (exchangeWingAux b tailFn m hm) M
    M'.symm .center = M.symm .center ∧
    (∀ j : Fin α, j.val < m → M'.symm (.wing b j) = M.symm (.tail (tailFn j))) ∧
    (∀ j : Fin α, j.val < m →
      M'.symm (.tail (tailFn j)) = M.symm (.wing b ⟨m - 1 - j.val, by omega⟩)) ∧
    (∀ u : WingedVertex α β r,
      (∀ j : Fin α, j.val < m → u ≠ .wing b j) →
      (∀ j : Fin α, j.val < m → u ≠ .tail (tailFn j)) →
      M'.symm u = M.symm u) := by
  induction m generalizing M with
  | zero =>
    refine ⟨rfl, fun j hj ↦ by omega, fun j hj ↦ by omega, fun _ _ _ ↦ rfl⟩
  | succ m ih =>
    let M1 := applySwapList (exchangeStepSwaps b m (by omega) (tailFn ⟨m, by omega⟩)) M
    have hM' : applySwapList (exchangeWingAux b tailFn (m + 1) hm) M =
        applySwapList (exchangeWingAux b tailFn m (by omega)) M1 := by
      simp [exchangeWingAux, applySwapList_append, M1]
    obtain ⟨h1c, h1top, h1tail, h1shift, h1rest⟩ :=
      applySwapList_exchangeStep_symm b m (by omega) (tailFn ⟨m, by omega⟩) M
    obtain ⟨h2c, h2w, h2t, h2rest⟩ := ih (by omega) M1
    dsimp only
    rw [hM']
    refine ⟨h2c.trans h1c, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j.val = m
      · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm
        rw [hj_eq, h2rest _ (fun j' hj' heq ↦ by
            have := congrArg Fin.val (by injections : (⟨m, by omega⟩ : Fin α) = j')
            dsimp at this; omega)
          (fun _ _ h ↦ by simp at h), h1top]
      · rw [h2w j (by omega)]
        have hne : tailFn j ≠ tailFn ⟨m, by omega⟩ := fun h ↦ hjm (congrArg Fin.val (hinj h))
        exact h1rest _ (by simp) (by intro h; injections; exact hne ‹_›) (fun _ _ h ↦ by simp at h)
    · intro j hj
      by_cases hjm : j.val = m
      · have hm_lt : m < α := by omega
        have h0_lt : 0 < α := by omega
        have hj_eq : j = ⟨m, hm_lt⟩ := Fin.ext hjm
        have hzero : (⟨m + 1 - 1 - j.val, by omega⟩ : Fin α) = ⟨0, h0_lt⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hzero, hj_eq, h2rest _ (fun _ _ h ↦ by simp at h)
          (fun j' hj' heq ↦ by
            have h1 : tailFn ⟨m, hm_lt⟩ = tailFn j' := by injections
            have h2 := congrArg Fin.val (hinj h1); dsimp at h2; omega), h1tail]
      · rw [h2t j (by omega)]
        have hlt : m - 1 - j.val < m := by omega
        have hidx : (⟨m + 1 - 1 - j.val, by omega⟩ : Fin α) =
            ⟨(⟨m - 1 - j.val, by omega⟩ : Fin α).val + 1, by dsimp; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact h1shift ⟨m - 1 - j.val, by omega⟩ hlt
    · intro u hnw hnt
      rw [h2rest u (fun j hj ↦ hnw j (by omega)) (fun j hj ↦ hnt j (by omega))]
      by_cases huc : u = .center
      · subst huc; exact h1c
      · exact h1rest u huc (hnt ⟨m, by omega⟩ (by dsimp; omega)) (fun j hj ↦ hnw j (by omega))

/-- Full wing-tail exchange phase on wing `b`:
- `revTail = false` (`tailFn = id`): `wing b ← tail`, `tail ← rev (wing b)`.
- `revTail = true` (`tailFn = rev`): `wing b ← rev tail`, `tail ← wing b`. -/
private def exchangeWing {α β r : ℕ} (b : Fin β) (revTail : Bool) :
    List (wingedTree α β r).edgeSet :=
  exchangeWingAux b (fun i ↦ if revTail then ⟨α - 1 - i.val, by omega⟩ else i) α le_rfl

private theorem length_exchangeWing {α β r : ℕ} (b : Fin β) (revTail : Bool) :
    (exchangeWing (α := α) (r := r) b revTail).length = α * (α + 1) / 2 + 2 * α :=
  length_exchangeWingAux b _ α le_rfl

private theorem applySwapList_exchangeWing_false {α β r : ℕ} {L : Type*}
    (b : Fin β) (M : L ≃ WingedVertex α β r) :
    let M' := applySwapList (exchangeWing b false) M
    (∀ j : Fin α, M'.symm (.wing b j) = M.symm (.tail j)) ∧
    (∀ j : Fin α, M'.symm (.tail j) = M.symm (.wing b ⟨α - 1 - j.val, by omega⟩)) ∧
    (∀ u : WingedVertex α β r,
      (∀ j, u ≠ .wing b j) → (∀ j, u ≠ .tail j) → M'.symm u = M.symm u) := by
  obtain ⟨_, hw, ht, hr⟩ := applySwapList_exchangeWingAux_symm b id Function.injective_id α le_rfl M
  exact ⟨fun j ↦ hw j j.isLt, fun j ↦ ht j j.isLt,
    fun u h1 h2 ↦ hr u (fun j _ ↦ h1 j) (fun j _ ↦ h2 j)⟩

private theorem applySwapList_exchangeWing_true {α β r : ℕ} {L : Type*}
    (b : Fin β) (M : L ≃ WingedVertex α β r) :
    let M' := applySwapList (exchangeWing b true) M
    (∀ j : Fin α, M'.symm (.wing b j) = M.symm (.tail ⟨α - 1 - j.val, by omega⟩)) ∧
    (∀ j : Fin α, M'.symm (.tail j) = M.symm (.wing b j)) ∧
    (∀ u : WingedVertex α β r,
      (∀ j, u ≠ .wing b j) → (∀ j, u ≠ .tail j) → M'.symm u = M.symm u) := by
  let rev : Fin α → Fin α := fun i ↦ ⟨α - 1 - i.val, by omega⟩
  have hrev_inj : Function.Injective rev := fun i j h ↦ by
    have hv := congrArg Fin.val h; dsimp [rev] at hv; apply Fin.ext; omega
  have hrev_inv (j : Fin α) : rev (rev j) = j := by
    apply Fin.ext; dsimp [rev]; omega
  obtain ⟨_, hw, ht, hr⟩ := applySwapList_exchangeWingAux_symm b rev hrev_inj α le_rfl M
  refine ⟨fun j ↦ hw j j.isLt, ?_, ?_⟩
  · intro j
    have h := ht (rev j) (rev j).isLt
    rw [hrev_inv j] at h
    have hidx : (⟨α - 1 - (rev j).val, by omega⟩ : Fin α) = j := hrev_inv j
    rwa [hidx] at h
  · intro u h1 h2
    exact hr u (fun j _ ↦ h1 j) (fun j _ ↦ h2 (rev j))

/-- Prefix of the alternating cyclic-shift swap schedule through wings `0, 1, ..., m - 1`. -/
private def cyclicShiftPrefix (α β r : ℕ) (hβ : 0 < β) :
    (m : ℕ) → m ≤ β → List (wingedTree α β r).edgeSet
  | 0, _ => []
  | m + 1, hm =>
      cyclicShiftPrefix α β r hβ m (by omega) ++
        exchangeWing ⟨m, by omega⟩ (decide (m % 2 = 0))

private theorem length_cyclicShiftPrefix (α β r : ℕ) (hβ : 0 < β) (m : ℕ) (hm : m ≤ β) :
    (cyclicShiftPrefix α β r hβ m hm).length = m * (α * (α + 1) / 2 + 2 * α) := by
  induction m with
  | zero => simp [cyclicShiftPrefix]
  | succ m ih =>
    simp only [cyclicShiftPrefix, List.length_append, ih (by omega), length_exchangeWing,
      Nat.succ_mul]

/-- Complete explicit adjacent-swap sequence transforming `T₀ = Equiv.refl _` into
`T₁ = wingedTarget α β r` for odd `β ≥ 3`, with exact Biniaz et al. length
`(β + 1) * (α * (α + 1) / 2 + 2 * α)`. -/
def cyclicShiftSwaps (α β r : ℕ) (hβ : 0 < β) : List (wingedTree α β r).edgeSet :=
  cyclicShiftPrefix α β r hβ β le_rfl ++ exchangeWing ⟨0, hβ⟩ false

/-- Exact length of `cyclicShiftSwaps`: `opt(α, β) = (β + 1) * (α * (α + 1) / 2 + 2 * α)`. -/
theorem length_cyclicShiftSwaps (α β r : ℕ) (hβ : 0 < β) :
    (cyclicShiftSwaps α β r hβ).length = (β + 1) * (α * (α + 1) / 2 + 2 * α) := by
  simp only [cyclicShiftSwaps, List.length_append, length_cyclicShiftPrefix, length_exchangeWing]
  ring

/-- For odd `β ≥ 3`, `cyclicShiftSwaps α β r` transforms `Equiv.refl _` (`T₀`) into
`wingedTarget α β r` (`T₁`) exactly! -/
theorem applySwapList_cyclicShiftSwaps (α β r : ℕ) (hβ : 3 ≤ β) (hodd : β % 2 = 1) :
    applySwapList (cyclicShiftSwaps α β r (by omega)) (Equiv.refl (WingedVertex α β r)) =
      wingedTarget α β r (by omega) := by
  have hβ0 : 0 < β := by omega
  -- Track the inverse labeling `M.symm` after `m` phases (`1 ≤ m ≤ β`).
  have hpref : ∀ m (hm1 : 1 ≤ m) (hmβ : m ≤ β),
      let M := applySwapList (cyclicShiftPrefix α β r hβ0 m hmβ) (Equiv.refl _)
      (∀ j : Fin α, M.symm (.wing ⟨0, hβ0⟩ j) = .tail ⟨α - 1 - j.val, by omega⟩) ∧
      (∀ b : Fin β, 1 ≤ b.val → b.val < m →
        ∀ j : Fin α, M.symm (.wing b j) = .wing ⟨b.val - 1, by omega⟩ j) ∧
      (∀ b : Fin β, m ≤ b.val → ∀ j : Fin α, M.symm (.wing b j) = .wing b j) ∧
      (∀ j : Fin α, M.symm (.tail j) =
        if (m - 1) % 2 = 0 then .wing ⟨m - 1, by omega⟩ j
        else .wing ⟨m - 1, by omega⟩ ⟨α - 1 - j.val, by omega⟩) ∧
      M.symm .center = .center ∧
      (∀ k : Fin r, M.symm (.extra k) = .extra k) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmβ
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have h0 : cyclicShiftPrefix α β r hβ0 1 hmβ = exchangeWing ⟨0, hβ0⟩ true := by
          simp [cyclicShiftPrefix]
        dsimp only
        rw [h0]
        obtain ⟨hw, ht, hr⟩ := applySwapList_exchangeWing_true (α := α) (β := β) (r := r)
          ⟨0, hβ0⟩ (Equiv.refl _)
        refine ⟨hw, fun b h1 h2 ↦ by omega, ?_, ?_, ?_, ?_⟩
        · intro b hb j
          exact hr (.wing b j) (fun j' heq ↦ by
            have := congrArg Fin.val (by injections : b = ⟨0, hβ0⟩); dsimp at this; omega)
            (fun _ h ↦ by simp at h)
        · intro j; simpa using ht j
        · exact hr .center (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
        · intro k; exact hr (.extra k) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
      · obtain ⟨hw0, hwdone, hwrem, htail, hcent, hextra⟩ := ih hmpos (by omega)
        let Mprev := applySwapList (cyclicShiftPrefix α β r hβ0 m (by omega)) (Equiv.refl _)
        have hstep : applySwapList (cyclicShiftPrefix α β r hβ0 (m + 1) hmβ) (Equiv.refl _) =
            applySwapList (exchangeWing ⟨m, by omega⟩ (decide (m % 2 = 0))) Mprev := by
          simp [cyclicShiftPrefix, applySwapList_append, Mprev]
        dsimp only
        rw [hstep]
        by_cases hpar : m % 2 = 0
        · simp only [hpar, decide_true]
          obtain ⟨hw, ht, hr⟩ := applySwapList_exchangeWing_true ⟨m, by omega⟩ Mprev
          have hprev_par : (m - 1) % 2 ≠ 0 := by omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [hr _ (fun _ heq ↦ by
              have hval : (0 : ℕ) = m := by injections
              omega) (fun _ h ↦ by simp at h)]
            exact hw0 j
          · intro b hb1 hbm j
            by_cases hbm' : b.val = m
            · have hb_eq : b = ⟨m, by omega⟩ := Fin.ext hbm'
              rw [hb_eq, hw j, htail ⟨α - 1 - j.val, by omega⟩]
              simp only [hprev_par, ↓reduceIte]
              congr 1; apply Fin.ext; dsimp; omega
            · rw [hr _ (fun _ heq ↦ by
                have := congrArg Fin.val (by injections : b = ⟨m, by omega⟩)
                dsimp at this; omega) (fun _ h ↦ by simp at h)]
              exact hwdone b hb1 (by omega) j
          · intro b hb j
            rw [hr _ (fun _ heq ↦ by
              have := congrArg Fin.val (by injections : b = ⟨m, by omega⟩)
              dsimp at this; omega) (fun _ h ↦ by simp at h)]
            exact hwrem b (by omega) j
          · intro j
            rw [ht j, hwrem ⟨m, by omega⟩ le_rfl j]
            simp [hpar]
          · rw [hr .center (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)]; exact hcent
          · intro k
            rw [hr (.extra k) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)]; exact hextra k
        · simp only [hpar, decide_false]
          obtain ⟨hw, ht, hr⟩ := applySwapList_exchangeWing_false ⟨m, by omega⟩ Mprev
          have hprev_par : (m - 1) % 2 = 0 := by omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [hr _ (fun _ heq ↦ by
              have hval : (0 : ℕ) = m := by injections
              omega) (fun _ h ↦ by simp at h)]
            exact hw0 j
          · intro b hb1 hbm j
            by_cases hbm' : b.val = m
            · have hb_eq : b = ⟨m, by omega⟩ := Fin.ext hbm'
              rw [hb_eq, hw j, htail j]
              simp only [hprev_par, ↓reduceIte]
            · rw [hr _ (fun _ heq ↦ by
                have := congrArg Fin.val (by injections : b = ⟨m, by omega⟩)
                dsimp at this; omega) (fun _ h ↦ by simp at h)]
              exact hwdone b hb1 (by omega) j
          · intro b hb j
            rw [hr _ (fun _ heq ↦ by
              have := congrArg Fin.val (by injections : b = ⟨m, by omega⟩)
              dsimp at this; omega) (fun _ h ↦ by simp at h)]
            exact hwrem b (by omega) j
          · intro j
            rw [ht j, hwrem ⟨m, by omega⟩ le_rfl ⟨α - 1 - j.val, by omega⟩]
            simp [hpar]
          · rw [hr .center (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)]; exact hcent
          · intro k
            rw [hr (.extra k) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)]; exact hextra k
  obtain ⟨hw0, hwdone, _, htail, hcent, hextra⟩ := hpref β (by omega) le_rfl
  let Mmid := applySwapList (cyclicShiftPrefix α β r hβ0 β le_rfl) (Equiv.refl _)
  have hfin : applySwapList (cyclicShiftSwaps α β r hβ0) (Equiv.refl _) =
      applySwapList (exchangeWing ⟨0, hβ0⟩ false) Mmid := by
    simp [cyclicShiftSwaps, applySwapList_append, Mmid]
  obtain ⟨hw, ht, hr⟩ := applySwapList_exchangeWing_false ⟨0, hβ0⟩ Mmid
  have hβ1_even : (β - 1) % 2 = 0 := by omega
  -- Two equivalences are equal iff their inverses agree pointwise!
  apply Equiv.symm_bijective.injective
  ext u
  rw [hfin]
  cases u with
  | center =>
    rw [hr .center (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h), hcent]; rfl
  | extra k =>
    rw [hr (.extra k) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h), hextra k]; rfl
  | tail j =>
    rw [ht j, hw0 ⟨α - 1 - j.val, by omega⟩]
    dsimp [wingedTarget]
    congr 1; apply Fin.ext; dsimp; omega
  | wing b j =>
    by_cases hb0 : b.val = 0
    · have hbeq : b = ⟨0, hβ0⟩ := Fin.ext hb0
      rw [hbeq, hw j, htail j]
      simp only [hβ1_even, ↓reduceIte]
      dsimp [wingedTarget]
      congr 1; apply Fin.ext; dsimp
      rw [show 0 + β - 1 = β - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [hr (.wing b j) (fun _ heq ↦ by
        have := congrArg Fin.val (by injections : b = ⟨0, hβ0⟩); dsimp at this; omega)
        (fun _ h ↦ by simp at h), hwdone b (by omega) b.isLt j]
      dsimp [wingedTarget]
      congr 1; apply Fin.ext; dsimp
      have hb := b.isLt
      rw [show b.val + β - 1 = (b.val - 1) + β by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

end ExplicitSwapSchedule

section SpeedupLowerBoundTheorems

/-- Helper: `runExec` under an oblivious swap sequence whose swaps on `[r₀, r₀ + L.length)` equal
`L` transforms `trueLabeling` by `applySwapList L`! -/
private theorem runExec_ofSeq_applySwapList {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T)
    (sw : ℕ → T.edgeSet) {c : ℝ} (hc : 0 < c) (st₀ : ExecState T A) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₂).trueLabeling =
      applySwapList
        ((List.range (evolverSteps c t₂ - evolverSteps c t₁)).map
          fun i ↦ sw (evolverSteps c t₁ + i))
        (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling := by
  have happly : ∀ (r₀ m : ℕ) (st : ExecState T A),
      (applyEvolverSwaps (AdversarialEvolver.ofSeq sw) r₀ m st).trueLabeling =
        applySwapList ((List.range m).map fun i ↦ sw (r₀ + i)) st.trueLabeling := by
    intro r₀ m
    induction m generalizing r₀ with
    | zero => intro st; simp [applyEvolverSwaps_zero, applySwapList]
    | succ m ih =>
      intro st
      rw [applyEvolverSwaps_succ, ih (r₀ + 1)]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [applySwapList, add_zero, evolverStep_trueLabeling,
        AdversarialEvolver.ofSeq_chooseEdge]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp; congr 1; omega
  induction t₂ with
  | zero =>
    have : t₁ = 0 := Nat.eq_zero_of_le_zero ht
    subst this; simp [applySwapList]
  | succ t₂ ih =>
    by_cases hle : t₁ ≤ t₂
    · have hih := ih hle
      rw [runExec_succ, tickStep_eq, happly, algStep_trueLabeling, hih, ← applySwapList_append]
      have hm1 : evolverSteps c t₁ ≤ evolverSteps c t₂ := evolverSteps_mono hc.le hle
      have hm2 : evolverSteps c t₂ ≤ evolverSteps c (t₂ + 1) :=
        evolverSteps_mono hc.le (Nat.le_succ t₂)
      congr 1
      have hsplit : evolverSteps c (t₂ + 1) - evolverSteps c t₁ =
          (evolverSteps c t₂ - evolverSteps c t₁) +
            (evolverSteps c (t₂ + 1) - evolverSteps c t₂) := by omega
      rw [hsplit, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp; congr 1; omega
    · have : t₁ = t₂ + 1 := by omega
      subst this; simp [applySwapList]

/-- Applying `d` arbitrary adjacent swaps changes `overallDist` by at most `2 * d`. -/
private theorem overallDist_applySwapList_le {V L : Type*} [DecidableEq V] [Fintype L]
    {T : SimpleGraph V} (hconn : T.Connected) (es : List T.edgeSet) (M : L ≃ V) :
    overallDist T (applySwapList es M) M ≤ 2 * es.length := by
  induction es generalizing M with
  | nil => simp [applySwapList]
  | cons e es ih =>
    simp only [applySwapList, List.length_cons]
    have htri := overallDist_triangle hconn (applySwapList es (swapLabels e.1 M))
      (swapLabels e.1 M) M
    have h1 := ih (swapLabels e.1 M)
    have h2 : overallDist T (swapLabels e.1 M) M ≤ 2 := by
      have h := overallDist_swapLabels_le_add_two hconn e.2 M M
      simpa using h.1
    omega

/-- Explicit odd wing count `β(δ) = 2 * ⌈1 / δ⌉ + 3` (`β ≥ 3`, odd, `β > 2 / δ`). -/
private noncomputable def wingCount (δ : ℝ) : ℕ :=
  2 * Nat.ceil (1 / δ) + 3

private theorem wingCount_ge_three (δ : ℝ) : 3 ≤ wingCount δ := by
  unfold wingCount; omega

private theorem wingCount_odd (δ : ℝ) : wingCount δ % 2 = 1 := by
  unfold wingCount; omega

private theorem two_div_lt_wingCount (δ : ℝ) : 2 / δ < (wingCount δ : ℝ) := by
  unfold wingCount
  push_cast
  have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
  have h2 : 2 / δ = 2 * (1 / δ) := by ring
  linarith

/-- Core algebraic gap from `main.tex:430-435`:
for `c = 2 - δ` (`0 < δ < 2`) and `β = wingCount δ`,
`β * α * (α + 1) - (2 - δ) * (β + 1) * (α * (α + 1) / 2 + 2 * α) ≥
  (δ / 2) * α^2 - 4 * (β + 1) * α`. -/
private theorem biniaz_gap_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) (α : ℕ) :
    let β := wingCount δ
    (δ / 2) * (α : ℝ) ^ 2 - 4 * ((β : ℝ) + 1) * (α : ℝ) ≤
      ((β * α * (α + 1) : ℕ) : ℝ) -
        (2 - δ) * (((β + 1) * (α * (α + 1) / 2 + 2 * α) : ℕ) : ℝ) := by
  intro β
  have hβ_gt : 2 / δ < (β : ℝ) := two_div_lt_wingCount δ
  have hδβ : 2 < δ * (β : ℝ) := ((div_lt_iff₀ hδ0).mp hβ_gt).trans_eq (mul_comm _ _)
  have hdiv : ((α * (α + 1) / 2 : ℕ) : ℝ) = (α : ℝ) * ((α : ℝ) + 1) / 2 := by
    have heven : 2 ∣ α * (α + 1) := (Nat.even_mul_succ_self α).two_dvd
    have hmul : 2 * (α * (α + 1) / 2) = α * (α + 1) := Nat.mul_div_cancel' heven
    have hmulR : 2 * ((α * (α + 1) / 2 : ℕ) : ℝ) = (α : ℝ) * ((α : ℝ) + 1) := by exact_mod_cast hmul
    linarith
  push_cast
  rw [hdiv]
  have hc_pos : 0 < 2 - δ := by linarith
  have hcoeff : δ / 2 ≤ (β : ℝ) - (2 - δ) * ((β : ℝ) + 1) / 2 := by linarith
  have hα_nn : 0 ≤ (α : ℝ) := Nat.cast_nonneg α
  have hmain :
      (δ / 2) * ((α : ℝ) * ((α : ℝ) + 1)) ≤
        ((β : ℝ) - (2 - δ) * ((β : ℝ) + 1) / 2) * ((α : ℝ) * ((α : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hlin : (2 - δ) * ((β : ℝ) + 1) * (2 * (α : ℝ)) ≤ 4 * ((β : ℝ) + 1) * (α : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ ((β : ℝ) + 1) * (α : ℝ) by positivity]
  nlinarith [show (α : ℝ) ^ 2 ≤ (α : ℝ) * ((α : ℝ) + 1) by nlinarith]

/-- Left-equivariance of `applySwapList`: applying a list of edge swaps to `M.trans N` commutes
with precomposition by `M : L ≃ V`. -/
private theorem applySwapList_trans {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    (es : List T.edgeSet) (M : L ≃ V) (N : V ≃ V) :
    applySwapList es (M.trans N) = M.trans (applySwapList es N) := by
  induction es generalizing N with
  | nil => rfl
  | cons e es ih =>
    have hsw : swapLabels e.1 (M.trans N) = M.trans (swapLabels e.1 N) := by
      ext l; simp [swapLabels_apply]
    simp only [applySwapList, hsw, ih]

private theorem applySwapList_eq_trans {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    (es : List T.edgeSet) (M : L ≃ V) :
    applySwapList es M = M.trans (applySwapList es (Equiv.refl V)) := by
  simpa using applySwapList_trans es M (Equiv.refl V)

/-- `overallDist` is invariant under precomposition by any label bijection `M₀ : L ≃ V`. -/
private theorem overallDist_comp_equiv {V L : Type*} [Fintype V] [Fintype L]
    (T : SimpleGraph V) (M₀ : L ≃ V) (f g : V → V) :
    overallDist T (fun l ↦ f (M₀ l)) (fun l ↦ g (M₀ l)) = overallDist T f g := by
  rw [overallDist_eq_sum, overallDist_eq_sum]
  exact Fintype.sum_equiv M₀ _ _ fun _ ↦ rfl

/-- Core Biniaz et al. construction: for any `δ ∈ (0, 2)`, there exist `C > 0` and `N₀` such that
for any `t₀` and `n ≥ N₀`, there exist an `n`-vertex tree `T`, an oblivious schedule `sw`, and
`t₁ > t₀` such that for any finite label type `L`, any class-`C` algorithm `A`, and any initial
state `st₀`, `C * n ^ 2 + (t₁ - t₀) ≤ overallDist T (M_T(t₁)) (M_T(t₀))`. -/
private theorem speedup_lower_bound_core {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (t₀ n : ℕ), N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V) (hT : T.IsTree)
          (_ : Fintype.card V = n) (sw : ℕ → T.edgeSet) (t₁ : ℕ),
          t₀ < t₁ ∧
          ∀ {L : Type} [Fintype L] [DecidableEq L] (A : ClassCAlgorithm (L := L) T)
            (st₀ : ExecState T A),
            C * (n : ℝ) ^ 2 + ((t₁ - t₀ : ℕ) : ℝ) ≤
              (overallDist T
                (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).trueLabeling
                (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₀).trueLabeling : ℝ) := by
  let β : ℕ := wingCount δ
  have hβ3 : 3 ≤ β := wingCount_ge_three δ
  have hβ_odd : β % 2 = 1 := wingCount_odd δ
  let c : ℝ := 2 - δ
  have hc0 : 0 < c := by dsimp [c]; linarith
  let C : ℝ := δ / (16 * ((β : ℝ) + 1) ^ 2)
  have hC0 : 0 < C := by dsimp [C]; positivity
  -- Threshold `α₀` so `(δ / 4) * α ^ 2 ≥ 4 * (β + 1) * α + 3 + c + 2 / c`.
  let α₀ : ℕ := max 2 (Nat.ceil ((16 * ((β : ℝ) + 1) + 12 + 4 * c + 8 / c) / δ) + 1)
  let N₀ : ℕ := 2 * (β + 1) * α₀ + 1
  refine ⟨C, N₀, hC0, fun t₀ n hn ↦ ?_⟩
  let α : ℕ := (n - 1) / (β + 1)
  let r : ℕ := (n - 1) % (β + 1)
  have hα_ge : α₀ ≤ α := by
    have h1 : (β + 1) * α₀ ≤ n - 1 := by
      have h2 : (β + 1) * α₀ ≤ 2 * (β + 1) * α₀ := by nlinarith
      dsimp only [N₀] at hn
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < β + 1)).mpr (by linarith)
  have hα_pos : 2 ≤ α := le_trans (le_max_left _ _) hα_ge
  have hcard : Fintype.card (WingedVertex α β r) = n := by
    rw [card_wingedVertex]
    have hdiv : (β + 1) * α + r = n - 1 := Nat.div_add_mod (n - 1) (β + 1)
    have hmul : (β + 1) * α = β * α + α := by ring
    have hn1 : 1 ≤ n := by dsimp only [N₀] at hn; omega
    omega
  let T := wingedTree α β r
  have hT : T.IsTree := isTree_wingedTree α β r
  let Lsw : List T.edgeSet := cyclicShiftSwaps α β r (by omega)
  have hLlen : Lsw.length = (β + 1) * (α * (α + 1) / 2 + 2 * α) :=
    length_cyclicShiftSwaps α β r (by omega)
  have hLpos : 0 < Lsw.length := by
    rw [hLlen]
    have : 0 < α * (α + 1) / 2 + 2 * α := by omega
    exact Nat.mul_pos (by omega) this
  let e₀ : T.edgeSet := edgeCenterTail ⟨0, by omega⟩
  let r₀ : ℕ := evolverSteps c t₀
  let sw : ℕ → T.edgeSet := fun idx ↦
    if h : r₀ ≤ idx ∧ idx - r₀ < Lsw.length then Lsw.get ⟨idx - r₀, h.2⟩ else e₀
  let t₁ : ℕ := Nat.ceil (c * ((r₀ + Lsw.length : ℕ) : ℝ))
  have ht₁_ge_real : c * ((r₀ + Lsw.length : ℕ) : ℝ) ≤ (t₁ : ℝ) := Nat.le_ceil _
  have ht₁_lt_real : (t₁ : ℝ) < c * ((r₀ + Lsw.length : ℕ) : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ht₀_lt : t₀ < t₁ := by
    have ht₀_lt_r : (t₀ : ℝ) < c * ((r₀ : ℝ) + 1) := by
      have hfl : (t₀ : ℝ) / c < (r₀ : ℝ) + 1 := by
        have := div_sub_one_lt_evolverSteps_sub hc0 (Nat.zero_le t₀)
        simp only [evolverSteps_zero, Nat.sub_zero] at this
        dsimp only [r₀]
        linarith
      exact (div_lt_iff₀ hc0).mp hfl |>.trans_eq (mul_comm _ _)
    have hL1 : (1 : ℝ) ≤ (Lsw.length : ℝ) := by exact_mod_cast hLpos
    have : (t₀ : ℝ) < (t₁ : ℝ) := by
      push_cast at ht₁_ge_real
      nlinarith
    exact_mod_cast this
  refine ⟨WingedVertex α β r, inferInstance, inferInstance, T, hT, hcard, sw, t₁, ht₀_lt, ?_⟩
  intro L _ _ A st₀
  let M₀ : L ≃ WingedVertex α β r :=
    (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₀).trueLabeling
  let M₁_target : L ≃ WingedVertex α β r := M₀.trans (wingedTarget α β r (by omega))
  have hr₁_ge : r₀ + Lsw.length ≤ evolverSteps c t₁ := by
    have h1 := div_sub_one_lt_evolverSteps_sub hc0 (Nat.zero_le t₁)
    simp only [evolverSteps_zero, Nat.sub_zero] at h1
    have h2 : ((r₀ + Lsw.length : ℕ) : ℝ) ≤ (t₁ : ℝ) / c :=
      (le_div_iff₀ hc0).mpr (by linarith)
    have hltN : r₀ + Lsw.length < evolverSteps c t₁ + 1 := by
      have : ((r₀ + Lsw.length : ℕ) : ℝ) < ((evolverSteps c t₁ + 1 : ℕ) : ℝ) := by
        push_cast at h2 ⊢; linarith
      exact_mod_cast this
    omega
  let extra : ℕ := evolverSteps c t₁ - (r₀ + Lsw.length)
  have hextra_le : (extra : ℝ) ≤ 1 / c + 1 := by
    have h1 := evolverSteps_sub_lt_div_add_one hc0 (Nat.zero_le t₁)
    simp only [evolverSteps_zero, Nat.sub_zero] at h1
    have h2 : (t₁ : ℝ) / c < ((r₀ + Lsw.length : ℕ) : ℝ) + 1 / c := by
      rw [div_lt_iff₀ hc0]
      have : (((r₀ + Lsw.length : ℕ) : ℝ) + 1 / c) * c =
          c * ((r₀ + Lsw.length : ℕ) : ℝ) + 1 := by field_simp [hc0.ne']
      linarith
    have hsub : (extra : ℝ) = (evolverSteps c t₁ : ℝ) - ((r₀ + Lsw.length : ℕ) : ℝ) :=
      Nat.cast_sub hr₁_ge
    linarith
  have htrue1 :
      overallDist T
        (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
        M₁_target ≤ 2 * extra := by
    have hrun := runExec_ofSeq_applySwapList hT A sw hc0 st₀ ht₀_lt.le
    have hsplit : evolverSteps c t₁ - r₀ = Lsw.length + extra := by dsimp [extra]; omega
    have hmap :
        ((List.range (evolverSteps c t₁ - r₀)).map fun i ↦ sw (r₀ + i)) =
          Lsw ++ ((List.range extra).map fun i ↦ sw (r₀ + Lsw.length + i)) := by
      rw [hsplit, List.range_add, List.map_append]
      congr 1
      · apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        dsimp only [sw]
        have hcond : r₀ ≤ r₀ + i ∧ r₀ + i - r₀ < Lsw.length := ⟨by omega, by omega⟩
        simp only [hcond]
        have hidx : r₀ + i - r₀ = i := by omega
        simp [hidx]
      · rw [List.map_map]
        refine List.map_congr_left fun i _ ↦ ?_
        dsimp; congr 1; omega
    change (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling =
      applySwapList ((List.range (evolverSteps c t₁ - r₀)).map fun i ↦ sw (r₀ + i))
        M₀ at hrun
    have hLsw_M0 : applySwapList Lsw M₀ = M₁_target := by
      rw [applySwapList_eq_trans, applySwapList_cyclicShiftSwaps α β r hβ3 hβ_odd]
    rw [hrun, hmap, applySwapList_append, hLsw_M0]
    have hlen_extra : ((List.range extra).map fun i ↦ sw (r₀ + Lsw.length + i)).length = extra := by
      simp
    simpa [hlen_extra] using overallDist_applySwapList_le hT.connected
      ((List.range extra).map fun i ↦ sw (r₀ + Lsw.length + i))
      M₁_target
  have hdt_le : ((t₁ - t₀ : ℕ) : ℝ) ≤ c * (Lsw.length : ℝ) + 1 + c := by
    have ht₀_ge : c * (r₀ : ℝ) - c ≤ (t₀ : ℝ) := by
      have h := evolverSteps_sub_lt_div_add_one hc0 (Nat.zero_le t₀)
      simp only [evolverSteps_zero, Nat.sub_zero] at h
      have hmul : ((r₀ : ℝ) - 1) * c ≤ (t₀ : ℝ) := by
        have h1 : (r₀ : ℝ) - 1 < (t₀ : ℝ) / c := by dsimp [r₀]; linarith
        exact ((lt_div_iff₀ hc0).mp h1).le
      linarith
    rw [Nat.cast_sub ht₀_lt.le]
    push_cast at ht₁_lt_real
    linarith
  have htri_all :
      overallDist T M₁_target M₀ ≤
        overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
          M₁_target +
        overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
          M₀ := by
    have h1 := overallDist_triangle hT.connected M₁_target
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling M₀
    rw [overallDist_comm T M₁_target
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling] at h1
    exact h1
  have hdist_target : overallDist T M₁_target M₀ = β * α * (α + 1) := by
    have h1 : overallDist T M₁_target M₀ =
        overallDist T (wingedTarget α β r (by omega)) (Equiv.refl _) :=
      overallDist_comp_equiv T M₀ (wingedTarget α β r (by omega)) (Equiv.refl _)
    rw [h1, overallDist_wingedTarget_refl α β r (by omega)]
  rw [hdist_target] at htri_all
  have hgap := biniaz_gap_ge hδ0 hδ2 α
  dsimp only [β] at hgap
  have hD_ge_R :
      (δ / 2) * (α : ℝ) ^ 2 - 4 * ((β : ℝ) + 1) * (α : ℝ) - 1 - c - 2 * (extra : ℝ) ≤
        (overallDist T
          (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
          M₀ : ℝ) - ((t₁ - t₀ : ℕ) : ℝ) := by
    have htriR :
        ((β * α * (α + 1) : ℕ) : ℝ) ≤
          (2 * extra : ℝ) +
          (overallDist T
            (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
            M₀ : ℝ) := by
      have : β * α * (α + 1) ≤ 2 * extra +
          overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
            M₀ := by omega
      exact_mod_cast this
    rw [hLlen] at hdt_le
    linarith
  have hα_big : (16 * ((β : ℝ) + 1) + 12 + 4 * c + 8 / c) / δ ≤ (α : ℝ) := by
    have h1 : Nat.ceil ((16 * ((β : ℝ) + 1) + 12 + 4 * c + 8 / c) / δ) ≤ α :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hα_ge)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hα1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  have hquad_ge : (δ / 4) * (α : ℝ) ^ 2 ≤
      (δ / 2) * (α : ℝ) ^ 2 - 4 * ((β : ℝ) + 1) * (α : ℝ) - 1 - c - 2 * (extra : ℝ) := by
    have hmul : 16 * ((β : ℝ) + 1) + 12 + 4 * c + 8 / c ≤ δ * (α : ℝ) :=
      (div_le_iff₀ hδ0).mp hα_big |>.trans_eq (mul_comm _ _)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (α : ℝ))
    rw [mul_assoc, ← sq] at hmul2
    have h12 : (12 + 4 * c + 8 / c) * 1 ≤ (12 + 4 * c + 8 / c) * (α : ℝ) :=
      mul_le_mul_of_nonneg_left hα1 (by positivity)
    have h8 : 8 / c = 8 * (1 / c) := by ring
    linarith [hextra_le, h12, hmul2, h8]
  have hn_le_α : (n : ℝ) ≤ 2 * ((β : ℝ) + 1) * (α : ℝ) := by
    have h1 : n - 1 < (β + 1) * (α + 1) := by
      have := Nat.lt_div_mul_add (a := n - 1) (b := β + 1) (by omega)
      dsimp only [α]
      linarith
    have h2 : n ≤ 2 * (β + 1) * α := by
      have : α + 1 ≤ 2 * α := by omega
      have h3 : (β + 1) * (α + 1) ≤ (β + 1) * (2 * α) := Nat.mul_le_mul_left _ this
      have h4 : (β + 1) * (2 * α) = 2 * (β + 1) * α := by ring
      omega
    exact_mod_cast h2
  have hC_le : C * (n : ℝ) ^ 2 ≤ (δ / 4) * (α : ℝ) ^ 2 := by
    have hsq : (n : ℝ) ^ 2 ≤ (2 * ((β : ℝ) + 1) * (α : ℝ)) ^ 2 := by
      nlinarith [hn_le_α, (Nat.cast_nonneg (α := ℝ) n)]
    calc
      C * (n : ℝ) ^ 2 ≤ C * (2 * ((β : ℝ) + 1) * (α : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hC0.le
      _ = (δ / 4) * (α : ℝ) ^ 2 := by
        dsimp only [C]
        field_simp [(show ((β : ℝ) + 1) ≠ 0 by positivity)]
        ring
  linarith

/-- **Theorem `thm:twominus` (`main.tex:409-437`, exact at `t₀`)**:
For any `δ ∈ (0, 2)` (speedup `c = 2 - δ`), there exist `C > 0` and `N₀` such that for any `t₀`
and any tree size `n ≥ N₀`, there exist a finite tree `T` on `n` vertices, an oblivious evolver
schedule `sw`, and a fixed time `t₁ > t₀` such that for ANY label type `L`, ANY class-`C` algorithm
`A`, and ANY initial state `st₀` with `overallDist = 0` at `t₀`, `overallDist` at `t₁` is at least
`C * n ^ 2`. -/
theorem speedup_lower_bound_of_exact_at_t0 {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (t₀ n : ℕ), N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V) (hT : T.IsTree)
          (_ : Fintype.card V = n) (sw : ℕ → T.edgeSet) (t₁ : ℕ),
          t₀ < t₁ ∧
          ∀ {L : Type} [Fintype L] [DecidableEq L] (A : ClassCAlgorithm (L := L) T)
            (st₀ : ExecState T A),
            overallDist T
              (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₀).trueLabeling
              (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₀).hypLabeling = 0 →
            C * (n : ℝ) ^ 2 ≤
              (overallDist T
                (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).trueLabeling
                (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).hypLabeling : ℝ) := by
  obtain ⟨C, N₀, hC0, hcore⟩ := speedup_lower_bound_core hδ0 hδ2
  refine ⟨C, N₀, hC0, fun t₀ n hn ↦ ?_⟩
  obtain ⟨V, hFV, hDV, T, hT, hcard, sw, t₁, ht₁, hmain⟩ := hcore t₀ n hn
  refine ⟨V, hFV, hDV, T, hT, hcard, sw, t₁, ht₁, fun {L} _ _ A st₀ hdist0 ↦ ?_⟩
  let M₀ := (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₀).trueLabeling
  have h1 := hmain A st₀
  have hhyp := overallDist_hyp_runExec_le hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ ht₁.le
  have htri1 := overallDist_triangle hT.connected
    (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).trueLabeling
    (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).hypLabeling
    M₀
  have htri2 := overallDist_triangle hT.connected
    (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).hypLabeling
    (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₀).hypLabeling
    M₀
  rw [overallDist_comm] at hhyp
  have h0 :
      overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₀).hypLabeling
        M₀ = 0 := by
    rw [overallDist_comm]
    exact hdist0
  have hnat :
      overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).trueLabeling
          M₀ ≤
        overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).trueLabeling
          (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).hypLabeling + (t₁ - t₀) := by
    omega
  have hnatR :
      (overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).trueLabeling
          M₀ : ℝ) ≤
        (overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).trueLabeling
          (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t₁).hypLabeling : ℝ) +
          ((t₁ - t₀ : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Theorem `thm:twominus` (`main.tex:409-437`, unconditional for arbitrary initial state)**:
For any `δ ∈ (0, 2)` (speedup `c = 2 - δ`), there exist `C > 0` and `N₀` such that for any time
`t₀` and any tree size `n ≥ N₀`, there exist a finite tree `T` on `n` vertices and an oblivious
evolver schedule `sw` such that for ANY label type `L`, ANY class-`C` algorithm `A`, and ANY
initial state `st₀` (arbitrary initial true and hypothesized labelings), there exists `t > t₀` with
`overallDist` at `t` at least `C * n ^ 2`. -/
theorem speedup_lower_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (t₀ n : ℕ), N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V) (hT : T.IsTree)
          (_ : Fintype.card V = n) (sw : ℕ → T.edgeSet),
          ∀ {L : Type} [Fintype L] [DecidableEq L] (A : ClassCAlgorithm (L := L) T)
            (st₀ : ExecState T A),
            ∃ t, t₀ < t ∧
              C * (n : ℝ) ^ 2 ≤
                (overallDist T
                  (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t).trueLabeling
                  (runExec hT A (AdversarialEvolver.ofSeq sw) (2 - δ) st₀ t).hypLabeling : ℝ) := by
  let c : ℝ := 2 - δ
  have hc0 : 0 < c := by dsimp [c]; linarith
  obtain ⟨C₁, N₁, hC₁, hcore⟩ := speedup_lower_bound_core hδ0 hδ2
  let N₂ : ℕ := max 1 (Nat.ceil ((3 + 2 / c) / (C₁ / 4)))
  refine ⟨C₁ / 4, max N₁ N₂, by positivity, fun t₀ n hn ↦ ?_⟩
  obtain ⟨V, hFV, hDV, T, hT, hcard, sw, t₁, ht₁, hmain⟩ :=
    hcore t₀ n (le_trans (le_max_left _ _) hn)
  refine ⟨V, hFV, hDV, T, hT, hcard, sw, fun {L} _ _ A st₀ ↦ ?_⟩
  let M₀ := (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₀).trueLabeling
  let D₀ : ℕ := overallDist T M₀
    (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₀).hypLabeling
  by_cases hD0 : (C₁ / 2) * (n : ℝ) ^ 2 ≤ (D₀ : ℝ)
  · refine ⟨t₀ + 1, Nat.lt_succ_self t₀, ?_⟩
    have hsub := (overallDist_runExec_sub_le hT A (AdversarialEvolver.ofSeq sw) hc0 st₀
      (Nat.le_succ t₀)).2
    have hsw1 := evolverSteps_sub_lt_div_add_one hc0 (Nat.le_succ t₀)
    have hsubR : (D₀ : ℝ) ≤
        (overallDist T
          (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₀ + 1)).trueLabeling
          (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₀ + 1)).hypLabeling : ℝ) +
        1 + 2 * ((evolverSteps c (t₀ + 1) - evolverSteps c t₀ : ℕ) : ℝ) := by
      have : D₀ ≤ overallDist T
          (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₀ + 1)).trueLabeling
          (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₀ + 1)).hypLabeling +
          1 + 2 * (evolverSteps c (t₀ + 1) - evolverSteps c t₀) := by
        simpa [D₀, M₀] using hsub
      exact_mod_cast this
    have hsw1' : ((evolverSteps c (t₀ + 1) - evolverSteps c t₀ : ℕ) : ℝ) < 1 / c + 1 := by
      simpa using hsw1
    have hN2 : (3 + 2 / c) ≤ (C₁ / 4) * (n : ℝ) ^ 2 := by
      have h1 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) h1)
      have hle : (3 + 2 / c) / (C₁ / 4) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) h1))
      have hsq : (3 + 2 / c) / (C₁ / 4) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < C₁ / 4)).mp hsq |>.trans_eq (mul_comm _ _)
    change C₁ / 4 * (n : ℝ) ^ 2 ≤
      (overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₀ + 1)).trueLabeling
        (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₀ + 1)).hypLabeling : ℝ)
    have h2c : 2 / c = 2 * (1 / c) := by ring
    linarith
  · push Not at hD0
    refine ⟨t₁, ht₁, ?_⟩
    have h1 := hmain A st₀
    have hhyp := overallDist_hyp_runExec_le hT A (AdversarialEvolver.ofSeq sw) c st₀ ht₁.le
    have htri1 := overallDist_triangle hT.connected
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).hypLabeling
      M₀
    have htri2 := overallDist_triangle hT.connected
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).hypLabeling
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₀).hypLabeling
      M₀
    rw [overallDist_comm] at hhyp
    have h0 :
        overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₀).hypLabeling
          M₀ = D₀ := by
      rw [overallDist_comm]
    have hnat :
        overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
            M₀ ≤
          overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
            (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).hypLabeling + (t₁ - t₀) + D₀ := by
      omega
    have hnatR :
        (overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
            M₀ : ℝ) ≤
          (overallDist T (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
            (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).hypLabeling : ℝ) +
            ((t₁ - t₀ : ℕ) : ℝ) + (D₀ : ℝ) := by exact_mod_cast hnat
    dsimp only [c, M₀] at hnatR
    linarith

end SpeedupLowerBoundTheorems

end Papers.arxiv_2203_16264

end
