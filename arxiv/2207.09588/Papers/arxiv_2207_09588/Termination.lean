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
public import Papers.arxiv_2207_09588.Invariants

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Auction Path Construction (APC/AWPC): Termination and Divergence

Finite termination when a directed `s`-to-`t` walk exists, and divergence of node prices on an
upward-closed subset `divergentNodes seq` (`N_∞`) containing `s` and excluding `t` when no
`s`-to-`t` walk exists, for APC, AWPC, and `ε`-CS modified AWPC on finite loopless digraphs
with nonnegative cycle weights.

## Main declarations
- `Papers.arxiv_2207_09588.divergentNodes`
- `Papers.arxiv_2207_09588.awpc_terminates`, `Papers.arxiv_2207_09588.awpc_diverges`,
  `Papers.arxiv_2207_09588.awpc_terminates_iff`
- `Papers.arxiv_2207_09588.apc_terminates`, `Papers.arxiv_2207_09588.apc_diverges`,
  `Papers.arxiv_2207_09588.apc_terminates_iff`
- `Papers.arxiv_2207_09588.modAWPC_terminates`, `Papers.arxiv_2207_09588.modAWPC_diverges`,
  `Papers.arxiv_2207_09588.modAWPC_terminates_iff`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Section 2.2 (L208-223, Proposition 2.1 `\propapc`): termination and `N_∞` divergence for APC.
  - Section 3 (L277-279): termination and `N_∞` divergence for AWPC.
  - Section 3.3 (L455-459, footnote): termination and `N_∞` divergence for modified AWPC.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2207_09588

open TauCeti

section DivergentSet
variable {V : Type*}

/-- The set `N_∞` of vertices whose node prices grow without upper bound along an auction
iterate sequence. -/
def divergentNodes {D : Digraph V} {s : V} (seq : ℕ → AuctionIterate D s) : Set V :=
  {v : V | ∀ B : ℝ, ∃ m, (B : WithTop ℝ) ≤ (seq m).price v}

/-- Definitional equality for `divergentNodes`. -/
lemma divergentNodes_def {D : Digraph V} {s : V} (seq : ℕ → AuctionIterate D s) :
    divergentNodes seq = {v : V | ∀ B : ℝ, ∃ m, (B : WithTop ℝ) ≤ (seq m).price v} := by
  unfold divergentNodes; rfl

/-- Characterization of membership in `divergentNodes`. -/
@[simp, grind =] lemma mem_divergentNodes_iff {D : Digraph V} {s : V}
    (seq : ℕ → AuctionIterate D s) (v : V) :
    v ∈ divergentNodes seq ↔ ∀ B : ℝ, ∃ m, (B : WithTop ℝ) ≤ (seq m).price v :=
  Iff.rfl

end DivergentSet

section Helpers
variable {V : Type*}

private lemma withTop_coe_le_sub_iff {x y : WithTop ℝ} {r : ℝ} :
    (r : WithTop ℝ) + y ≤ x ↔ y ≤ x + ((-r : ℝ) : WithTop ℝ) := by
  cases x <;> cases y <;> first
    | (simp; done)
    | (simp only [← WithTop.coe_add, WithTop.coe_le_coe]
       constructor <;> intro <;> linarith)

private lemma withTop_sub_coe_le_iff {x y : WithTop ℝ} {r : ℝ} :
    x ≤ (r : WithTop ℝ) + y ↔ x + ((-r : ℝ) : WithTop ℝ) ≤ y := by
  cases x <;> cases y <;> first
    | (simp; done)
    | (simp only [← WithTop.coe_add, WithTop.coe_le_coe]
       constructor <;> intro <;> linarith)

private lemma modDownhill_contract_price_add_le {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {p : V → WithTop ℝ} {s u n j : V} {q : ArrowWalk D.AdjHom s u} {e : D.AdjHom u n}
    (hmod : ModDownhillPathProperty a p (q.cons e))
    (hcond : p u ≤ (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j) :
    p n + (ε : WithTop ℝ) ≤ (a n j : WithTop ℝ) + p j + (ε : WithTop ℝ) := by
  rw [modDownhillPathProperty_cons, isLevelOrDownhill_iff] at hmod
  exact add_le_add ((withTop_coe_le_sub_iff.mp hmod.2).trans
    (withTop_sub_coe_le_iff.mp (by simpa [add_assoc] using hcond))) le_rfl

private lemma lt_coe_of_not_mem_divergentNodes {D : Digraph V} {s : V}
    {seq : ℕ → AuctionIterate D s} {v : V} (hv : v ∉ divergentNodes seq) :
    ∃ B : ℝ, ∀ m, (seq m).price v < (B : WithTop ℝ) := by
  rw [mem_divergentNodes_iff] at hv; push Not at hv; exact hv

private lemma mem_divergentNodes_eventually_of_mono {D : Digraph V} {s : V}
    {seq : ℕ → AuctionIterate D s} {v : V}
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → (seq k).price v ≤ (seq m).price v)
    (hv : v ∈ divergentNodes seq) (B : ℝ) :
    ∃ m₀, ∀ m ≥ m₀, (B : WithTop ℝ) ≤ (seq m).price v := by
  obtain ⟨m₀, hm₀⟩ := (mem_divergentNodes_iff seq v).mp hv B
  exact ⟨m₀, fun m hm ↦ hm₀.trans (hmono hm)⟩

private lemma mem_divergentNodes_of_inf_add_le {D : Digraph V} {s : V}
    {seq : ℕ → AuctionIterate D s} {v : V} {ε : ℝ} (r₀ : ℝ) (hε : 0 < ε)
    (hr₀ : (r₀ : WithTop ℝ) ≤ (seq 0).price v)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → (seq k).price v ≤ (seq m).price v)
    (hinf : ∀ M : ℕ, ∃ m ≥ M, (seq m).price v + (ε : WithTop ℝ) ≤ (seq (m + 1)).price v) :
    v ∈ divergentNodes seq := by
  classical
  let idx : ℕ → ℕ := Nat.rec (hinf 0).choose fun _ k ↦ (hinf (k + 1)).choose
  have hstep : ∀ k, (seq (idx k)).price v + (ε : WithTop ℝ) ≤ (seq (idx k + 1)).price v := by
    rintro (_ | k) <;> exact (hinf _).choose_spec.2
  have hbound : ∀ k : ℕ, ((r₀ + k * ε : ℝ) : WithTop ℝ) ≤ (seq (idx k)).price v := fun k ↦ by
    induction k with
    | zero => simpa using hr₀.trans (hmono (Nat.zero_le _))
    | succ k ih =>
      rw [show ((r₀ + (k + 1 : ℕ) * ε : ℝ) : WithTop ℝ) =
          ((r₀ + k * ε : ℝ) : WithTop ℝ) + (ε : WithTop ℝ) by
        rw [← WithTop.coe_add, Nat.cast_succ, add_mul, one_mul, add_assoc]]
      exact (add_le_add ih le_rfl).trans ((hstep k).trans (hmono (hinf (idx k + 1)).choose_spec.1))
  intro B; obtain ⟨k, hk⟩ := exists_nat_gt ((B - r₀) / ε)
  refine ⟨idx k, (WithTop.coe_le_coe.mpr ?_).trans (hbound k)⟩
  have hmul := (div_lt_iff₀ hε).mp hk; linarith

private lemma exists_lt_succ_of_lt {f : ℕ → WithTop ℝ} {M m' : ℕ}
    (hle : M ≤ m') (hlt : f M < f m') : ∃ m, M ≤ m ∧ f m < f (m + 1) := by
  induction m' with
  | zero => obtain rfl := Nat.le_zero.mp hle; exact absurd hlt (lt_irrefl _)
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt_k
    · exact absurd hlt (lt_irrefl _)
    · rcases lt_or_ge (f k) (f (k + 1)) with hstep | hge
      · exact ⟨k, Nat.lt_succ_iff.mp hlt_k, hstep⟩
      · exact ih (Nat.lt_succ_iff.mp hlt_k) (lt_of_lt_of_le hlt hge)

private lemma nat_monotone_bounded_stabilizes {f : ℕ → ℕ} {m₀ N : ℕ}
    (hmono : ∀ m ≥ m₀, f m ≤ f (m + 1)) (hbdd : ∀ m, f m < N) :
    ∃ m₂ ≥ m₀, ∀ m ≥ m₂, f m = f m₂ := by
  classical
  have hle : ∀ {a b : ℕ}, m₀ ≤ a → a ≤ b → f a ≤ f b := fun ha hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step c hc ih => exact ih.trans (hmono c (ha.trans hc))
  let S : Finset ℕ := (Finset.range N).filter fun k ↦ ∃ m ≥ m₀, f m = k
  have hS : S.Nonempty :=
    ⟨f m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd m₀), m₀, le_rfl, rfl⟩⟩
  obtain ⟨m₂, hm₂_ge, hm₂_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  exact ⟨m₂, hm₂_ge, fun m hm ↦ le_antisymm
    (hm₂_eq ▸ Finset.le_max' S _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hbdd m), m, hm₂_ge.trans hm, rfl⟩))
    (hm₂_eq ▸ hle hm₂_ge hm)⟩

private lemma finite_exists_nat_bound [Finite V] (P : V → Prop) (Q : V → ℕ → Prop)
    (h : ∀ v, P v → ∃ M, ∀ m ≥ M, Q v m) : ∃ M₀ : ℕ, ∀ v, P v → ∀ m ≥ M₀, Q v m := by
  classical
  let _ := Fintype.ofFinite V
  let f : V → ℕ := fun v ↦ if hv : P v then (h v hv).choose else 0
  refine ⟨Finset.univ.sup f, fun v hv m hm ↦ (h v hv).choose_spec m ?_⟩
  exact (show (h v hv).choose = f v by simp [f, hv]) ▸ (Finset.le_sup (Finset.mem_univ v)).trans hm

private lemma sigma_cons_eq_sigma_cons {Q : V → V → Type*} {s b₁ b₂ t₁ t₂ : V}
    {p₁ : ArrowWalk Q s b₁} {e₁ : Q b₁ t₁} {p₂ : ArrowWalk Q s b₂} {e₂ : Q b₂ t₂}
    (h : (⟨t₁, p₁.cons e₁⟩ : Σ w, ArrowWalk Q s w) = ⟨t₂, p₂.cons e₂⟩) :
    (⟨b₁, p₁⟩ : Σ w, ArrowWalk Q s w) = ⟨b₂, p₂⟩ := by cases h; rfl

private lemma sigma_eq_cons_right {Q : V → V → Type*} {s v₁ v₂ j : V}
    {p₁ : ArrowWalk Q s v₁} {p₂ : ArrowWalk Q s v₂}
    (h : (⟨v₁, p₁⟩ : Σ w, ArrowWalk Q s w) = ⟨v₂, p₂⟩) (e : Q v₁ j) :
    ∃ e' : Q v₂ j, (⟨j, p₁.cons e⟩ : Σ w, ArrowWalk Q s w) = ⟨j, p₂.cons e'⟩ := by
  cases h; exact ⟨e, rfl⟩

private lemma ne_end_of_isPath_comp {D : Digraph V} {s u n v : V}
    (q : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n) (r : ArrowWalk D.AdjHom n v)
    (hpath : ((q.cons e).comp r).IsPath) : u ≠ v := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  rw [ArrowWalk.isPath_def, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons,
    List.concat_eq_append, List.dropLast_concat] at hpath
  exact (List.nodup_append.mp hpath).2.2 u (Quiver.Path.end_mem_vertices q) v
    (Quiver.Path.end_mem_vertices r)

private def outsidePrefixLen {D : Digraph V} (pS : V → Bool) {s : V} :
    ∀ {v : V}, ArrowWalk D.AdjHom s v → ℕ
  | _, .nil _ => 0
  | v, .cons q _ =>
    if (ArrowWalk.vertices q).all (fun x ↦ !pS x) then
      if pS v then ArrowWalk.length q else ArrowWalk.length q + 1
    else outsidePrefixLen pS q

private lemma outsidePrefixLen_cons {D : Digraph V} (pS : V → Bool) {s mid v : V}
    (q : ArrowWalk D.AdjHom s mid) (e : D.AdjHom mid v) :
    outsidePrefixLen pS (q.cons e) =
      if (ArrowWalk.vertices q).all (fun x ↦ !pS x) then
        if pS v then ArrowWalk.length q else ArrowWalk.length q + 1
      else outsidePrefixLen pS q := rfl

private lemma outsidePrefixLen_le_length {D : Digraph V} (pS : V → Bool) {s v : V}
    (w : ArrowWalk D.AdjHom s v) : outsidePrefixLen pS w ≤ ArrowWalk.length w := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction w with
  | nil => simp [outsidePrefixLen]
  | cons q e ih =>
    rw [outsidePrefixLen_cons]
    have hlen : ArrowWalk.length (q.cons e) = ArrowWalk.length q + 1 := rfl
    rw [hlen]; split_ifs <;> omega

private lemma outsidePrefixLen_eq_length_of_all {D : Digraph V} {pS : V → Bool} {s v : V}
    {w : ArrowWalk D.AdjHom s v} (hall : ∀ x ∈ ArrowWalk.vertices w, pS x = false) :
    outsidePrefixLen pS w = ArrowWalk.length w := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  cases w with
  | nil => rfl
  | cons q e =>
    rw [ArrowWalk.vertices_cons, List.concat_eq_append] at hall
    have hq : (ArrowWalk.vertices q).all (fun y ↦ !pS y) = true := List.all_eq_true.mpr fun y hy ↦
      by simp [hall y (List.mem_append_left _ hy)]
    have hx : pS _ = false := hall _ (List.mem_append_right _ (List.mem_singleton_self _))
    simp [outsidePrefixLen_cons, hq, hx]

private lemma outsidePrefixLen_le_cons {D : Digraph V} (pS : V → Bool) {s v z : V}
    (w : ArrowWalk D.AdjHom s v) (e : D.AdjHom v z) :
    outsidePrefixLen pS w ≤ outsidePrefixLen pS (w.cons e) := by
  rw [outsidePrefixLen_cons]; split_ifs
  · exact outsidePrefixLen_le_length pS w
  · exact (outsidePrefixLen_le_length pS w).trans (Nat.le_succ _)
  · exact le_rfl

private lemma outsidePrefixLen_cons_of_mem {D : Digraph V} {pS : V → Bool} {s mid v : V}
    (hv : pS v = true) (q : ArrowWalk D.AdjHom s mid) (e : D.AdjHom mid v) :
    outsidePrefixLen pS (q.cons e) = outsidePrefixLen pS q := by
  rw [outsidePrefixLen_cons]; split_ifs with hq
  · exact (outsidePrefixLen_eq_length_of_all fun x hx ↦
      by simpa using List.all_eq_true.mp hq x hx).symm
  · rfl

private lemma walk_split_first_mem {D : Digraph V} {pS : V → Bool} {s v : V}
    (hs : pS s = false) (w : ArrowWalk D.AdjHom s v)
    (hne : ¬ ∀ x ∈ ArrowWalk.vertices w, pS x = false) :
    ∃ (u n : V) (p : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n) (r : ArrowWalk D.AdjHom n v),
      w = (p.cons e).comp r ∧ (∀ x ∈ ArrowWalk.vertices p, pS x = false) ∧ pS n = true := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction w with
  | nil =>
    exact absurd (fun x hx ↦ by
      rw [ArrowWalk.vertices_nil, List.mem_singleton] at hx; exact hx ▸ hs) hne
  | @cons mid x q e ih =>
    by_cases hq : ∀ y ∈ ArrowWalk.vertices q, pS y = false
    · have hx : pS x = true := Bool.eq_true_of_not_eq_false fun hpx ↦ hne fun y hy ↦ by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
          at hy
        exact hy.elim (hq y) (fun h ↦ h ▸ hpx)
      exact ⟨mid, x, q, e, .nil x, rfl, hq, hx⟩
    · obtain ⟨u, n, p, e₁, r, hq_eq, hp_out, hn_in⟩ := ih hq
      exact ⟨u, n, p, e₁, r.cons e, by change ArrowWalk.cons q e = _; rw [hq_eq]; rfl,
        hp_out, hn_in⟩

end Helpers

section GenericTermination
variable {V : Type*}

private inductive GenStep (D : Digraph V) (a : V → V → ℝ) (ε : ℝ) (s t : V) :
    AuctionIterate D s → AuctionIterate D s → Prop
  | extendOrigin (p : V → WithTop ℝ) (hst : s ≠ t) {j : V}
      (hj : IsMinSucc D a p s j) (e : D.AdjHom s j) [DecidableEq V] :
      GenStep D a ε s t (AuctionIterate.mkWalk (.nil s) p)
        (AuctionIterate.mkWalk ((ArrowWalk.nil s).cons e)
          (Function.update p s (max (p s) ((a s j : WithTop ℝ) + p j + (ε : WithTop ℝ)))))
  | deadendOrigin (p : V → WithTop ℝ) (hst : s ≠ t) (hsink : D.IsSink s) [DecidableEq V] :
      GenStep D a ε s t (AuctionIterate.mkWalk (.nil s) p)
        (AuctionIterate.mkWalk (.nil s) (Function.update p s ⊤))
  | deadendContract (p : V → WithTop ℝ) {u n : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hsink : D.IsSink n) [DecidableEq V] :
      GenStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk q (Function.update p n ⊤))
  | extend (p : V → WithTop ℝ) {u n j : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hj : IsMinSucc D a p n j) (e' : D.AdjHom n j)
      (hcond : (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j < p u)
      (val : WithTop ℝ) [DecidableEq V] :
      GenStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk ((q.cons e).cons e') (Function.update p n val))
  | contract (p : V → WithTop ℝ) {u n j : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hj : IsMinSucc D a p n j)
      (hcond : p u ≤ (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j) [DecidableEq V] :
      GenStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk q
          (Function.update p n ((a n j : WithTop ℝ) + p j + (ε : WithTop ℝ))))

private lemma AWPCStep.toGenStep {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : AWPCStep D a ε s t it it') :
    GenStep D a ε s t it it' := by
  cases h with
  | extendOrigin p hst hj e => exact .extendOrigin p hst hj e
  | deadendOrigin p hst hsink => exact .deadendOrigin p hst hsink
  | deadendContract p q e hnt hsink => exact .deadendContract p q e hnt hsink
  | extend p q e hnt hj e' hcond => exact .extend p q e hnt hj e' hcond _
  | contract p q e hnt hj hcond => exact .contract p q e hnt hj hcond

private lemma ModAWPCStep.toGenStep {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : ModAWPCStep D a ε s t it it') :
    GenStep D a ε s t it it' := by
  cases h with
  | extendOrigin p hst hj e => exact .extendOrigin p hst hj e
  | deadendOrigin p hst hsink => exact .deadendOrigin p hst hsink
  | deadendContract p q e hnt hsink => exact .deadendContract p q e hnt hsink
  | extend p q e hnt hj e' hcond => exact .extend p q e hnt hj e' hcond _
  | contract p q e hnt hj hcond => exact .contract p q e hnt hj hcond

private lemma GenStep.term_ne_target {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : GenStep D a ε s t it it') : it.term ≠ t := by
  cases h <;> assumption

private lemma GenStep.price_eq_of_ne_term {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : GenStep D a ε s t it it') {v : V} (hv : v ≠ it.term) :
    it'.price v = it.price v := by cases h <;> exact Function.update_of_ne hv _ _

private lemma GenStep.nonext_cases {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : GenStep D a ε s t it it')
    (hmod : ModDownhillPathProperty a it.price it.walk)
    {v : V} (hterm : it.term = v) (hlen : ArrowWalk.length it'.walk ≤ ArrowWalk.length it.walk) :
    (D.IsSink v ∧ it'.price v = ⊤) ∨
      (∃ j, IsMinSucc D a it.price v j ∧
        it'.price v = (a v j : WithTop ℝ) + it.price j + (ε : WithTop ℝ) ∧
        it.price v + (ε : WithTop ℝ) ≤ it'.price v) := by
  cases h with
  | extendOrigin _ _ _ _ | extend _ _ _ _ _ _ _ _ => simp at hlen
  | deadendOrigin p _ hsink => subst hterm; exact Or.inl ⟨hsink, by simp [Function.update_self]⟩
  | @deadendContract p u n q e _ hsink =>
    simp only [AuctionIterate.mkWalk_term] at hterm; subst hterm
    exact Or.inl ⟨hsink, by simp [Function.update_self]⟩
  | @contract p u n j q e _ hj hcond =>
    simp only [AuctionIterate.mkWalk_term, AuctionIterate.mkWalk_walk] at hterm hmod
    subst hterm; refine Or.inr ⟨j, hj, by simp [Function.update_self], ?_⟩
    simpa [Function.update_self] using modDownhill_contract_price_add_le (ε := ε) hmod hcond

private lemma GenStep.origin_inc_cases {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : GenStep D a ε s t it it')
    (hpath : it.walk.IsPath) (hterm : it.term = s) (hinc : it.price s < it'.price s) :
    D.IsSink s ∨ (∃ j, IsMinSucc D a it.price s j ∧
      it'.price s = (a s j : WithTop ℝ) + it.price j + (ε : WithTop ℝ)) := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  cases h with
  | @extendOrigin p _ j hj _ =>
    refine Or.inr ⟨j, hj, ?_⟩; simp only [Function.update_self] at hinc ⊢
    rcases le_total (p s) ((a s j : WithTop ℝ) + p j + (ε : WithTop ℝ)) with hle | hle
    · exact max_eq_right hle
    · exact absurd (max_eq_left hle ▸ hinc) (lt_irrefl _)
  | deadendOrigin _ _ hsink => exact Or.inl hsink
  | deadendContract _ q _ _ _ | extend _ q _ _ _ _ _ _ | contract _ q _ _ _ _ =>
    simp only [AuctionIterate.mkWalk_term, AuctionIterate.mkWalk_walk] at hterm hpath
    exact absurd (hterm ▸ Quiver.Path.start_mem_vertices q) hpath.target_notMem_vertices_of_cons

private lemma GenStep.prefix_step {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : GenStep D a ε s t it it')
    {u n v : V} (p : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n) (r : ArrowWalk D.AdjHom n v)
    (hr : it.path = ⟨v, (p.cons e).comp r⟩) :
    (∃ (v' : V) (r' : ArrowWalk D.AdjHom n v'), it'.path = ⟨v', (p.cons e).comp r'⟩) ∨
      (it.term = n ∧ ArrowWalk.length it'.walk ≤ ArrowWalk.length it.walk ∧
        it'.path = ⟨u, p⟩) := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  cases h with
  | extendOrigin _ _ _ _ | deadendOrigin _ _ _ =>
    have hlen := congrArg (fun (σ : Σ w, ArrowWalk D.AdjHom s w) ↦ σ.2.length) hr
    simp only [AuctionIterate.mkWalk_path, Quiver.Path.length_nil, Quiver.Path.length_comp,
      Quiver.Path.length_cons] at hlen; omega
  | @deadendContract _ _ _ q' e₀ _ _ | @contract _ _ _ _ q' e₀ _ _ _ =>
    cases r with
    | nil =>
      simp only [Quiver.Path.comp_nil] at hr; cases hr; exact Or.inr ⟨rfl, Nat.le_succ _, rfl⟩
    | @cons mid _ r₀ e₂ =>
      change (⟨_, q'.cons e₀⟩ : Σ w, ArrowWalk D.AdjHom s w) =
        ⟨v, ((p.cons e).comp r₀).cons e₂⟩ at hr
      exact Or.inl ⟨_, r₀, sigma_cons_eq_sigma_cons hr⟩
  | @extend _ _ _ j' _ _ _ _ e'' _ _ =>
    obtain ⟨e''', he'''⟩ := sigma_eq_cons_right hr e''
    exact Or.inl ⟨j', r.cons e''', he'''⟩

private lemma GenStep.extend_cases {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : GenStep D a ε s t it it')
    (hno : ¬ ArrowWalk.length it'.walk ≤ ArrowWalk.length it.walk) :
    (it.path = ⟨s, ArrowWalk.nil s⟩ ∧ ∃ (j : V) (e : D.AdjHom s j),
      it'.path = ⟨j, (ArrowWalk.nil s).cons e⟩ ∧
      (a s j : WithTop ℝ) + it.price j + (ε : WithTop ℝ) ≤ it'.price s) ∨
    (∃ (u n : V) (q : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n) (j : V) (e' : D.AdjHom n j),
      it.path = ⟨n, q.cons e⟩ ∧ it'.path = ⟨j, (q.cons e).cons e'⟩ ∧
      (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + it.price j < it.price u) := by
  cases h with
  | @extendOrigin p _ j _ e =>
    exact Or.inl ⟨rfl, j, e, rfl, by simp only [Function.update_self, le_max_right]⟩
  | deadendOrigin _ _ _ => exact absurd le_rfl hno
  | deadendContract _ _ _ _ _ | contract _ _ _ _ _ _ => exact absurd (Nat.le_succ _) hno
  | @extend _ u n j q e _ _ e' hcond _ => exact Or.inr ⟨u, n, q, e, j, e', rfl, rfl, hcond⟩

private lemma GenStep.outsidePrefixLen_le {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (h : GenStep D a ε s t it it') (pS : V → Bool)
    (hpS : ArrowWalk.length it'.walk ≤ ArrowWalk.length it.walk → pS it.term = true) :
    outsidePrefixLen pS it.walk ≤ outsidePrefixLen pS it'.walk := by
  cases h with
  | extendOrigin _ _ _ e => exact outsidePrefixLen_le_cons pS _ e
  | deadendOrigin _ _ _ => exact le_rfl
  | @deadendContract _ _ _ q e _ _ | @contract _ _ _ _ q e _ _ _ =>
    exact (outsidePrefixLen_cons_of_mem (hpS (Nat.le_succ _)) q e).le
  | extend _ _ _ _ _ e' _ _ => exact outsidePrefixLen_le_cons pS _ e'

private def IsNonExtStep {D : Digraph V} {s : V} (seq : ℕ → AuctionIterate D s)
    (m : ℕ) (v : V) : Prop :=
  (seq m).term = v ∧ ArrowWalk.length (seq (m + 1)).walk ≤ ArrowWalk.length (seq m).walk

private lemma prefix_locked_contradiction {D : Digraph V} {a : V → V → ℝ} {s : V}
    {seq : ℕ → AuctionIterate D s}
    (hmod : ∀ m, ModDownhillPathProperty a (seq m).price (seq m).walk)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → ∀ v, (seq k).price v ≤ (seq m).price v)
    {m₀ : ℕ} {u n : V} (p : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n)
    (hpref : ∀ k : ℕ, ∃ (v : V) (r : ArrowWalk D.AdjHom n v),
      (seq (m₀ + k)).path = ⟨v, (p.cons e).comp r⟩)
    (hn : n ∈ divergentNodes seq)
    {Bu : ℝ} (hBu : ∀ k : ℕ, (seq (m₀ + k)).price u < (Bu : WithTop ℝ)) : False := by
  obtain ⟨m, hm⟩ := (mem_divergentNodes_iff seq n).mp hn (Bu - a u n)
  obtain ⟨v, r, hr⟩ := hpref m
  have hmod_m := hmod (m₀ + m)
  change ModDownhillPathProperty a (seq (m₀ + m)).price (seq (m₀ + m)).path.2 at hmod_m
  rw [hr] at hmod_m
  have he := ((modDownhillPathProperty_cons a _ p e).mp
    (ModDownhillPathProperty.of_comp_left hmod_m)).2
  rw [isLevelOrDownhill_iff] at he
  have h1 : ((Bu : ℝ) : WithTop ℝ) ≤ (a u n : WithTop ℝ) + (seq (m₀ + m)).price n := by
    rw [show Bu = a u n + (Bu - a u n) by ring, WithTop.coe_add]
    exact add_le_add le_rfl (hm.trans (hmono (Nat.le_add_left m m₀) n))
  linarith [WithTop.coe_lt_coe.mp ((h1.trans he).trans_lt (hBu m))]

private lemma genStep_mem_divergentNodes_of_inf_nonext {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {s t : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hε : 0 < ε)
    (hinit : seq 0 = AuctionIterate.init D s p₀)
    (hstep : ∀ m, GenStep D a ε s t (seq m) (seq (m + 1)))
    (hmod : ∀ m, ModDownhillPathProperty a (seq m).price (seq m).walk)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → ∀ v, (seq k).price v ≤ (seq m).price v)
    {v : V} (hinf : ∀ M : ℕ, ∃ m ≥ M, IsNonExtStep seq m v) :
    v ∈ divergentNodes seq := by
  by_cases htop : ∃ m, (seq (m + 1)).price v = ⊤
  · obtain ⟨m, hm⟩ := htop; exact fun B ↦ ⟨m + 1, hm ▸ le_top⟩
  · push Not at htop
    refine mem_divergentNodes_of_inf_add_le (p₀ v) hε (by rw [hinit, AuctionIterate.init_price])
      (fun _ _ hkm ↦ hmono hkm v) fun M ↦ ?_
    obtain ⟨m, hm, hterm, hlen⟩ := hinf M
    rcases (hstep m).nonext_cases (hmod m) hterm hlen with ⟨_, htp⟩ | ⟨_, _, _, hadd⟩
    · exact absurd htp (htop m)
    · exact ⟨m, hm, hadd⟩

private lemma genStep_no_arc_from_divergentNodes {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {s t : V} {seq : ℕ → AuctionIterate D s}
    (hstep : ∀ m, GenStep D a ε s t (seq m) (seq (m + 1)))
    (hinv : ∀ m, ModDownhillPathProperty a (seq m).price (seq m).walk ∧
      (seq m).walk.IsPath ∧ TopClosed D (seq m).price)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → ∀ v, (seq k).price v ≤ (seq m).price v)
    {x y : V} (hxy : D.Adj x y) (hx : x ∈ divergentNodes seq) :
    y ∈ divergentNodes seq := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  by_contra hy
  obtain ⟨By, hBy⟩ := lt_coe_of_not_mem_divergentNodes hy
  have hne_top_x : ∀ m, (seq m).price x ≠ ⊤ := fun m htop ↦
    not_lt_of_ge ((topClosed_iff D _).mp (hinv m).2.2 htop hxy ▸ le_top) (hBy m)
  let B : ℝ := a x y + By + ε + 1
  have hcontrad : ∀ m, (B : WithTop ℝ) ≤ (seq (m + 1)).price x →
      (D.IsSink x ∨ ∃ j, IsMinSucc D a (seq m).price x j ∧
        (seq (m + 1)).price x = (a x j : WithTop ℝ) + (seq m).price j + (ε : WithTop ℝ)) →
      False := by
    rintro m hBm (hsink | ⟨j, hj, hupd⟩)
    · exact absurd hxy (hsink y)
    · rw [isMinSucc_iff] at hj
      have hlt : (B : WithTop ℝ) ≤ (a x y : WithTop ℝ) + (By : WithTop ℝ) + (ε : WithTop ℝ) :=
        hBm.trans <| hupd ▸ add_le_add ((hj.2 y hxy).trans (add_le_add le_rfl (hBy m).le)) le_rfl
      simp only [B, ← WithTop.coe_add, WithTop.coe_le_coe] at hlt; linarith
  by_cases hinf : ∀ M : ℕ, ∃ m ≥ M, IsNonExtStep seq m x
  · obtain ⟨M, hM⟩ := (mem_divergentNodes_iff seq x).mp hx B
    obtain ⟨m, hm, hterm, hlen⟩ := hinf M
    exact hcontrad m (hM.trans (hmono (hm.trans (Nat.le_succ m)) x))
      (((hstep m).nonext_cases (hinv m).1 hterm hlen).imp And.left fun ⟨j, hj, hu, _⟩ ↦ ⟨j, hj, hu⟩)
  · push Not at hinf; obtain ⟨m₀, hm₀⟩ := hinf
    by_cases hxs : x = s
    · subst hxs
      obtain ⟨M₁, hM₁⟩ := (mem_divergentNodes_iff seq x).mp hx B
      let M := max m₀ M₁
      obtain ⟨rM, hrM⟩ := WithTop.ne_top_iff_exists.mp (hne_top_x M)
      obtain ⟨m', hm'⟩ := (mem_divergentNodes_iff seq x).mp hx (rM + 1)
      have hlt_m' : (seq M).price x < (seq m').price x :=
        hrM ▸ (WithTop.coe_lt_coe.mpr (by linarith)).trans_le hm'
      obtain ⟨m, hmM, hinc⟩ := exists_lt_succ_of_lt (f := fun k ↦ (seq k).price x)
        (le_of_not_gt fun h ↦ not_lt_of_ge (hmono h.le x) hlt_m') hlt_m'
      have hterm : (seq m).term = x := by
        by_contra hne; exact ne_of_lt hinc ((hstep m).price_eq_of_ne_term (Ne.symm hne)).symm
      exact hcontrad m
        (hM₁.trans (hmono ((le_max_right m₀ M₁).trans (hmM.trans (Nat.le_succ m))) x))
        ((hstep m).origin_inc_cases (hinv m).2.1 hterm hinc)
    · have hex_ext : ∃ m₁ ≥ m₀, ∃ (u : V) (q : ArrowWalk D.AdjHom s u) (e : D.AdjHom u x)
          (j₀ : V) (e' : D.AdjHom x j₀), (seq m₁).path = ⟨x, q.cons e⟩ ∧
            (seq (m₁ + 1)).path = ⟨j₀, (q.cons e).cons e'⟩ := by
        by_contra hno_ext; push Not at hno_ext
        have hm₀_eq : ∀ k : ℕ, (seq (m₀ + k)).price x = (seq m₀).price x := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            refine Eq.trans ?_ ih
            by_cases hterm : (seq (m₀ + k)).term = x
            · have hgt : ¬ ArrowWalk.length (seq (m₀ + k + 1)).walk ≤
                  ArrowWalk.length (seq (m₀ + k)).walk :=
                fun hle ↦ hm₀ _ (Nat.le_add_right m₀ k) ⟨hterm, hle⟩
              rcases (hstep (m₀ + k)).extend_cases hgt with
                ⟨hp, _⟩ | ⟨u, n, q, e, j, e', hp, hp', _⟩
              · exact absurd (hterm.symm.trans (congrArg Sigma.fst hp)) hxs
              · obtain rfl : n = x := (congrArg Sigma.fst hp).symm.trans hterm
                exact absurd hp' (hno_ext _ (Nat.le_add_right m₀ k) u q e j e' hp)
            · exact (hstep (m₀ + k)).price_eq_of_ne_term (Ne.symm hterm)
        obtain ⟨rm₀, hrm₀⟩ := WithTop.ne_top_iff_exists.mp (hne_top_x m₀)
        obtain ⟨m, hm⟩ := (mem_divergentNodes_iff seq x).mp hx (rm₀ + 1)
        have hle_max := hm.trans (hmono (Nat.le_add_left m m₀) x)
        rw [hm₀_eq m, ← hrm₀, WithTop.coe_le_coe] at hle_max; linarith
      obtain ⟨m₁, _, u, q, e, j₀, e', _, hm₁_succ⟩ := hex_ext
      have hprefix : ∀ k : ℕ, ∃ (v : V) (r : ArrowWalk D.AdjHom x v),
          (seq (m₁ + 1 + k)).path = ⟨v, (q.cons e).comp r⟩ := fun k ↦ by
        induction k with
        | zero => exact ⟨j₀, (ArrowWalk.nil x).cons e', hm₁_succ⟩
        | succ k ih =>
          obtain ⟨v, r, hr⟩ := ih
          exact ((hstep (m₁ + 1 + k)).prefix_step q e r hr).elim id
            fun ⟨hterm, hlen, _⟩ ↦ absurd ⟨hterm, hlen⟩ (hm₀ (m₁ + 1 + k) (by omega))
      have hprice_u : ∀ k : ℕ, (seq (m₁ + 1 + k)).price u = (seq (m₁ + 1)).price u := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          obtain ⟨v, r, hr⟩ := hprefix k
          have hne_u : u ≠ (seq (m₁ + 1 + k)).term := by
            have hpath_k : (seq (m₁ + 1 + k)).path.2.IsPath := (hinv (m₁ + 1 + k)).2.1
            rw [show (seq (m₁ + 1 + k)).term = v from congrArg Sigma.fst hr]
            rw [hr] at hpath_k; exact ne_end_of_isPath_comp q e r hpath_k
          exact ((hstep (m₁ + 1 + k)).price_eq_of_ne_term hne_u).trans ih
      obtain ⟨ru, hru⟩ := WithTop.ne_top_iff_exists.mp fun htop ↦
        hne_top_x (m₁ + 1) ((topClosed_iff D _).mp (hinv (m₁ + 1)).2.2 htop e.down)
      exact prefix_locked_contradiction (fun m ↦ (hinv m).1) hmono q e hprefix hx (Bu := ru + 1)
        fun k ↦ by rw [hprice_u k, ← hru, WithTop.coe_lt_coe]; linarith

private lemma genStep_origin_mem_divergentNodes [Finite V] {D : Digraph V} {a : V → V → ℝ}
    {ε : ℝ} {s t : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hε : 0 < ε)
    (hinit : seq 0 = AuctionIterate.init D s p₀)
    (hstep : ∀ m, GenStep D a ε s t (seq m) (seq (m + 1)))
    (hinv : ∀ m, ModDownhillPathProperty a (seq m).price (seq m).walk ∧
      (seq m).walk.IsPath ∧ TopClosed D (seq m).price)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → ∀ v, (seq k).price v ≤ (seq m).price v) :
    s ∈ divergentNodes seq := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Quiver V := ⟨D.AdjHom⟩
  by_contra hs
  let S : Set V := divergentNodes seq
  let pS : V → Bool := fun v ↦ decide (v ∈ S)
  obtain ⟨m₀, hm₀⟩ := finite_exists_nat_bound (fun v ↦ v ∉ S) (fun v m ↦ ¬ IsNonExtStep seq m v)
    fun v hv ↦ by
      by_contra hinf; push Not at hinf
      exact hv (genStep_mem_divergentNodes_of_inf_nonext hε hinit hstep (fun m ↦ (hinv m).1)
        hmono hinf)
  obtain ⟨Ball, hBall⟩ : ∃ Ball : ℝ, ∀ v ∉ S, ∀ m, (seq m).price v < (Ball : WithTop ℝ) := by
    let f : V → ℝ :=
      fun v ↦ if hv : v ∈ S then 0 else (lt_coe_of_not_mem_divergentNodes hv).choose
    refine ⟨Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ f, fun v hv m ↦ ?_⟩
    exact (show (seq m).price v < (f v : WithTop ℝ) by
        simpa [f, hv] using (lt_coe_of_not_mem_divergentNodes hv).choose_spec m).trans_le
      (WithTop.coe_le_coe.mpr (Finset.le_sup' f (Finset.mem_univ v)))
  let amin : ℝ := Finset.univ.inf' ⟨(s, s), Finset.mem_univ (s, s)⟩ fun p : V × V ↦ a p.1 p.2
  have hamin : ∀ u v : V, amin ≤ a u v :=
    fun u v ↦ Finset.inf'_le (fun p : V × V ↦ a p.1 p.2) (Finset.mem_univ (u, v))
  let C : ℝ := max (Ball - 2 * amin + 1) (Ball - amin - ε + 1)
  obtain ⟨m₁', hm₁'⟩ := finite_exists_nat_bound (fun j ↦ j ∈ S)
    (fun j m ↦ (C : WithTop ℝ) ≤ (seq m).price j)
    fun j hj ↦ mem_divergentNodes_eventually_of_mono (fun _ _ h ↦ hmono h j) hj C
  let m₁ := max m₀ m₁'
  let f : ℕ → ℕ := fun m ↦ outsidePrefixLen pS (seq m).walk
  have hf_mono : ∀ m ≥ m₀, f m ≤ f (m + 1) := fun m hm ↦
    (hstep m).outsidePrefixLen_le pS fun hlen ↦ decide_eq_true_iff.mpr <| by
      by_contra hterm; exact hm₀ (seq m).term hterm m hm ⟨rfl, hlen⟩
  have hf_bdd : ∀ m, f m < Fintype.card V := fun m ↦
    (outsidePrefixLen_le_length pS (seq m).walk).trans_lt
      (Quiver.Path.length_lt_card_of_nodup_vertices ((ArrowWalk.isPath_def _).mp (hinv m).2.1))
  obtain ⟨m₂, _, hm₂⟩ := nat_monotone_bounded_stabilizes hf_mono hf_bdd
  have h_ext_out : ∀ m ≥ m₂, (∀ x ∈ (seq m).walk.vertices, pS x = false) →
      ∀ {v j : V} (w : ArrowWalk D.AdjHom s v) (e : D.AdjHom v j),
      (seq m).path = ⟨v, w⟩ → (seq (m + 1)).path = ⟨j, w.cons e⟩ → j ∉ S → False := by
    intro m hm hall v j w e hp hp' hjS
    have hwall : ∀ x ∈ ArrowWalk.vertices w, pS x = false := fun x hx ↦ by
      change ∀ y ∈ (seq m).path.2.vertices, pS y = false at hall; rw [hp] at hall; exact hall x hx
    have hwall' : ∀ x ∈ ArrowWalk.vertices (w.cons e), pS x = false := fun x hx ↦ by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hwall x) fun h ↦ decide_eq_false_iff_not.mpr (h ▸ hjS)
    have hfm : f m = ArrowWalk.length w := by
      change outsidePrefixLen pS (seq m).path.2 = _; rw [hp]
      exact outsidePrefixLen_eq_length_of_all hwall
    have hfm1 : f (m + 1) = ArrowWalk.length w + 1 := by
      change outsidePrefixLen pS (seq (m + 1)).path.2 = _
      rw [hp', outsidePrefixLen_eq_length_of_all hwall']; rfl
    have heq := (hm₂ (m + 1) (hm.trans (Nat.le_succ m))).trans (hm₂ m hm).symm; omega
  let m₃ := max m₁ m₂
  have hm₃_nonempty : ∀ m ≥ m₃, ¬ ∀ x ∈ (seq m).walk.vertices, pS x = false := fun m hm hall ↦ by
    have hm_m₀ : m₀ ≤ m := (le_max_left m₀ _).trans ((le_max_left m₁ m₂).trans hm)
    have hm_m₁ : m₁' ≤ m := (le_max_right m₀ _).trans ((le_max_left m₁ m₂).trans hm)
    have hm_m₂ : m₂ ≤ m := (le_max_right m₁ m₂).trans hm
    have hgt : ¬ ArrowWalk.length (seq (m + 1)).walk ≤ ArrowWalk.length (seq m).walk :=
      fun hle ↦ hm₀ (seq m).term (decide_eq_false_iff_not.mp
        (hall _ (Quiver.Path.end_mem_vertices _))) m hm_m₀ ⟨rfl, hle⟩
    rcases (hstep m).extend_cases hgt with
      ⟨hp, j, e, hp', hprice_s⟩ | ⟨u, n, q, e, j, e', hp, hp', hcond⟩
    · by_cases hjS : j ∈ S
      · have hreal : Ball + 1 ≤ a s j + C + ε := by
          linarith [hamin s j, show Ball - amin - ε + 1 ≤ C from le_max_right _ _]
        have h1 : ((Ball + 1 : ℝ) : WithTop ℝ) ≤ (seq (m + 1)).price s :=
          ((WithTop.coe_le_coe.mpr hreal).trans_eq (by simp [WithTop.coe_add])).trans
            ((add_le_add (add_le_add le_rfl (hm₁' j hjS m hm_m₁)) le_rfl).trans hprice_s)
        linarith [WithTop.coe_lt_coe.mp (h1.trans_lt (hBall s hs (m + 1)))]
      · exact h_ext_out m hm_m₂ hall (.nil s) e hp hp' hjS
    · by_cases hjS : j ∈ S
      · have hu_out : u ∉ S := decide_eq_false_iff_not.mp <| hall u (by
          change u ∈ (seq m).path.2.vertices
          rw [hp, ArrowWalk.vertices_cons, List.concat_eq_append]
          exact List.mem_append_left _ (Quiver.Path.end_mem_vertices q))
        have hreal : Ball + 1 ≤ a u n + a n j + C := by
          linarith [hamin u n, hamin n j, show Ball - 2 * amin + 1 ≤ C from le_max_left _ _]
        have h1 : ((Ball + 1 : ℝ) : WithTop ℝ) ≤
            (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + (seq m).price j :=
          ((WithTop.coe_le_coe.mpr hreal).trans_eq (by simp [WithTop.coe_add, add_assoc])).trans
            (add_le_add le_rfl (hm₁' j hjS m hm_m₁))
        linarith [WithTop.coe_lt_coe.mp ((h1.trans_lt hcond).trans (hBall u hu_out m))]
      · exact h_ext_out m hm_m₂ hall (q.cons e) e' hp hp' hjS
  obtain ⟨u, n, p, e, r, hm₃_walk, hp_out, hn_in⟩ := walk_split_first_mem (pS := pS)
    (decide_eq_false_iff_not.mpr hs) (seq m₃).walk (hm₃_nonempty m₃ le_rfl)
  have hpref : ∀ k : ℕ, ∃ (v : V) (r' : ArrowWalk D.AdjHom n v),
      (seq (m₃ + k)).path = ⟨v, (p.cons e).comp r'⟩ := fun k ↦ by
    induction k with
    | zero => exact ⟨(seq m₃).term, r, Sigma.ext rfl (heq_of_eq hm₃_walk)⟩
    | succ k ih =>
      obtain ⟨v, r', hr'⟩ := ih
      exact ((hstep (m₃ + k)).prefix_step p e r' hr').elim id fun ⟨_, _, hpath'⟩ ↦
        absurd (by change ∀ x ∈ (seq (m₃ + k + 1)).path.2.vertices, pS x = false
                   rw [hpath']; exact hp_out) (hm₃_nonempty (m₃ + k + 1) (by omega))
  have hu_out : u ∉ S := decide_eq_false_iff_not.mp (hp_out u (Quiver.Path.end_mem_vertices p))
  exact prefix_locked_contradiction (fun m ↦ (hinv m).1) hmono p e hpref
    (decide_eq_true_iff.mp hn_in) fun k ↦ hBall u hu_out (m₃ + k)

private lemma genStep_diverges [Finite V] {D : Digraph V} {a : V → V → ℝ}
    {ε : ℝ} {s t : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hε : 0 < ε)
    (hinit : seq 0 = AuctionIterate.init D s p₀)
    (hstep : ∀ m, GenStep D a ε s t (seq m) (seq (m + 1)))
    (hinv : ∀ m, ModDownhillPathProperty a (seq m).price (seq m).walk ∧
      (seq m).walk.IsPath ∧ TopClosed D (seq m).price)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → ∀ v, (seq k).price v ≤ (seq m).price v) :
    (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
      (∀ v ∈ divergentNodes seq, ∀ B : ℝ, ∃ m₀, ∀ m ≥ m₀, (B : WithTop ℝ) ≤ (seq m).price v) ∧
      (∀ ⦃x y : V⦄, D.Adj x y → x ∈ divergentNodes seq → y ∈ divergentNodes seq) := by
  have hnonterm : ∀ m, (seq m).term ≠ t := fun m ↦ (hstep m).term_ne_target
  have ht_const : ∀ m, (seq m).price t = (p₀ t : WithTop ℝ) := fun m ↦ by
    induction m with
    | zero => rw [hinit, AuctionIterate.init_price]
    | succ m ih => exact ((hstep m).price_eq_of_ne_term (hnonterm m).symm).trans ih
  have ht_not : t ∉ divergentNodes seq := fun ht ↦ by
    obtain ⟨m, hm⟩ := (mem_divergentNodes_iff seq t).mp ht (p₀ t + 1)
    rw [ht_const m, WithTop.coe_le_coe] at hm; linarith
  exact ⟨hnonterm, genStep_origin_mem_divergentNodes hε hinit hstep hinv hmono, ht_not,
    fun v hv B ↦ mem_divergentNodes_eventually_of_mono (fun _ _ h ↦ hmono h v) hv B,
    fun _ _ hxy hx ↦ genStep_no_arc_from_divergentNodes hstep hinv hmono hxy hx⟩

private lemma genStep_terminates [Finite V] {D : Digraph V} {a : V → V → ℝ}
    {ε : ℝ} {s t : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hε : 0 < ε)
    (hinit : seq 0 = AuctionIterate.init D s p₀)
    (hrun_step : ∀ m, ((seq m).term = t ∧ seq (m + 1) = seq m) ∨
      GenStep D a ε s t (seq m) (seq (m + 1)))
    (hinv : ∀ m, ModDownhillPathProperty a (seq m).price (seq m).walk ∧
      (seq m).walk.IsPath ∧ TopClosed D (seq m).price)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → ∀ v, (seq k).price v ≤ (seq m).price v)
    (hreach : Nonempty (ArrowWalk D.AdjHom s t)) : ∃ m, (seq m).term = t := by
  by_contra hno; push Not at hno
  obtain ⟨_, hs, ht, -, hclosed⟩ := genStep_diverges hε hinit
    (fun m ↦ (hrun_step m).elim (fun h ↦ absurd h.1 (hno m)) id) hinv hmono
  obtain ⟨w⟩ := hreach
  suffices ∀ {v : V} (p : ArrowWalk D.AdjHom s v), v ∈ divergentNodes seq from ht (this w)
  intro v p; induction p with | nil => exact hs | cons _ e ih => exact hclosed e.down ih

end GenericTermination

section MainTheorems
variable {V : Type*}

/-- **AWPC Divergence** (Section 3, L277-279): if no `s`-to-`t` walk exists, any AWPC run never
reaches `t` and prices diverge to `∞` on `divergentNodes seq` containing `s` and excluding `t`. -/
theorem awpc_diverges [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) {s t : V} {p₀ : V → ℝ}
    {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq)
    (hnoreach : IsEmpty (ArrowWalk D.AdjHom s t)) :
    (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
      (∀ v ∈ divergentNodes seq, ∀ B : ℝ, ∃ m₀, ∀ m ≥ m₀, (B : WithTop ℝ) ≤ (seq m).price v) ∧
      (∀ ⦃x y : V⦄, D.Adj x y → x ∈ divergentNodes seq → y ∈ divergentNodes seq) :=
  genStep_diverges hε ((isAWPCRun_iff a ε s t p₀ seq).mp hrun).1
    (fun m ↦ (((isAWPCRun_iff a ε s t p₀ seq).mp hrun).2 m).elim
      (fun h ↦ absurd h.1 fun hm ↦ hnoreach.elim (hm ▸ (seq m).walk)) (·.toGenStep))
    (fun m ↦ have hi := (awpcInvariant_iff _ _).mp (hrun.invariant hloop hcyc hε.le m)
      ⟨hi.1.to_modDownhill, hi.2.1, hi.2.2⟩)
    (fun _ _ hkm v ↦ hrun.price_mono_of_le hloop hcyc hε.le hkm v)

/-- **AWPC Finite Termination** (Section 3, L277-279): on a finite loopless digraph with
nonnegative cycle weights and `0 < ε`, any AWPC run reaches `t` if an `s`-to-`t` walk exists. -/
theorem awpc_terminates [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) {s t : V} {p₀ : V → ℝ}
    {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq)
    (hreach : Nonempty (ArrowWalk D.AdjHom s t)) : ∃ m, (seq m).term = t :=
  genStep_terminates hε ((isAWPCRun_iff a ε s t p₀ seq).mp hrun).1
    (fun m ↦ (((isAWPCRun_iff a ε s t p₀ seq).mp hrun).2 m).imp id (·.toGenStep))
    (fun m ↦ have hi := (awpcInvariant_iff _ _).mp (hrun.invariant hloop hcyc hε.le m)
      ⟨hi.1.to_modDownhill, hi.2.1, hi.2.2⟩)
    (fun _ _ hkm v ↦ hrun.price_mono_of_le hloop hcyc hε.le hkm v) hreach

/-- **AWPC Termination Characterization**: AWPC terminates iff an `s`-to-`t` walk exists. -/
theorem awpc_terminates_iff [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) {s t : V} {p₀ : V → ℝ}
    {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq) :
    (∃ m, (seq m).term = t) ↔ Nonempty (ArrowWalk D.AdjHom s t) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨hm ▸ (seq m).walk⟩, awpc_terminates hloop hcyc hε hrun⟩

/-- **APC Finite Termination** (Proposition 2.1, first half): on a finite loopless digraph with
`0 < ε`, every APC run reaches `t` whenever an `s`-to-`t` walk exists. -/
theorem apc_terminates [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {ε : ℝ} (hε : 0 < ε)
    {s t : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAPCRun ε s t p₀ seq)
    (hreach : Nonempty (ArrowWalk D.AdjHom s t)) : ∃ m, (seq m).term = t :=
  awpc_terminates hloop (nonnegCycleWeights_zero D) hε ((isAPCRun_iff ε s t p₀ seq).mp hrun) hreach

/-- **APC Divergence** (Proposition 2.1, second half): if no `s`-to-`t` walk exists, any APC run
never terminates and `p_i → ∞` on `divergentNodes seq` containing `s` and excluding `t`. -/
theorem apc_diverges [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {ε : ℝ} (hε : 0 < ε)
    {s t : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAPCRun ε s t p₀ seq)
    (hnoreach : IsEmpty (ArrowWalk D.AdjHom s t)) :
    (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
      (∀ v ∈ divergentNodes seq, ∀ B : ℝ, ∃ m₀, ∀ m ≥ m₀, (B : WithTop ℝ) ≤ (seq m).price v) ∧
      (∀ ⦃x y : V⦄, D.Adj x y → x ∈ divergentNodes seq → y ∈ divergentNodes seq) :=
  awpc_diverges hloop (nonnegCycleWeights_zero D) hε ((isAPCRun_iff ε s t p₀ seq).mp hrun)
    hnoreach

/-- **APC Termination Characterization**: APC terminates iff an `s`-to-`t` walk exists. -/
theorem apc_terminates_iff [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {ε : ℝ} (hε : 0 < ε)
    {s t : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAPCRun ε s t p₀ seq) :
    (∃ m, (seq m).term = t) ↔ Nonempty (ArrowWalk D.AdjHom s t) :=
  awpc_terminates_iff hloop (nonnegCycleWeights_zero D) hε ((isAPCRun_iff ε s t p₀ seq).mp hrun)

/-- **Modified AWPC Divergence** (Section 3.3, footnote L455-459): if no `s`-to-`t` walk exists,
any `ε`-CS modified AWPC run never terminates and diverges on `divergentNodes seq`. -/
theorem modAWPC_diverges [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) {s t : V} {p₀ : V → ℝ}
    (hp₀ : ∀ i j : V, D.Adj i j → p₀ i ≤ a i j + p₀ j + ε)
    {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq)
    (hnoreach : IsEmpty (ArrowWalk D.AdjHom s t)) :
    (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
      (∀ v ∈ divergentNodes seq, ∀ B : ℝ, ∃ m₀, ∀ m ≥ m₀, (B : WithTop ℝ) ≤ (seq m).price v) ∧
      (∀ ⦃x y : V⦄, D.Adj x y → x ∈ divergentNodes seq → y ∈ divergentNodes seq) :=
  genStep_diverges hε ((isModAWPCRun_iff a ε s t p₀ seq).mp hrun).1
    (fun m ↦ (((isModAWPCRun_iff a ε s t p₀ seq).mp hrun).2 m).elim
      (fun h ↦ absurd h.1 fun hm ↦ hnoreach.elim (hm ▸ (seq m).walk)) (·.toGenStep))
    (fun m ↦ have hi := hrun.invariant hloop hcyc hε.le hp₀ m
      ⟨((epsCS_iff _ _ _ _).mp hi.1).2, hi.2.1, hi.2.2⟩)
    (fun _ _ hkm v ↦ hrun.price_mono_of_le hloop hcyc hε.le hp₀ hkm v)

/-- **Modified AWPC Finite Termination** (Section 3.3, footnote L455-459): under initial `ε`-CS, a
modified AWPC run reaches `t` whenever an `s`-to-`t` walk exists. -/
theorem modAWPC_terminates [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) {s t : V} {p₀ : V → ℝ}
    (hp₀ : ∀ i j : V, D.Adj i j → p₀ i ≤ a i j + p₀ j + ε)
    {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq)
    (hreach : Nonempty (ArrowWalk D.AdjHom s t)) : ∃ m, (seq m).term = t :=
  genStep_terminates hε ((isModAWPCRun_iff a ε s t p₀ seq).mp hrun).1
    (fun m ↦ (((isModAWPCRun_iff a ε s t p₀ seq).mp hrun).2 m).imp id (·.toGenStep))
    (fun m ↦ have hi := hrun.invariant hloop hcyc hε.le hp₀ m
      ⟨((epsCS_iff _ _ _ _).mp hi.1).2, hi.2.1, hi.2.2⟩)
    (fun _ _ hkm v ↦ hrun.price_mono_of_le hloop hcyc hε.le hp₀ hkm v) hreach

/-- **Modified AWPC Termination Characterization**: under initial `ε`-CS, modified AWPC terminates
iff an `s`-to-`t` walk exists. -/
theorem modAWPC_terminates_iff [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) {s t : V} {p₀ : V → ℝ}
    (hp₀ : ∀ i j : V, D.Adj i j → p₀ i ≤ a i j + p₀ j + ε)
    {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq) :
    (∃ m, (seq m).term = t) ↔ Nonempty (ArrowWalk D.AdjHom s t) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨hm ▸ (seq m).walk⟩, modAWPC_terminates hloop hcyc hε hp₀ hrun⟩

end MainTheorems

end Papers.arxiv_2207_09588
