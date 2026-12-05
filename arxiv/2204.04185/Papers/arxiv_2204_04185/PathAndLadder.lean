module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.SparseRouting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Path Speedup Examples and the Exponential Ladder Graph (Sections 4–5)

Formalizes the generic path-to-`TeleRound` compiler (`TeleRound.ofPaths`), the Section 4–5 path
graph `P_N` speedup and worst-case `O(1)` results, and the Section 5 exponential ladder graph
`L(n)` with **Proposition 5.1** (`worstTeleRoutingTime (ladderGraph n) a ≤ 11` for `6 ≤ a`) and
`Ω(log N)` worst-case teleportation advantage.

## Main definitions

* `Papers.arxiv_2204_04185.TeleRound.ofPaths`: compiles a family of simple paths with vertex
  endpoint incidence `≤ m` into a `TeleRound` of depth `2 * m - 1` (`m ≤ a`).
* `Papers.arxiv_2204_04185.piDiam`, `piRainbow`, `piPathRefl`, `ladderPath`: explicit
  permutations and canonical ladder routing paths from Sections 4–5.

## Main results

* `Papers.arxiv_2204_04185.teleAdvantagePerm_piDiam_ge`, `teleAdvantagePerm_piRainbow_ge`,
  `teleAdvantage_pathGraph_le`: `Ω(N)` / `Ω(N / m)` per-permutation speedups and `O(1)` worst-case
  advantage on `P_N`.
* `Papers.arxiv_2204_04185.worstTeleRoutingTime_ladderGraph_le`: **Proposition 5.1**,
  `worstTeleRoutingTime (ladderGraph n) a ≤ 11` for `6 ≤ a`.
* `Papers.arxiv_2204_04185.teleAdvantage_ladderGraph_ge`: `((n - 1 : ℕ) : ℝ) / 11 ≤ adv(L(n))`
  for `2 ≤ n` and `6 ≤ a`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Generic Path-to-`TeleRound` Compiler -/

section PathToTeleRound

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The finset of oriented path-edge endpoints incident to vertex `v`: `(⟨u, i⟩, false)` records
the outgoing endpoint `(P u).getVert i` and `(⟨u, i⟩, true)` records the incoming endpoint
`(P u).getVert (i + 1)`. -/
def pathIncidence {π : Equiv.Perm V} (P : ∀ u : V, G.Walk u (π u)) (v : V) :
    Finset ((Σ u : V, Fin (P u).length) × Bool) :=
  Finset.univ.filter fun e ↦
    if e.2 then (P e.1.1).getVert (e.1.2.1 + 1) = v else (P e.1.1).getVert e.1.2.1 = v

theorem mem_pathIncidence_iff {π : Equiv.Perm V} (P : ∀ u : V, G.Walk u (π u)) (v : V)
    (e : (Σ u : V, Fin (P u).length) × Bool) :
    e ∈ pathIncidence P v ↔
      (if e.2 then (P e.1.1).getVert (e.1.2.1 + 1) = v else (P e.1.1).getVert e.1.2.1 = v) := by
  simp [pathIncidence]

/-- On simple paths, projecting `(⟨u, i⟩, b) ↦ (u, b)` is injective on `pathIncidence P v`. -/
theorem pathIncidence_proj_injOn {π : Equiv.Perm V} (P : ∀ u : V, G.Walk u (π u))
    (hpath : ∀ u : V, (P u).IsPath) (v : V) :
    Set.InjOn (fun e : (Σ u : V, Fin (P u).length) × Bool ↦ (e.1.1, e.2))
      (pathIncidence P v : Set _) := by
  intro e₁ he₁ e₂ he₂ heq
  rcases e₁ with ⟨⟨u₁, i₁⟩, b₁⟩
  rcases e₂ with ⟨⟨u₂, i₂⟩, b₂⟩
  have hu : u₁ = u₂ := congrArg Prod.fst heq
  have hb : b₁ = b₂ := congrArg Prod.snd heq
  subst hu; subst hb
  have h1 := (mem_pathIncidence_iff P v _).mp he₁
  have h2 := (mem_pathIncidence_iff P v _).mp he₂
  cases b₁
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hi := (hpath u₁).getVert_injOn (Nat.le_of_lt i₁.isLt) (Nat.le_of_lt i₂.isLt)
      (h1.trans h2.symm)
    exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hi))) rfl
  · simp only [↓reduceIte] at h1 h2
    have hi : i₁.1 + 1 = i₂.1 + 1 := (hpath u₁).getVert_injOn (Nat.succ_le_of_lt i₁.isLt)
      (Nat.succ_le_of_lt i₂.isLt) (h1.trans h2.symm)
    exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj hi)))) rfl

/-- If at most `k` nontrivial simple paths pass through `v`, then
`(pathIncidence P v).card ≤ 2 * k`. -/
theorem card_pathIncidence_le_two_mul {π : Equiv.Perm V} (P : ∀ u : V, G.Walk u (π u))
    (hpath : ∀ u : V, (P u).IsPath) (v : V) (k : ℕ)
    (hk : (Finset.univ.filter fun u : V ↦ 0 < (P u).length ∧ v ∈ (P u).support).card ≤ k) :
    (pathIncidence P v).card ≤ 2 * k := by
  let S := (Finset.univ.filter fun u : V ↦ 0 < (P u).length ∧ v ∈ (P u).support) ×ˢ
    (Finset.univ : Finset Bool)
  have hmaps : Set.MapsTo (fun e : (Σ u : V, Fin (P u).length) × Bool ↦ (e.1.1, e.2))
      (pathIncidence P v : Set _) (S : Set _) := by
    intro e he
    have hm := (mem_pathIncidence_iff P v e).mp he
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2.pos, ?_⟩,
      Finset.mem_univ _⟩
    cases hb : e.2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm
      exact hm ▸ Walk.getVert_mem_support (P e.1.1) e.1.2.1
    · simp only [hb, ↓reduceIte] at hm
      exact hm ▸ Walk.getVert_mem_support (P e.1.1) (e.1.2.1 + 1)
  have hle := Finset.card_le_card_of_injOn _ hmaps (pathIncidence_proj_injOn P hpath v)
  have hScard : S.card ≤ 2 * k := by
    simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    omega
  exact hle.trans hScard

/-- Greedy `(2 * m - 1)`-edge-coloring of path-edge instances when every vertex has incidence `≤ m`.
-/
private theorem exists_edge_layer_coloring {π : Equiv.Perm V} (P : ∀ u : V, G.Walk u (π u))
    (m : ℕ) (hm : 1 ≤ m) (hinc : ∀ v : V, (pathIncidence P v).card ≤ m) :
    ∃ col : (Σ u : V, Fin (P u).length) → Fin (2 * m - 1),
      ∀ e₁ e₂ : Σ u : V, Fin (P u).length, e₁ ≠ e₂ → col e₁ = col e₂ →
        let x₁ := (P e₁.1).getVert e₁.2.1
        let y₁ := (P e₁.1).getVert (e₁.2.1 + 1)
        let x₂ := (P e₂.1).getVert e₂.2.1
        let y₂ := (P e₂.1).getVert (e₂.2.1 + 1)
        x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
  classical
  let E := Σ u : V, Fin (P u).length
  let xOf (e : E) : V := (P e.1).getVert e.2.1
  let yOf (e : E) : V := (P e.1).getVert (e.2.1 + 1)
  let conflicts (e₁ e₂ : E) : Prop :=
    xOf e₁ = xOf e₂ ∨ xOf e₁ = yOf e₂ ∨ yOf e₁ = xOf e₂ ∨ yOf e₁ = yOf e₂
  have hdeg : ∀ e₁ : E, (Finset.univ.filter fun e₂ : E ↦ e₂ ≠ e₁ ∧ conflicts e₁ e₂).card ≤
      2 * m - 2 := by
    intro e₁
    let Sx : Finset E := Finset.univ.filter fun e₂ ↦
      e₂ ≠ e₁ ∧ (xOf e₂ = xOf e₁ ∨ yOf e₂ = xOf e₁)
    let Sy : Finset E := Finset.univ.filter fun e₂ ↦
      e₂ ≠ e₁ ∧ (xOf e₂ = yOf e₁ ∨ yOf e₂ = yOf e₁)
    have hsub : (Finset.univ.filter fun e₂ : E ↦ e₂ ≠ e₁ ∧ conflicts e₁ e₂) ⊆ Sx ∪ Sy := by
      intro e₂ he₂
      rcases (Finset.mem_filter.mp he₂).2 with ⟨hne, h1 | h2 | h3 | h4⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inl h1.symm⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inr h2.symm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inl h3.symm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inr h4.symm⟩)
    have hcard_bound : ∀ (v : V) (b0 : Bool), (e₁, b0) ∈ pathIncidence P v →
        (Finset.univ.filter fun e₂ : E ↦ e₂ ≠ e₁ ∧ (xOf e₂ = v ∨ yOf e₂ = v)).card ≤ m - 1 := by
      intro v b0 hmem0
      let pick : E → E × Bool := fun e₂ ↦ if xOf e₂ = v then (e₂, false) else (e₂, true)
      have hmaps : Set.MapsTo pick
          ↑(Finset.univ.filter fun e₂ : E ↦ e₂ ≠ e₁ ∧ (xOf e₂ = v ∨ yOf e₂ = v))
          ↑((pathIncidence P v).erase (e₁, b0)) := by
        intro e₂ he₂
        have hpick_fst : (pick e₂).1 = e₂ := by dsimp only [pick]; split_ifs <;> rfl
        rcases (Finset.mem_filter.mp he₂).2 with ⟨hne, hx | hy⟩
        · refine Finset.mem_erase.mpr ⟨fun h ↦ hne (hpick_fst.symm.trans (congrArg Prod.fst h)), ?_⟩
          simp only [pick, hx, ↓reduceIte]
          rw [mem_pathIncidence_iff]
          exact hx
        · by_cases hx : xOf e₂ = v
          · refine Finset.mem_erase.mpr
              ⟨fun h ↦ hne (hpick_fst.symm.trans (congrArg Prod.fst h)), ?_⟩
            simp only [pick, hx, ↓reduceIte]
            rw [mem_pathIncidence_iff]
            exact hx
          · refine Finset.mem_erase.mpr
              ⟨fun h ↦ hne (hpick_fst.symm.trans (congrArg Prod.fst h)), ?_⟩
            simp only [pick, hx, ↓reduceIte]
            rw [mem_pathIncidence_iff]
            exact hy
      have hinj : Set.InjOn pick
          ↑(Finset.univ.filter fun e₂ : E ↦ e₂ ≠ e₁ ∧ (xOf e₂ = v ∨ yOf e₂ = v)) := by
        intro a₁ _ a₂ _ h
        have hfst := congrArg Prod.fst h
        dsimp only [pick] at hfst
        split_ifs at hfst <;> exact hfst
      have hle := Finset.card_le_card_of_injOn pick hmaps hinj
      rw [Finset.card_erase_of_mem hmem0] at hle
      have hv := hinc v
      omega
    have hx_le : Sx.card ≤ m - 1 := hcard_bound (xOf e₁) false (by simp [pathIncidence, xOf])
    have hy_le : Sy.card ≤ m - 1 := hcard_bound (yOf e₁) true (by simp [pathIncidence, yOf])
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le Sx Sy)
    omega
  suffices h : ∀ T : Finset E, ∃ col : E → Fin (2 * m - 1),
      ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → col e₁ = col e₂ → ¬conflicts e₁ e₂ by
    obtain ⟨col, hcol⟩ := h Finset.univ
    refine ⟨col, fun e₁ e₂ hne hceq ↦ ?_⟩
    have hnc := hcol e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _) hne hceq
    dsimp only [conflicts, xOf, yOf] at hnc
    tauto
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0, by omega⟩, fun _ h ↦ by simp at h⟩
  | insert e T heT ih =>
    obtain ⟨col, hcol⟩ := ih
    let used : Finset (Fin (2 * m - 1)) :=
      (T.filter fun e₂ ↦ e₂ ≠ e ∧ conflicts e e₂).image col
    have hused_lt : used.card < 2 * m - 1 := by
      have h1 : used.card ≤ (T.filter fun e₂ ↦ e₂ ≠ e ∧ conflicts e e₂).card := Finset.card_image_le
      have h2 : (T.filter fun e₂ ↦ e₂ ≠ e ∧ conflicts e e₂).card ≤
          (Finset.univ.filter fun e₂ : E ↦ e₂ ≠ e ∧ conflicts e e₂).card :=
        Finset.card_le_card fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hz).2⟩
      have h3 := hdeg e
      omega
    have hfree : (Finset.univ \ used).Nonempty := by
      refine Finset.sdiff_nonempty.mpr fun hsub ↦ ?_
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨c, hc⟩ := hfree
    have hc_not : c ∉ used := (Finset.mem_sdiff.mp hc).2
    refine ⟨fun z ↦ if z = e then c else col z, ?_⟩
    intro e₁ he₁ e₂ he₂ hne hceq hconf
    have hsym : ∀ a b : E, conflicts a b → conflicts b a := by
      intro a b; dsimp only [conflicts]; tauto
    rcases Finset.mem_insert.mp he₁ with h1 | he₁T <;>
      rcases Finset.mem_insert.mp he₂ with h2 | he₂T
    · exact hne (h1.trans h2.symm)
    · have hne2 : e₂ ≠ e := fun h ↦ heT (h ▸ he₂T)
      rw [h1] at hceq hconf
      simp only [↓reduceIte, hne2] at hceq
      exact hc_not (Finset.mem_image.mpr
        ⟨e₂, Finset.mem_filter.mpr ⟨he₂T, hne2, hconf⟩, hceq.symm⟩)
    · have hne1 : e₁ ≠ e := fun h ↦ heT (h ▸ he₁T)
      rw [h2] at hceq hconf
      simp only [↓reduceIte, hne1] at hceq
      exact hc_not (Finset.mem_image.mpr
        ⟨e₁, Finset.mem_filter.mpr ⟨he₁T, hne1, hsym e₁ e hconf⟩, hceq⟩)
    · have hne1 : e₁ ≠ e := fun h ↦ heT (h ▸ he₁T)
      have hne2 : e₂ ≠ e := fun h ↦ heT (h ▸ he₂T)
      simp only [hne1, hne2, ↓reduceIte] at hceq
      exact hcol e₁ he₁T e₂ he₂T hne hceq hconf

/-- Compile any family of simple paths `P u : G.Walk u (π u)` with vertex endpoint incidence `≤ m`
into a single `TeleRound G a` of depth `2 * m - 1` (`1 ≤ m ≤ a`). -/
noncomputable def TeleRound.ofPaths {a : ℕ} (π : Equiv.Perm V)
    (P : ∀ u : V, G.Walk u (π u)) (hpath : ∀ u : V, (P u).IsPath)
    (m : ℕ) (hm : 1 ≤ m) (hma : m ≤ a)
    (hinc : ∀ v : V, (pathIncidence P v).card ≤ m) : TeleRound G a := by
  classical
  let hcol := exists_edge_layer_coloring P m hm hinc
  let slotAt (v : V) (x : pathIncidence P v) : Fin a :=
    Fin.castLE ((hinc v).trans hma) ((pathIncidence P v).equivFin x)
  exact {
    perm := π
    path := P
    isPath := hpath
    depth := 2 * m - 1
    layerOf := fun u i ↦ hcol.choose ⟨u, i⟩
    slotOut := fun u i ↦
      slotAt ((P u).getVert i.1) ⟨(⟨u, i⟩, false), by simp [pathIncidence]⟩
    slotIn := fun u i ↦
      slotAt ((P u).getVert (i.1 + 1)) ⟨(⟨u, i⟩, true), by simp [pathIncidence]⟩
    disjoint_layer := by
      intro u₁ i₁ u₂ i₂ hne hlayer
      have hne' : (⟨u₁, i₁⟩ : Σ u : V, Fin (P u).length) ≠ ⟨u₂, i₂⟩ := by
        intro h
        rcases hne with hu | hi
        · exact hu (congrArg Sigma.fst h)
        · cases h; exact hi rfl
      exact hcol.choose_spec ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ hne' hlayer
    slotOut_inj := by
      intro u₁ i₁ u₂ i₂ hv hslot
      dsimp only [slotAt] at hslot
      have hsub : ((⟨u₁, i₁⟩, false) : (Σ u : V, Fin (P u).length) × Bool) = (⟨u₂, i₂⟩, false) := by
        have h1 : ∀ (v₁ v₂ : V) (hv : v₁ = v₂)
            (x₁ : pathIncidence P v₁) (x₂ : pathIncidence P v₂),
            Fin.castLE ((hinc v₁).trans hma) ((pathIncidence P v₁).equivFin x₁) =
            Fin.castLE ((hinc v₂).trans hma) ((pathIncidence P v₂).equivFin x₂) →
            x₁.1 = x₂.1 := by
          intro v₁ v₂ hv; subst hv; intro x₁ x₂ heq
          have heq' := Fin.castLE_injective _ heq
          exact congrArg Subtype.val ((pathIncidence P v₁).equivFin.injective heq')
        exact h1 _ _ hv _ _ hslot
      have hsig : (⟨u₁, i₁⟩ : Σ u : V, Fin (P u).length) = ⟨u₂, i₂⟩ := congrArg Prod.fst hsub
      have hu : u₁ = u₂ := congrArg Sigma.fst hsig
      subst hu
      cases hsig
      exact ⟨rfl, rfl⟩
    slotIn_inj := by
      intro u₁ i₁ u₂ i₂ hv hslot
      dsimp only [slotAt] at hslot
      have hsub : ((⟨u₁, i₁⟩, true) : (Σ u : V, Fin (P u).length) × Bool) = (⟨u₂, i₂⟩, true) := by
        have h1 : ∀ (v₁ v₂ : V) (hv : v₁ = v₂)
            (x₁ : pathIncidence P v₁) (x₂ : pathIncidence P v₂),
            Fin.castLE ((hinc v₁).trans hma) ((pathIncidence P v₁).equivFin x₁) =
            Fin.castLE ((hinc v₂).trans hma) ((pathIncidence P v₂).equivFin x₂) →
            x₁.1 = x₂.1 := by
          intro v₁ v₂ hv; subst hv; intro x₁ x₂ heq
          have heq' := Fin.castLE_injective _ heq
          exact congrArg Subtype.val ((pathIncidence P v₁).equivFin.injective heq')
        exact h1 _ _ hv _ _ hslot
      have hsig : (⟨u₁, i₁⟩ : Σ u : V, Fin (P u).length) = ⟨u₂, i₂⟩ := congrArg Prod.fst hsub
      have hu : u₁ = u₂ := congrArg Sigma.fst hsig
      subst hu
      cases hsig
      exact ⟨rfl, rfl⟩
    slotOut_ne_slotIn := by
      intro u₁ i₁ u₂ i₂ hv hslot
      dsimp only [slotAt] at hslot
      have hsub : ((⟨u₁, i₁⟩, false) : (Σ u : V, Fin (P u).length) × Bool) = (⟨u₂, i₂⟩, true) := by
        have h1 : ∀ (v₁ v₂ : V) (hv : v₁ = v₂)
            (x₁ : pathIncidence P v₁) (x₂ : pathIncidence P v₂),
            Fin.castLE ((hinc v₁).trans hma) ((pathIncidence P v₁).equivFin x₁) =
            Fin.castLE ((hinc v₂).trans hma) ((pathIncidence P v₂).equivFin x₂) →
            x₁.1 = x₂.1 := by
          intro v₁ v₂ hv; subst hv; intro x₁ x₂ heq
          have heq' := Fin.castLE_injective _ heq
          exact congrArg Subtype.val ((pathIncidence P v₁).equivFin.injective heq')
        exact h1 _ _ hv _ _ hslot
      exact Bool.false_ne_true (congrArg Prod.snd hsub) }

theorem TeleRound.ofPaths_perm {a : ℕ} (π : Equiv.Perm V)
    (P : ∀ u : V, G.Walk u (π u)) (hpath : ∀ u : V, (P u).IsPath)
    (m : ℕ) (hm : 1 ≤ m) (hma : m ≤ a)
    (hinc : ∀ v : V, (pathIncidence P v).card ≤ m) :
    (TeleRound.ofPaths π P hpath m hm hma hinc).perm = π := by
  rfl

theorem TeleRound.ofPaths_depth {a : ℕ} (π : Equiv.Perm V)
    (P : ∀ u : V, G.Walk u (π u)) (hpath : ∀ u : V, (P u).IsPath)
    (m : ℕ) (hm : 1 ≤ m) (hma : m ≤ a)
    (hinc : ∀ v : V, (pathIncidence P v).card ≤ m) :
    (TeleRound.ofPaths π P hpath m hm hma hinc).depth = 2 * m - 1 := by
  rfl

/-- Immediate `teleRoutingTime` upper bound from `TeleRound.ofPaths`. -/
theorem teleRoutingTime_le_of_paths {a : ℕ} (π : Equiv.Perm V)
    (P : ∀ u : V, G.Walk u (π u)) (hpath : ∀ u : V, (P u).IsPath)
    (m : ℕ) (hm : 1 ≤ m) (hma : m ≤ a)
    (hinc : ∀ v : V, (pathIncidence P v).card ≤ m) :
    teleRoutingTime G a π ≤ 2 * m - 1 := by
  let R := TeleRound.ofPaths (a := a) π P hpath m hm hma hinc
  have h1 := teleRoutingTime_le_of_implements (TeleProtocol.ofRound R)
    (TeleProtocol.implements_ofRound R)
  rw [TeleProtocol.depth_ofRound, TeleRound.ofPaths_depth] at h1
  rw [TeleRound.ofPaths_perm] at h1
  exact h1

end PathToTeleRound

/-! ### 2. Path Graph `P_N`: `π_diam`, `π_rainbow`, and Worst-Case `O(1)` Advantage -/

section PathExamples

/-- Canonical ascending simple path from `⟨i, _⟩` to `⟨i + k, _⟩` in `pathGraph N`. -/
def pathWalkAsc (N : ℕ) : ∀ (i k : ℕ) (hik : i + k < N),
    (pathGraph N).Walk ⟨i, by omega⟩ ⟨i + k, hik⟩
  | _, 0, _ => Walk.nil
  | i, k + 1, hik =>
    Walk.cons (pathGraph_adj.mpr (Or.inl rfl))
      ((pathWalkAsc N (i + 1) k (by omega)).copy rfl (by ext; simp; omega))

theorem pathWalkAsc_length (N i k : ℕ) (hik : i + k < N) :
    (pathWalkAsc N i k hik).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [pathWalkAsc, Walk.length_cons, Walk.length_copy]
    rw [ih (i + 1) (by omega)]

theorem pathWalkAsc_getVert (N i k : ℕ) (hik : i + k < N) (t : ℕ) (ht : t ≤ k) :
    ((pathWalkAsc N i k hik).getVert t).1 = i + t := by
  induction k generalizing i t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0; rfl
  | succ k ih =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [pathWalkAsc, Walk.getVert_cons_succ, Walk.getVert_copy]
      rw [ih (i + 1) (by omega) t (by omega)]
      omega

theorem pathWalkAsc_isPath (N i k : ℕ) (hik : i + k < N) :
    (pathWalkAsc N i k hik).IsPath := by
  rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
  intro a b hab
  have hlen_s : (pathWalkAsc N i k hik).support.length = k + 1 := by
    rw [Walk.length_support, pathWalkAsc_length]
  have ha : a.1 ≤ k := by have := a.isLt; omega
  have hb : b.1 ≤ k := by have := b.isLt; omega
  dsimp only at hab
  rw [Walk.support_getElem_eq_getVert _ a.2, Walk.support_getElem_eq_getVert _ b.2] at hab
  have h1 := congrArg Fin.val hab
  rw [pathWalkAsc_getVert N i k hik a.1 ha, pathWalkAsc_getVert N i k hik b.1 hb] at h1
  exact Fin.ext (by omega)

/-- Canonical simple path between any two vertices `u, v : Fin N` in `pathGraph N`. -/
def pathWalk (N : ℕ) (u v : Fin N) : (pathGraph N).Walk u v :=
  if h : u.1 ≤ v.1 then
    (pathWalkAsc N u.1 (v.1 - u.1) (by omega)).copy (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  else
    ((pathWalkAsc N v.1 (u.1 - v.1) (by omega)).copy (Fin.ext rfl)
      (Fin.ext (by dsimp; omega))).reverse

theorem pathWalk_length (N : ℕ) (u v : Fin N) : (pathWalk N u v).length = Nat.dist u.1 v.1 := by
  unfold pathWalk
  split_ifs with h
  · rw [Walk.length_copy, pathWalkAsc_length]
    rw [Nat.dist_eq_sub_of_le h]
  · rw [Walk.length_reverse, Walk.length_copy, pathWalkAsc_length]
    rw [Nat.dist_eq_sub_of_le_right (by omega)]

theorem pathWalk_isPath (N : ℕ) (u v : Fin N) : (pathWalk N u v).IsPath := by
  unfold pathWalk
  split_ifs with h
  · rw [Walk.isPath_def, Walk.support_copy]
    exact (pathWalkAsc_isPath N u.1 (v.1 - u.1) (by omega)).support_nodup
  · apply Walk.IsPath.reverse
    rw [Walk.isPath_def, Walk.support_copy]
    exact (pathWalkAsc_isPath N v.1 (u.1 - v.1) (by omega)).support_nodup

theorem pathGraph_dist_eq (N : ℕ) (u v : Fin N) :
    (pathGraph N).dist u v = Nat.dist u.1 v.1 := by
  apply le_antisymm
  · exact (pathGraph N).dist_le (pathWalk N u v) |>.trans_eq (pathWalk_length N u v)
  · have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by have := u.isLt; omega)
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hw]
    clear hw hconn
    induction w with
    | nil => simp
    | @cons x y z hxy rest ih =>
      rw [Walk.length_cons]
      have hstep := pathGraph_adj.mp hxy
      have htri : Nat.dist x.1 z.1 ≤ Nat.dist x.1 y.1 + Nat.dist y.1 z.1 := by
        unfold Nat.dist; omega
      have h1 : Nat.dist x.1 y.1 = 1 := by
        rcases hstep with h | h <;> rw [Nat.dist] <;> omega
      omega

/-- On any connected finite graph, every pairwise distance is bounded by the graph diameter. -/
theorem dist_le_diam_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) : G.dist u v ≤ G.diam := by
  have : Fintype V := Fintype.ofFinite V
  have hed : G.ediam ≠ ⊤ := by
    let D : ℕ := Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2
    have hle : G.ediam ≤ (D : ℕ∞) := by
      rw [SimpleGraph.ediam]
      refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
      rw [← (hconn x y).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2)
        (Finset.mem_univ (x, y)))
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top D) hle
  exact G.dist_le_diam hed

theorem pathGraph_diam_eq {N : ℕ} (hN : 1 ≤ N) : (pathGraph N).diam = N - 1 := by
  have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
  apply le_antisymm
  · have hed : (pathGraph N).ediam ≤ ((N - 1 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.ediam]
      refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
      rw [← (hconn u v).coe_dist_eq_edist]
      refine Nat.cast_le.mpr ?_
      rw [pathGraph_dist_eq]
      have := u.isLt; have := v.isLt; unfold Nat.dist; omega
    exact ENat.toNat_le_of_le_natCast hed
  · have h : (pathGraph N).dist ⟨0, hN⟩ ⟨N - 1, by omega⟩ ≤ (pathGraph N).diam :=
      dist_le_diam_of_connected hconn ⟨0, hN⟩ ⟨N - 1, by omega⟩
    rw [pathGraph_dist_eq] at h
    simpa [Nat.dist] using h

/-- Diameter-length swap permutation `π_diam = (0, N - 1)` on `P_N` (Section 4, `main.tex` L421). -/
def piDiam (N : ℕ) (hN : 1 ≤ N) : Equiv.Perm (Fin N) :=
  Equiv.swap ⟨0, hN⟩ ⟨N - 1, by omega⟩

/-- Any single transposition `(u, v)` on `P_N` can be teleported in depth `≤ 7` using `4 ≤ a`
ancillas. -/
theorem teleRoutingTime_pathGraph_swap_le {N a : ℕ} (ha : 4 ≤ a) (u v : Fin N) :
    teleRoutingTime (pathGraph N) a (Equiv.swap u v) ≤ 7 := by
  let P : ∀ x : Fin N, (pathGraph N).Walk x (Equiv.swap u v x) :=
    fun x ↦ pathWalk N x (Equiv.swap u v x)
  refine teleRoutingTime_le_of_paths (Equiv.swap u v) P (fun x ↦ pathWalk_isPath N x _) 4
    (by omega) ha ?_
  intro w
  refine card_pathIncidence_le_two_mul P (fun x ↦ pathWalk_isPath N x _) w 2 ?_
  have hsub :
      (Finset.univ.filter fun x : Fin N ↦ 0 < (P x).length ∧ w ∈ (P x).support) ⊆ {u, v} := by
    intro x hx
    have hpos := (Finset.mem_filter.mp hx).2.1
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hfix : Equiv.swap u v x = x := Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2
    have hlen : (P x).length = 0 := by simp [P, pathWalk_length, hfix]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- Section 4 (`main.tex` L431–433): swap lower bound, constant-depth teleportation, and `Ω(N)`
advantage for `π_diam` on `P_N`. -/
theorem swapRoutingTime_piDiam_ge {N : ℕ} (hN : 1 ≤ N) (a : ℕ) :
    N - 1 ≤ swapRoutingTime (pathGraph N) a (piDiam N hN) := by
  have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
  have h := dist_le_swapRoutingTime hconn a (piDiam N hN) ⟨0, hN⟩
  have hpi : piDiam N hN ⟨0, hN⟩ = ⟨N - 1, by omega⟩ := by simp [piDiam]
  rw [hpi, pathGraph_dist_eq] at h
  simpa [Nat.dist] using h

theorem teleRoutingTime_piDiam_le {N a : ℕ} (hN : 1 ≤ N) (ha : 4 ≤ a) :
    teleRoutingTime (pathGraph N) a (piDiam N hN) ≤ 7 :=
  teleRoutingTime_pathGraph_swap_le ha _ _

theorem teleAdvantagePerm_piDiam_ge {N a : ℕ} (hN : 2 ≤ N) (ha : 4 ≤ a) :
    ((N - 1 : ℕ) : ℝ) / 7 ≤ teleAdvantagePerm (pathGraph N) a (piDiam N (by omega)) := by
  rw [teleAdvantagePerm_eq]
  have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
  have htele_pos : 1 ≤ teleRoutingTime (pathGraph N) a (piDiam N (by omega)) := by
    have hlo : 1 ≤ loccRoutingTime (pathGraph N) a (piDiam N (by omega)) := by
      have hsc := single_cut_locc_lower_bound hconn a (piDiam N (by omega)) {⟨0, by omega⟩}
      have hcross : (({⟨0, by omega⟩} : Finset (Fin N)).filter fun v ↦
          piDiam N (by omega) v ∉ ({⟨0, by omega⟩} : Finset (Fin N))).card = 1 := by
        simp only [Finset.filter_singleton, Finset.mem_singleton, piDiam, Equiv.swap_apply_left,
          Fin.mk.injEq]
        have h0n : N - 1 ≠ 0 := by omega
        simp [h0n]
      rw [hcross] at hsc
      by_contra h0
      have hlocc0 : loccRoutingTime (pathGraph N) a (piDiam N (by omega)) = 0 := by omega
      rw [hlocc0, zero_mul] at hsc; omega
    exact hlo.trans (loccRoutingTime_le_teleRoutingTime hconn a _)
  have htele_le : (teleRoutingTime (pathGraph N) a (piDiam N (by omega)) : ℝ) ≤ 7 := by
    exact_mod_cast teleRoutingTime_piDiam_le (by omega) ha
  have hswap_ge :
      ((N - 1 : ℕ) : ℝ) ≤ (swapRoutingTime (pathGraph N) a (piDiam N (by omega)) : ℝ) := by
    exact_mod_cast swapRoutingTime_piDiam_ge (by omega) a
  have hposR : (0 : ℝ) < (teleRoutingTime (pathGraph N) a (piDiam N (by omega)) : ℝ) := by
    exact_mod_cast htele_pos
  calc ((N - 1 : ℕ) : ℝ) / 7
      ≤ (swapRoutingTime (pathGraph N) a (piDiam N (by omega)) : ℝ) / 7 := by gcongr
    _ ≤ (swapRoutingTime (pathGraph N) a (piDiam N (by omega)) : ℝ) /
        (teleRoutingTime (pathGraph N) a (piDiam N (by omega)) : ℝ) := by gcongr

/-- Rainbow permutation `π_rainbow` swapping the `m` nested pairs `(i, N - 1 - i)` for `i < m`
(`2 * m ≤ N`; Section 4, `main.tex` L436–441). -/
def piRainbow (N m : ℕ) (hm : 2 * m ≤ N) : Equiv.Perm (Fin N) where
  toFun x :=
    if h1 : x.1 < m then ⟨N - 1 - x.1, by omega⟩
    else if h2 : N - m ≤ x.1 then ⟨N - 1 - x.1, by omega⟩
    else x
  invFun x :=
    if h1 : x.1 < m then ⟨N - 1 - x.1, by omega⟩
    else if h2 : N - m ≤ x.1 then ⟨N - 1 - x.1, by omega⟩
    else x
  left_inv x := by
    have := x.isLt
    dsimp only
    split_ifs <;> ext <;> dsimp only at * <;> omega
  right_inv x := by
    have := x.isLt
    dsimp only
    split_ifs <;> ext <;> dsimp only at * <;> omega

theorem piRainbow_zero {N m : ℕ} (hm : 2 * m ≤ N) (hm1 : 1 ≤ m) :
    piRainbow N m hm ⟨0, by omega⟩ = ⟨N - 1, by omega⟩ := by
  have h0 : 0 < m := by omega
  simp [piRainbow, h0]

theorem swapRoutingTime_piRainbow_ge {N m : ℕ} (hm : 2 * m ≤ N) (hm1 : 1 ≤ m) (a : ℕ) :
    N - 1 ≤ swapRoutingTime (pathGraph N) a (piRainbow N m hm) := by
  have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
  have h := dist_le_swapRoutingTime hconn a (piRainbow N m hm) ⟨0, by omega⟩
  rw [piRainbow_zero hm hm1, pathGraph_dist_eq] at h
  simpa [Nat.dist] using h

theorem teleRoutingTime_piRainbow_le {N m a : ℕ} (hm : 2 * m ≤ N) (ha : 4 ≤ a) :
    teleRoutingTime (pathGraph N) a (piRainbow N m hm) ≤ 7 * m := by
  induction m with
  | zero =>
    have h1 : piRainbow N 0 hm = Equiv.refl _ := by
      ext x
      have hx := x.isLt
      dsimp only [piRainbow, Equiv.coe_fn_mk, Equiv.refl_apply]
      split_ifs <;> omega
    rw [h1]
    exact (teleRoutingTime_le_of_implements ([] : TeleProtocol (pathGraph N) a)
      ((TeleProtocol.implements_iff _ _).mpr TeleProtocol.perm_nil)).trans (by simp)
  | succ m ih =>
    have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
    have hdecomp : piRainbow N (m + 1) hm =
        (piRainbow N m (by omega)).trans (Equiv.swap ⟨m, by omega⟩ ⟨N - 1 - m, by omega⟩) := by
      ext x
      have hx := x.isLt
      have hm_lt : m < N := by omega
      have hnm_lt : N - 1 - m < N := by omega
      change (piRainbow N (m + 1) hm x).1 =
        (Equiv.swap (⟨m, hm_lt⟩ : Fin N) ⟨N - 1 - m, hnm_lt⟩
          (piRainbow N m (by omega) x)).1
      dsimp only [piRainbow, Equiv.coe_fn_mk]
      split_ifs with h1 h2 h3 h4 h5 h6
      · have hne1 : (⟨N - 1 - x.1, by omega⟩ : Fin N) ≠ ⟨m, hm_lt⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨N - 1 - x.1, by omega⟩ : Fin N) ≠ ⟨N - 1 - m, hnm_lt⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · exfalso; omega
      · have hxm : x = ⟨m, hm_lt⟩ := Fin.ext (by dsimp; omega)
        have hsw : Equiv.swap (⟨m, hm_lt⟩ : Fin N) ⟨N - 1 - m, hnm_lt⟩ x =
            ⟨N - 1 - m, hnm_lt⟩ := by rw [hxm, Equiv.swap_apply_left]
        rw [hsw]; dsimp; omega
      · exfalso; omega
      · have hne1 : (⟨N - 1 - x.1, by omega⟩ : Fin N) ≠ ⟨m, hm_lt⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨N - 1 - x.1, by omega⟩ : Fin N) ≠ ⟨N - 1 - m, hnm_lt⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · have hxnm : x = ⟨N - 1 - m, hnm_lt⟩ := Fin.ext (by dsimp; omega)
        have hsw : Equiv.swap (⟨m, hm_lt⟩ : Fin N) ⟨N - 1 - m, hnm_lt⟩ x =
            ⟨m, hm_lt⟩ := by rw [hxnm, Equiv.swap_apply_right]
        rw [hsw]; dsimp; omega
      · exfalso; omega
      · exfalso; omega
      · have hne1 : x ≠ ⟨m, hm_lt⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : x ≠ ⟨N - 1 - m, hnm_lt⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [hdecomp]
    have hcomp := teleRoutingTime_le_of_comp hconn a (piRainbow N m (by omega))
      (Equiv.swap ⟨m, by omega⟩ ⟨N - 1 - m, by omega⟩)
    have hih := ih (by omega)
    have hsw := teleRoutingTime_pathGraph_swap_le (N := N) ha ⟨m, by omega⟩ ⟨N - 1 - m, by omega⟩
    omega

theorem teleAdvantagePerm_piRainbow_ge {N m a : ℕ} (hm : 2 * m ≤ N) (hm1 : 1 ≤ m) (ha : 4 ≤ a) :
    ((N - 1 : ℕ) : ℝ) / (7 * m : ℝ) ≤ teleAdvantagePerm (pathGraph N) a (piRainbow N m hm) := by
  rw [teleAdvantagePerm_eq]
  have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
  have htele_pos : 1 ≤ teleRoutingTime (pathGraph N) a (piRainbow N m hm) := by
    have hsc := single_cut_locc_lower_bound hconn a (piRainbow N m hm) {⟨0, by omega⟩}
    have hcross : (({⟨0, by omega⟩} : Finset (Fin N)).filter fun v ↦
        piRainbow N m hm v ∉ ({⟨0, by omega⟩} : Finset (Fin N))).card = 1 := by
      simp only [Finset.filter_singleton, Finset.mem_singleton, piRainbow_zero hm hm1,
        Fin.mk.injEq]
      have h0n : N - 1 ≠ 0 := by omega
      simp [h0n]
    rw [hcross] at hsc
    have hlo : 1 ≤ loccRoutingTime (pathGraph N) a (piRainbow N m hm) := by
      by_contra h0
      have h0' : loccRoutingTime (pathGraph N) a (piRainbow N m hm) = 0 := by omega
      rw [h0', zero_mul] at hsc; omega
    exact hlo.trans (loccRoutingTime_le_teleRoutingTime hconn a _)
  have htele_le : (teleRoutingTime (pathGraph N) a (piRainbow N m hm) : ℝ) ≤ 7 * m := by
    exact_mod_cast teleRoutingTime_piRainbow_le hm ha
  have hswap_ge : ((N - 1 : ℕ) : ℝ) ≤ (swapRoutingTime (pathGraph N) a (piRainbow N m hm) : ℝ) := by
    exact_mod_cast swapRoutingTime_piRainbow_ge hm hm1 a
  have hposR : (0 : ℝ) < (teleRoutingTime (pathGraph N) a (piRainbow N m hm) : ℝ) := by
    exact_mod_cast htele_pos
  have h7m_pos : (0 : ℝ) < (7 * m : ℝ) := by positivity
  calc ((N - 1 : ℕ) : ℝ) / (7 * m : ℝ)
      ≤ (swapRoutingTime (pathGraph N) a (piRainbow N m hm) : ℝ) / (7 * m : ℝ) := by gcongr
    _ ≤ (swapRoutingTime (pathGraph N) a (piRainbow N m hm) : ℝ) /
        (teleRoutingTime (pathGraph N) a (piRainbow N m hm) : ℝ) := by gcongr

/-- Full reflection on `P_N`: `i ↦ N - 1 - i` (Section 5, `main.tex` L491–494). -/
def piPathRefl (N : ℕ) : Equiv.Perm (Fin N) :=
  piRainbow N (N / 2) (by omega)

/-- Section 5 (`main.tex` L491–494): full reflection on `P_N` requires `N / 2` depth even under
adaptive LOCC routing. -/
theorem loccRoutingTime_piPathRefl_ge (N a : ℕ) (hN : 2 ≤ N) :
    N / 2 ≤ loccRoutingTime (pathGraph N) a (piPathRefl N) := by
  have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
  let X : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < N / 2
  have hsc := single_cut_locc_lower_bound hconn a (piPathRefl N) X
  have hbd_sub : vertexBoundary (pathGraph N) X ⊆ {⟨N / 2, by omega⟩} := by
    intro v hv
    rw [mem_vertexBoundary_iff] at hv
    rcases hv with ⟨hvX, u, huX, hadj⟩
    have hu_lt : u.1 < N / 2 := (Finset.mem_filter.mp huX).2
    have hv_ge : N / 2 ≤ v.1 := by
      by_contra hlt
      exact hvX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hstep := pathGraph_adj.mp hadj
    exact Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega))
  have hbd_le : (vertexBoundary (pathGraph N) X).card ≤ 1 :=
    (Finset.card_le_card hbd_sub).trans (by simp)
  have hX_card : X.card = N / 2 := by
    have hbij : X = (Finset.range (N / 2)).attach.image fun k ↦
        (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin N) := by
      ext v
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hv; exact ⟨v.1, Finset.mem_range.mpr hv, Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Subtype.ext (congrArg Fin.val h)
  have hcross : X.filter (fun v ↦ piPathRefl N v ∉ X) = X := by
    rw [Finset.filter_eq_self]
    intro v hv hmem
    have hv_lt : v.1 < N / 2 := (Finset.mem_filter.mp hv).2
    have hpi_lt : (piPathRefl N v).1 < N / 2 := (Finset.mem_filter.mp hmem).2
    simp only [piPathRefl, piRainbow, Equiv.coe_fn_mk, hv_lt, ↓reduceDIte] at hpi_lt
    omega
  rw [hcross, hX_card] at hsc
  calc N / 2
      ≤ loccRoutingTime (pathGraph N) a (piPathRefl N) *
          (vertexBoundary (pathGraph N) X).card := hsc
    _ ≤ loccRoutingTime (pathGraph N) a (piPathRefl N) * 1 := Nat.mul_le_mul_left _ hbd_le
    _ = loccRoutingTime (pathGraph N) a (piPathRefl N) := mul_one _

/-- Section 5 (`main.tex` L498–499): worst-case teleportation advantage on `P_N` is `O(1)`. -/
theorem teleAdvantage_pathGraph_le {N a : ℕ} (hN : 2 ≤ N) (ha : 3 ≤ a) :
    teleAdvantage (pathGraph N) a ≤ 48 := by
  rw [teleAdvantage_eq]
  have hconn : (pathGraph N).Connected := connected_pathGraph.mpr (by omega)
  have hswap : worstSwapRoutingTime (pathGraph N) a ≤ 16 * N := by
    simpa using worstSwapRoutingTime_le_mul_card hconn ha
  have htele : N / 2 ≤ worstTeleRoutingTime (pathGraph N) a :=
    (loccRoutingTime_piPathRefl_ge N a hN).trans
      ((loccRoutingTime_le_teleRoutingTime hconn a _).trans (teleRoutingTime_le_worst a _))
  have htele_pos : (0 : ℝ) < (worstTeleRoutingTime (pathGraph N) a : ℝ) := by
    exact_mod_cast (by omega : 0 < worstTeleRoutingTime (pathGraph N) a)
  rw [div_le_iff₀ htele_pos]
  have hN_le : N ≤ 3 * (N / 2) := by omega
  have h1 : worstSwapRoutingTime (pathGraph N) a ≤ 48 * worstTeleRoutingTime (pathGraph N) a := by
    omega
  exact_mod_cast h1

end PathExamples


/-! ### 4. Exponential Ladder `L(n)` and Proposition 5.1 -/

section ExponentialLadder

/-- Layer index `Nat.log 2 (u + 1) ∈ {0, ..., n - 1}` of a vertex `u` in `L(n)`. -/
def ladderLayer {n : ℕ} (u : Fin (2 ^ n - 1)) : ℕ :=
  Nat.log 2 (u.1 + 1)

theorem ladderLayer_lt {n : ℕ} (u : Fin (2 ^ n - 1)) : ladderLayer u < n := by
  have hu : u.1 < 2 ^ n - 1 := u.isLt
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  exact Nat.log_lt_of_lt_pow (by omega) (by omega)

theorem pow_ladderLayer_le {n : ℕ} (u : Fin (2 ^ n - 1)) :
    2 ^ ladderLayer u ≤ u.1 + 1 :=
  Nat.pow_log_le_self 2 (by omega)

theorem lt_pow_succ_ladderLayer {n : ℕ} (u : Fin (2 ^ n - 1)) :
    u.1 + 1 < 2 ^ (ladderLayer u + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) (u.1 + 1)

/-- The `i`-th canonical descendant `r(u, i)` of `u` in `L(n)`, with 1-based binary address
`(1 0^{i-1} b(u))`, i.e., `2^(ladderLayer u + i) + (u.1 + 1)` for `i ≥ 1` (`main.tex` L580–581). -/
def ladderR {n : ℕ} (u : Fin (2 ^ n - 1)) : ∀ (i : ℕ), ladderLayer u + i < n → Fin (2 ^ n - 1)
  | 0, _ => u
  | i + 1, hi =>
    ⟨2 ^ (ladderLayer u + (i + 1)) + u.1, by
      have hlt := lt_pow_succ_ladderLayer u
      have hpow1 : 2 ^ (ladderLayer u + 1) ≤ 2 ^ (ladderLayer u + (i + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow2 : 2 ^ (ladderLayer u + (i + 1) + 1) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 2 ^ (ladderLayer u + (i + 1) + 1) = 2 * 2 ^ (ladderLayer u + (i + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega⟩

theorem ladderLayer_ladderR {n : ℕ} (u : Fin (2 ^ n - 1)) (i : ℕ) (hi : ladderLayer u + i < n) :
    ladderLayer (ladderR u i hi) = ladderLayer u + i := by
  cases i with
  | zero => simp [ladderR]
  | succ i =>
    unfold ladderLayer ladderR
    dsimp only
    have hlt := lt_pow_succ_ladderLayer u
    have hpow1 : 2 ^ (ladderLayer u + 1) ≤ 2 ^ (ladderLayer u + (i + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 2 ^ (ladderLayer u + (i + 1) + 1) = 2 * 2 ^ (ladderLayer u + (i + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    dsimp only [ladderLayer] at hlt hpow1 hmul ⊢
    omega

/-- Stripping the leading bit of `r(u, i)` (`i ≥ 1`) uniquely recovers `u`! -/
theorem ladderR_strip_eq {n : ℕ} (u : Fin (2 ^ n - 1)) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : ladderLayer u + i < n) :
    ((ladderR u i hi).1 + 1) - 2 ^ ladderLayer (ladderR u i hi) = u.1 + 1 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [ladderLayer_ladderR]
    simp only [ladderR]
    omega

/-- Canonical ascending walk from `ladderR u k` to `v` when `ladderLayer u < ladderLayer v`. -/
def ladderWalkStep {n : ℕ} (u v : Fin (2 ^ n - 1)) (huv : ladderLayer u < ladderLayer v) :
    ∀ (k : ℕ) (_ : k < ladderLayer v - ladderLayer u),
      (ladderGraph n).Walk (ladderR u k (by have := ladderLayer_lt v; omega)) v := fun k hk ↦
  if hlast : k + 1 = ladderLayer v - ladderLayer u then
    have hadj : (ladderGraph n).Adj (ladderR u k (by have := ladderLayer_lt v; omega)) v := by
      rw [ladderGraph_adj_iff]
      have hl := ladderLayer_ladderR u k (by have := ladderLayer_lt v; omega)
      refine ⟨fun heq ↦ ?_, ?_⟩
      · have := congrArg ladderLayer heq; rw [hl] at this; omega
      · change Nat.dist (ladderLayer _) (ladderLayer v) ≤ 1
        rw [hl, Nat.dist]; omega
    Walk.cons hadj Walk.nil
  else
    have hnext_lt : k + 1 < ladderLayer v - ladderLayer u := by omega
    have hadj : (ladderGraph n).Adj (ladderR u k (by have := ladderLayer_lt v; omega))
        (ladderR u (k + 1) (by have := ladderLayer_lt v; omega)) := by
      rw [ladderGraph_adj_iff]
      have hl1 := ladderLayer_ladderR u k (by have := ladderLayer_lt v; omega)
      have hl2 := ladderLayer_ladderR u (k + 1) (by have := ladderLayer_lt v; omega)
      refine ⟨fun heq ↦ ?_, ?_⟩
      · have := congrArg ladderLayer heq; rw [hl1, hl2] at this; omega
      · change Nat.dist (ladderLayer _) (ladderLayer _) ≤ 1
        rw [hl1, hl2, Nat.dist]; omega
    Walk.cons hadj (ladderWalkStep u v huv (k + 1) hnext_lt)
termination_by k _ => ladderLayer v - ladderLayer u - k

theorem ladderWalkStep_length {n : ℕ} (u v : Fin (2 ^ n - 1)) (huv : ladderLayer u < ladderLayer v)
    (k : ℕ) (hk : k < ladderLayer v - ladderLayer u) :
    (ladderWalkStep u v huv k hk).length = ladderLayer v - ladderLayer u - k := by
  unfold ladderWalkStep
  split_ifs with hlast
  · simp; omega
  · rw [Walk.length_cons, ladderWalkStep_length u v huv (k + 1) (by omega)]
    omega
termination_by ladderLayer v - ladderLayer u - k

theorem ladderWalkStep_getVert {n : ℕ} (u v : Fin (2 ^ n - 1)) (huv : ladderLayer u < ladderLayer v)
    (k : ℕ) (hk : k < ladderLayer v - ladderLayer u) (j : ℕ)
    (hj : j < ladderLayer v - ladderLayer u - k) :
    (ladderWalkStep u v huv k hk).getVert j =
      ladderR u (k + j) (by have := ladderLayer_lt v; omega) := by
  unfold ladderWalkStep
  split_ifs with hlast
  · have hj0 : j = 0 := by omega
    subst hj0; simp
  · cases j with
    | zero => simp
    | succ j =>
      rw [Walk.getVert_cons_succ, ladderWalkStep_getVert u v huv (k + 1) (by omega) j (by omega)]
      congr 1; omega
termination_by ladderLayer v - ladderLayer u - k

/-- Canonical ascending path `P(u, v)` in `L(n)` when `ladderLayer u < ladderLayer v`. -/
def ladderWalkAsc {n : ℕ} (u v : Fin (2 ^ n - 1)) (huv : ladderLayer u < ladderLayer v) :
    (ladderGraph n).Walk u v :=
  ladderWalkStep u v huv 0 (by omega)

theorem ladderWalkAsc_length {n : ℕ} (u v : Fin (2 ^ n - 1)) (huv : ladderLayer u < ladderLayer v) :
    (ladderWalkAsc u v huv).length = ladderLayer v - ladderLayer u :=
  (ladderWalkStep_length u v huv 0 (by omega)).trans (Nat.sub_zero _)

theorem ladderWalkAsc_getVert_lt {n : ℕ} (u v : Fin (2 ^ n - 1))
    (huv : ladderLayer u < ladderLayer v) (j : ℕ) (hj : j < ladderLayer v - ladderLayer u) :
    (ladderWalkAsc u v huv).getVert j = ladderR u j (by have := ladderLayer_lt v; omega) := by
  unfold ladderWalkAsc
  exact (ladderWalkStep_getVert u v huv 0 (by omega) j (by omega)).trans (by congr 1; omega)

theorem ladderWalkAsc_isPath {n : ℕ} (u v : Fin (2 ^ n - 1)) (huv : ladderLayer u < ladderLayer v) :
    (ladderWalkAsc u v huv).IsPath := by
  rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
  intro a b hab
  have hlen := ladderWalkAsc_length u v huv
  have hlen_s : (ladderWalkAsc u v huv).support.length = ladderLayer v - ladderLayer u + 1 := by
    rw [Walk.length_support, hlen]
  have ha : a.1 ≤ ladderLayer v - ladderLayer u := by have := a.isLt; omega
  have hb : b.1 ≤ ladderLayer v - ladderLayer u := by have := b.isLt; omega
  dsimp only at hab
  rw [Walk.support_getElem_eq_getVert _ a.2, Walk.support_getElem_eq_getVert _ b.2] at hab
  have hlayer : ∀ t ≤ ladderLayer v - ladderLayer u,
      ladderLayer ((ladderWalkAsc u v huv).getVert t) = ladderLayer u + t := by
    intro t ht
    by_cases hlt : t < ladderLayer v - ladderLayer u
    · rw [ladderWalkAsc_getVert_lt u v huv t hlt, ladderLayer_ladderR]
    · have hteq : t = (ladderWalkAsc u v huv).length := by omega
      rw [hteq, Walk.getVert_length]; omega
  have h1 := congrArg ladderLayer hab
  rw [hlayer a.1 ha, hlayer b.1 hb] at h1
  exact Fin.ext (by omega)

/-- Canonical simple path `P(u, v)` between any two vertices `u, v` of `L(n)`
(`main.tex` L583–590). -/
def ladderPath {n : ℕ} (u v : Fin (2 ^ n - 1)) : (ladderGraph n).Walk u v :=
  if hEq : u = v then
    Walk.nil.copy rfl hEq
  else if hlt : ladderLayer u < ladderLayer v then
    ladderWalkAsc u v hlt
  else if hgt : ladderLayer v < ladderLayer u then
    (ladderWalkAsc v u hgt).reverse
  else
    Walk.cons (ladderGraph_adj_iff n u v |>.mpr ⟨hEq, by
      change Nat.dist (ladderLayer u) (ladderLayer v) ≤ 1
      have : ladderLayer u = ladderLayer v := by omega
      rw [this, Nat.dist_self]; exact Nat.zero_le 1⟩) Walk.nil

theorem ladderPath_isPath {n : ℕ} (u v : Fin (2 ^ n - 1)) : (ladderPath u v).IsPath := by
  unfold ladderPath
  split_ifs with hEq hlt hgt
  · rw [Walk.isPath_def, Walk.support_copy]; exact Walk.IsPath.nil.support_nodup
  · exact ladderWalkAsc_isPath u v hlt
  · exact (ladderWalkAsc_isPath v u hgt).reverse
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hEq])

/-- Key structural property of `ladderPath`: every strictly interior vertex `w ∉ {u, v}` satisfies
`(w.1 + 1) - 2^(ladderLayer w) ∈ {u.1 + 1, v.1 + 1}` (determining the shallower endpoint uniquely!).
-/
theorem ladderPath_interior_strip {n : ℕ} (u v w : Fin (2 ^ n - 1))
    (hmem : w ∈ (ladderPath u v).support) (hwu : w ≠ u) (hwv : w ≠ v) :
    ((w.1 + 1) - 2 ^ ladderLayer w = u.1 + 1) ∨
    ((w.1 + 1) - 2 ^ ladderLayer w = v.1 + 1) := by
  unfold ladderPath at hmem
  split_ifs at hmem with hEq hlt hgt
  · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hmem
    exact (hwu hmem).elim
  · rcases Walk.mem_support_iff_exists_getVert.mp hmem with ⟨j, hj_eq, hj_le⟩
    have hj0 : 0 < j := by
      by_contra h0; have hjz : j = 0 := by omega
      subst hjz; rw [Walk.getVert_zero] at hj_eq; exact hwu hj_eq.symm
    have hjlt : j < ladderLayer v - ladderLayer u := by
      rw [ladderWalkAsc_length] at hj_le
      by_contra hge
      have hjeq : j = (ladderWalkAsc u v hlt).length := by
        rw [ladderWalkAsc_length]; omega
      rw [hjeq, Walk.getVert_length] at hj_eq
      exact hwv hj_eq.symm
    rw [ladderWalkAsc_getVert_lt u v hlt j hjlt] at hj_eq
    rw [← hj_eq]
    exact Or.inl (ladderR_strip_eq u j hj0 _)
  · rw [Walk.support_reverse, List.mem_reverse] at hmem
    rcases Walk.mem_support_iff_exists_getVert.mp hmem with ⟨j, hj_eq, hj_le⟩
    have hj0 : 0 < j := by
      by_contra h0; have hjz : j = 0 := by omega
      subst hjz; rw [Walk.getVert_zero] at hj_eq; exact hwv hj_eq.symm
    have hjlt : j < ladderLayer u - ladderLayer v := by
      rw [ladderWalkAsc_length] at hj_le
      by_contra hge
      have hjeq : j = (ladderWalkAsc v u hgt).length := by
        rw [ladderWalkAsc_length]; omega
      rw [hjeq, Walk.getVert_length] at hj_eq
      exact hwu hj_eq.symm
    rw [ladderWalkAsc_getVert_lt v u hgt j hjlt] at hj_eq
    rw [← hj_eq]
    exact Or.inr (ladderR_strip_eq v j hj0 _)
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with rfl | rfl
    · exact (hwu rfl).elim
    · exact (hwv rfl).elim

theorem ladderGraph_connected {n : ℕ} (hn : 1 ≤ n) : (ladderGraph n).Connected := by
  have hpow : 1 ≤ 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have : Nonempty (Fin (2 ^ n - 1)) := ⟨⟨0, hpow⟩⟩
  exact ⟨fun u v ↦ ⟨ladderPath u v⟩⟩

theorem ladderGraph_diam_eq {n : ℕ} (hn : 1 ≤ n) : (ladderGraph n).diam = n - 1 := by
  have hconn := ladderGraph_connected hn
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  apply le_antisymm
  · have hed : (ladderGraph n).ediam ≤ ((n - 1 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.ediam]
      refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
      rw [← (hconn u v).coe_dist_eq_edist]
      refine Nat.cast_le.mpr ?_
      have hle := (ladderGraph n).dist_le (ladderPath u v)
      have hlen : (ladderPath u v).length ≤ n - 1 := by
        unfold ladderPath
        split_ifs with hEq hlt hgt
        · simp
        · rw [ladderWalkAsc_length]; have := ladderLayer_lt v; omega
        · rw [Walk.length_reverse, ladderWalkAsc_length]; have := ladderLayer_lt u; omega
        · have : 1 ≤ n - 1 ∨ n = 1 := by omega
          rcases this with h | rfl
          · simp; omega
          · exfalso; apply hEq
            have hu := u.isLt; have hv := v.isLt; ext; omega
      exact hle.trans hlen
    exact ENat.toNat_le_of_le_natCast hed
  · -- Distance from `⟨0, _⟩` (layer 0) to `⟨2^(n - 1) - 1, _⟩` (layer `n - 1`) is `≥ n - 1`
    have htop_lt : 2 ^ (n - 1) - 1 < 2 ^ n - 1 := by
      have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by norm_num)
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    let u₀ : Fin (2 ^ n - 1) := ⟨0, by omega⟩
    let v₀ : Fin (2 ^ n - 1) := ⟨2 ^ (n - 1) - 1, htop_lt⟩
    have hlu : ladderLayer u₀ = 0 := by simp [ladderLayer, u₀]
    have hlv : ladderLayer v₀ = n - 1 := by
      have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by norm_num)
      have hadd : (2 ^ (n - 1) - 1) + 1 = 2 ^ (n - 1) := by omega
      simp [ladderLayer, v₀, hadd]
    have hdist_ge : n - 1 ≤ (ladderGraph n).dist u₀ v₀ := by
      obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u₀ v₀
      rw [← hw]
      have hgen : ∀ {x y : Fin (2 ^ n - 1)} (p : (ladderGraph n).Walk x y),
          Nat.dist (ladderLayer x) (ladderLayer y) ≤ p.length := by
        intro x y p
        induction p with
        | nil => simp
        | @cons a b c hab rest ih =>
          rw [Walk.length_cons]
          have h1 : Nat.dist (ladderLayer a) (ladderLayer b) ≤ 1 :=
            (ladderGraph_adj_iff n a b).mp hab |>.2
          have htri : Nat.dist (ladderLayer a) (ladderLayer c) ≤
              Nat.dist (ladderLayer a) (ladderLayer b) +
                Nat.dist (ladderLayer b) (ladderLayer c) := by
            unfold Nat.dist; omega
          omega
      have hg := hgen w
      rw [hlu, hlv, Nat.dist] at hg
      omega
    exact hdist_ge.trans (dist_le_diam_of_connected hconn u₀ v₀)

/-- **Proposition 5.1 (`main.tex` L568–598)**: On the exponential ladder `L(n)` with `6 ≤ a`
ancillas per vertex, every permutation is routed in teleportation depth at most `11` (`O(1)`). -/
theorem worstTeleRoutingTime_ladderGraph_le (n : ℕ) {a : ℕ} (ha : 6 ≤ a) :
    worstTeleRoutingTime (ladderGraph n) a ≤ 11 := by
  apply worstTeleRoutingTime_le
  intro π
  let P : ∀ u : Fin (2 ^ n - 1), (ladderGraph n).Walk u (π u) := fun u ↦ ladderPath u (π u)
  refine teleRoutingTime_le_of_paths π P (fun u ↦ ladderPath_isPath u (π u)) 6 (by omega) ha ?_
  intro v
  -- Project `pathIncidence P v` injectively into a set of at most `6` pairs `(u, b)`!
  let s : ℕ := (v.1 + 1) - 2 ^ ladderLayer v
  let B_end : Finset (Fin (2 ^ n - 1) × Bool) := {(v, false), (π.symm v, true)}
  let B_int : Finset (Fin (2 ^ n - 1) × Bool) :=
    if h : 1 ≤ s ∧ s - 1 < 2 ^ n - 1 then
      let u₀ : Fin (2 ^ n - 1) := ⟨s - 1, h.2⟩
      {(u₀, false), (u₀, true), (π.symm u₀, false), (π.symm u₀, true)}
    else ∅
  have hmaps : Set.MapsTo
      (fun e : (Σ u : Fin (2 ^ n - 1), Fin (P u).length) × Bool ↦ (e.1.1, e.2))
      (pathIncidence P v : Set _) ((B_end ∪ B_int : Finset _) : Set _) := by
    rintro ⟨⟨u, i⟩, b⟩ he
    have hm := (mem_pathIncidence_iff P v _).mp he
    have hmem_v : v ∈ (P u).support := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact hm ▸ Walk.getVert_mem_support (P u) i.1
      · simp only [↓reduceIte] at hm
        exact hm ▸ Walk.getVert_mem_support (P u) (i.1 + 1)
    by_cases hvu : v = u
    · subst hvu
      have hbf : b = false := by
        cases b with
        | false => rfl
        | true =>
          simp only [↓reduceIte] at hm
          have h0 : (P v).getVert 0 = v := Walk.getVert_zero (P v)
          have hinj : i.1 + 1 = 0 :=
            (ladderPath_isPath v (π v)).getVert_injOn (Nat.succ_le_of_lt i.isLt) (Nat.zero_le _)
              (hm.trans h0.symm)
          omega
      subst hbf
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · by_cases hvpi : v = π u
      · have hu_eq : u = π.symm v := by rw [hvpi, Equiv.symm_apply_apply]
        have hbt : b = true := by
          cases b with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hm
            have hlast : (P u).getVert (P u).length = v := by
              rw [Walk.getVert_length, ← hvpi]
            have hinj : i.1 = (P u).length :=
              (ladderPath_isPath u (π u)).getVert_injOn (Nat.le_of_lt i.isLt)
                (show (P u).length ≤ (ladderPath u (π u)).length from le_rfl)
                (hm.trans hlast.symm)
            have := i.isLt
            omega
        subst hbt; subst hu_eq
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hstrip := ladderPath_interior_strip u (π u) v hmem_v hvu hvpi
        have hs_cond : 1 ≤ s ∧ s - 1 < 2 ^ n - 1 := by
          rcases hstrip with hs1 | hs2
          · exact ⟨by dsimp [s]; omega, by have := u.isLt; dsimp [s]; omega⟩
          · exact ⟨by dsimp [s]; omega, by have := (π u).isLt; dsimp [s]; omega⟩
        refine Finset.mem_union_right _ ?_
        simp only [B_int, hs_cond]
        rcases hstrip with hs1 | hs2
        · have hu_eq : u = ⟨s - 1, hs_cond.2⟩ := Fin.ext (by dsimp [s]; omega)
          rw [hu_eq]
          cases b <;> simp
        · have hpi_eq : π u = ⟨s - 1, hs_cond.2⟩ := Fin.ext (by dsimp [s]; omega)
          have hu_eq : u = π.symm ⟨s - 1, hs_cond.2⟩ := by rw [← hpi_eq, Equiv.symm_apply_apply]
          rw [hu_eq]
          cases b <;> simp
  have hle := Finset.card_le_card_of_injOn _ hmaps
    (pathIncidence_proj_injOn P (fun u ↦ ladderPath_isPath u (π u)) v)
  have hBend : B_end.card ≤ 2 := Finset.card_le_two
  have hBint : B_int.card ≤ 4 := by
    dsimp only [B_int]
    split_ifs with h
    · let u₀ : Fin (2 ^ n - 1) := ⟨s - 1, h.2⟩
      change ({(u₀, false), (u₀, true), (π.symm u₀, false), (π.symm u₀, true)} :
        Finset (Fin (2 ^ n - 1) × Bool)).card ≤ 4
      have h1 := Finset.card_insert_le (u₀, false)
        {(u₀, true), (π.symm u₀, false), (π.symm u₀, true)}
      have h2 := Finset.card_insert_le (u₀, true) {(π.symm u₀, false), (π.symm u₀, true)}
      have h3 := Finset.card_le_two (a := (π.symm u₀, false)) (b := (π.symm u₀, true))
      omega
    · simp
  have hu := Finset.card_union_le B_end B_int
  omega

/-- **Section 5 (`main.tex` L527–556)**: Worst-case teleportation advantage on `L(n)` is
`Ω(n) = Ω(log N)` for all `2 ≤ n` and `6 ≤ a`. -/
theorem teleAdvantage_ladderGraph_ge {n a : ℕ} (hn : 2 ≤ n) (ha : 6 ≤ a) :
    ((n - 1 : ℕ) : ℝ) / 11 ≤ teleAdvantage (ladderGraph n) a := by
  rw [teleAdvantage_eq]
  have hconn := ladderGraph_connected (by omega : 1 ≤ n)
  have hcard : 2 ≤ Fintype.card (Fin (2 ^ n - 1)) := by
    rw [Fintype.card_fin]
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hswap : n - 1 ≤ worstSwapRoutingTime (ladderGraph n) a := by
    have h := diam_le_worstSwapRoutingTime hconn a
    rwa [ladderGraph_diam_eq (by omega)] at h
  have htele_le : worstTeleRoutingTime (ladderGraph n) a ≤ 11 :=
    worstTeleRoutingTime_ladderGraph_le n ha
  have htele_pos : 1 ≤ worstTeleRoutingTime (ladderGraph n) a := by
    have h1 := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
    have hc1 := vertexExpansion_le_one (ladderGraph n) hcard
    have hcpos := vertexExpansion_pos hconn hcard
    have h2 : (2 : ℝ) / vertexExpansion (ladderGraph n) ≥ 2 := by
      rw [ge_iff_le, le_div_iff₀ hcpos]; linarith
    have hlo : (1 : ℝ) ≤ (worstLOCCRoutingTime (ladderGraph n) a : ℝ) := by linarith
    have hloN : 1 ≤ worstLOCCRoutingTime (ladderGraph n) a := by exact_mod_cast hlo
    exact hloN.trans (worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a)
  have hswapR : ((n - 1 : ℕ) : ℝ) ≤ (worstSwapRoutingTime (ladderGraph n) a : ℝ) := by
    exact_mod_cast hswap
  have hteleR : (worstTeleRoutingTime (ladderGraph n) a : ℝ) ≤ 11 := by exact_mod_cast htele_le
  have hposR : (0 : ℝ) < (worstTeleRoutingTime (ladderGraph n) a : ℝ) := by exact_mod_cast htele_pos
  calc ((n - 1 : ℕ) : ℝ) / 11
      ≤ (worstSwapRoutingTime (ladderGraph n) a : ℝ) / 11 := by gcongr
    _ ≤ (worstSwapRoutingTime (ladderGraph n) a : ℝ) /
        (worstTeleRoutingTime (ladderGraph n) a : ℝ) := by gcongr

end ExponentialLadder

end Papers.arxiv_2204_04185
