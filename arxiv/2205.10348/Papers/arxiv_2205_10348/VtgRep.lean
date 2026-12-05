module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2205_10348.VtgCompressAlg

/-!
# VTG Representations (`d:val:rep`) and Quadratic Representation Size Bound (`l:rep:size:bnd`)

This module formalizes Definition `d:val:rep` (`VtgRepresents`, `VtgSimRepresents`,
`VtgCompressedRep`), Lemma `l:rep:size:bnd` (`repSizePoly`, `lemma_rep_size_bnd`), transitive
closure of `tyFinset`, and the canonical total semantics helper `evalFunOfRS1` for closed
`RS₁⁻` functions.

## Main definitions
- `evalFunOfRS1`: canonical total `ValTree → ValTree` map computed by a closed `RS₁⁻` function.
- `VtgRepresents`, `VtgSimRepresents`, `VtgCompressedRep`, `repSizePoly`.

## Main results
- `evalFunOfRS1_computesFun`, `evalFunOfRS1_eq_of_evalVal`, `rs1_seq_td_poly_of_typed`.
- `VtgRepresents.heap_spec`, `vtgRepresents_self_of_all_reach`,
  `vtgCompressedRep_of_compressNodes`.
- `natDegree_repSizePoly_le_two`, `lemma_rep_size_bnd` (Lemma `l:rep:size:bnd`).
- `tyFinset_subset_of_mem`, `Heap.reach_hasType_tyFinset`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Canonical Total Semantics for Closed `RS₁⁻` Functions -/

/-- Every closed `RS₁⁻` function `f : γ₁ → γ₀` evaluates via `EvalVal` on any well-typed
`ValTree` of type `γ₁`. -/
theorem exists_evalVal_of_hasTypeRS1 {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)))
    {t : ValTree} (ht : t.HasType γ₁) :
    ∃ w : ValTree, w.HasType γ₀ ∧ EvalVal (.app f (.var 0)) [(0, t)] w := by
  cases hf with
  | @lam _ x _ _ body hinh hbody =>
    let v := Vtg.ofValTree t γ₁ ht
    have hunf_v : v.unfold = t := (Heap.allocTree_spec Heap.empty t).1
    have hwt : Env.WellTypedR v.heap (Ctx.extend [] x (RTy.ofNorm γ₁))
        (Env.extend [(0, v.root)] x v.root) := by
      intro y τ hlu
      simp only [Ctx.toNorm_nil, Ctx.toNorm_extend, Ctx.lookup_extend,
        Ctx.lookup_nil, RTy.toNorm_ofNorm] at hlu
      split_ifs at hlu with hy
      subst hy; injection hlu with hτ; subst hτ
      exact ⟨v.root, by simp [Env.extend_eq_cons], v.well_typed⟩
    obtain ⟨r', H', c', hdp, hr'⟩ := EvalDP.totality_and_hasType_RS hbody hwt
    have hev := hdp.toEvalVal_RS hbody hwt
    change v.heap.unfold v.root = t at hunf_v
    have henv : (Env.extend [(0, v.root)] x v.root).unfold v.heap =
        ValEnv.extend [(0, t)] x t := by
      simp [Env.extend_eq_cons, ValEnv.extend_eq_cons, hunf_v]
    rw [henv] at hev
    exact ⟨H'.unfold r', by simpa using H'.hasType_unfold hr',
      .app (.var (by simp)) hev⟩

/-- Canonical `ValTree → ValTree` function computed by a closed `RS₁⁻` function `f : γ₁ → γ₀`. -/
noncomputable def evalFunOfRS1 (f : Expr) (γ₁ γ₀ : NormTy)
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀))) (t : ValTree) : ValTree := by
  classical
  exact if ht : t.HasType γ₁ then Classical.choose (exists_evalVal_of_hasTypeRS1 hf ht) else .unit

/-- `f` computes `evalFunOfRS1 f γ₁ γ₀ hf`. -/
theorem evalFunOfRS1_computesFun {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀))) :
    ComputesFun f γ₁ γ₀ (evalFunOfRS1 f γ₁ γ₀ hf) := by
  cases hf with
  | @lam _ x _ _ body hinh hbody =>
    refine computesFun_of_evalVal_RS (.lam hinh hbody) fun t ht ↦ ?_
    have hspec := Classical.choose_spec (exists_evalVal_of_hasTypeRS1 (.lam hinh hbody) ht)
    cases hspec.2 with
    | app hv hb =>
      cases hv with
      | var hlu =>
        simp only [ValEnv.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        have hfv_body : ∀ y ∈ body.fv, y = x := by
          intro y hy
          obtain ⟨_, hl⟩ := hasTypeRS1_fv_mem hbody y hy
          simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hl
          split_ifs at hl with hyx
          exact hyx
        have hcongr : EvalVal body [(x, t)] (Classical.choose
            (exists_evalVal_of_hasTypeRS1 (.lam hinh hbody) ht)) :=
          EvalVal.env_congr hb fun y hy ↦ by
            have hyx := hfv_body y hy; subst hyx; simp [ValEnv.extend_eq_cons]
        simpa [evalFunOfRS1, ht] using hcongr

/-- Whenever `f` evaluates on `t` (of type `γ₁`) to `w`, `evalFunOfRS1` equals `w`. -/
theorem evalFunOfRS1_eq_of_evalVal {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)))
    {t w : ValTree} (ht : t.HasType γ₁)
    (hev : EvalVal (.app f (.var 0)) [(0, t)] w) :
    evalFunOfRS1 f γ₁ γ₀ hf t = w := by
  have hspec := Classical.choose_spec (exists_evalVal_of_hasTypeRS1 hf ht)
  have heq := EvalVal.det hspec.2 hev
  simpa [evalFunOfRS1, ht] using heq

/-- Any closed sequential `RS₁⁻` function erases to a closed TD-poly-cost `S₁⁻` function
computing `evalFunOfRS1 f`. -/
theorem rs1_seq_td_poly_of_typed {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)))
    (hseq : f.eraseRS1.allFoldsSequential = true) :
    HasTypeS1 [] f.eraseRS1 (.arrow γ₁ γ₀) ∧
    ComputesFun f.eraseRS1 γ₁ γ₀ (evalFunOfRS1 f γ₁ γ₀ hf) ∧
    IsPolyCostTD f.eraseRS1 γ₁ :=
  rs1_seq_to_s1_td_poly hf hseq (evalFunOfRS1_computesFun hf)

/-! ### Definition `d:val:rep`: `tyVtg` Representations of Value Term Graphs -/

/-- **Definition `d:val:rep`(b)** (`ms.tex:2384-2406`): a `tyVtg` value tree `L` *represents* a
typed value term graph `v` iff `L = encVtgNodes H.nodes` for an acyclic heap `H` (whose reverse
order is a topological sort of `v`) with a label- and child-preserving bijection between
`v.heap.reach v.root` and `Fin H.len`. -/
@[expose] def VtgRepresents (L : ValTree) (v : Vtg) : Prop :=
  ∃ (H : Heap) (φ : { u : ℕ // u ∈ v.heap.reach v.root } ≃ Fin H.len),
    L = encVtgNodes H.nodes ∧
    ∀ u : { u : ℕ // u ∈ v.heap.reach v.root },
      let hu := v.heap.reach_lt_len v.well_typed.lt_len u.2
      H.nodes[(φ u).1]'(φ u).2 =
        (v.heap.nodes[u.1]'hu).remapAddr
          (fun c ↦ if hc : c ∈ v.heap.reach v.root then (φ ⟨c, hc⟩).1 else 0)

/-- **Definition `d:val:rep`(c)** (`ms.tex:2409-2410`): `L` `~`-represents `v` iff `L` represents
some `v' ~ v`. -/
@[expose] def VtgSimRepresents (L : ValTree) (v : Vtg) : Prop :=
  ∃ v' : Vtg, v.Bisim v' ∧ VtgRepresents L v'

/-- `L` represents the compressed (maximally shared) version of `v` (`ms.tex:2484`, `2495`). -/
@[expose] def VtgCompressedRep (L : ValTree) (v : Vtg) : Prop :=
  ∃ v' : Vtg, v.Bisim v' ∧ v'.IsCompressed ∧ VtgRepresents L v'

/-- Under a representation bijection `φ`, `H.unfold (φ u) = v.heap.unfold u` for all reachable
vertices `u`. -/
theorem vtgRepresents_unfold_eq {v : Vtg} {H : Heap}
    (φ : { u : ℕ // u ∈ v.heap.reach v.root } ≃ Fin H.len)
    (hmap : ∀ u : { u : ℕ // u ∈ v.heap.reach v.root },
      let hu := v.heap.reach_lt_len v.well_typed.lt_len u.2
      H.nodes[(φ u).1]'(φ u).2 =
        (v.heap.nodes[u.1]'hu).remapAddr
          (fun c ↦ if hc : c ∈ v.heap.reach v.root then (φ ⟨c, hc⟩).1 else 0)) :
    ∀ (u : ℕ) (hu : u ∈ v.heap.reach v.root),
      H.unfold (φ ⟨u, hu⟩).1 = v.heap.unfold u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    have hult := v.heap.reach_lt_len v.well_typed.lt_len hu
    have hm := hmap ⟨u, hu⟩
    dsimp only at hm
    rw [H.unfold_eq (φ ⟨u, hu⟩).2, v.heap.unfold_eq hult]
    cases hnd : v.heap.nodes[u]'hult with
    | unit =>
      rw [hnd] at hm; simp only [VNode.remapAddr_unit] at hm; rw [hm]
    | inj b t₁ t₂ c =>
      have hc_lt : c < u := v.heap.acyclic u hult c (by simp [hnd])
      have hc_r : c ∈ v.heap.reach v.root :=
        v.heap.child_mem_reach hu hult (by simp [hnd])
      rw [hnd] at hm; simp only [VNode.remapAddr_inj,
                        hc_r, ↓reduceDIte] at hm; rw [hm]
      dsimp only; rw [ih c hc_lt hc_r]
    | pair t₁ t₂ c₁ c₂ =>
      have hc₁ : c₁ < u := v.heap.acyclic u hult c₁ (by simp [hnd])
      have hc₂ : c₂ < u := v.heap.acyclic u hult c₂ (by simp [hnd])
      have hr₁ : c₁ ∈ v.heap.reach v.root :=
        v.heap.child_mem_reach hu hult (by simp [hnd])
      have hr₂ : c₂ ∈ v.heap.reach v.root :=
        v.heap.child_mem_reach hu hult (by simp [hnd])
      rw [hnd] at hm; simp only [VNode.remapAddr_pair,
                        hr₁, hr₂, ↓reduceDIte] at hm; rw [hm]
      dsimp only; rw [ih c₁ hc₁ hr₁, ih c₂ hc₂ hr₂]
    | constr P c =>
      have hc_lt : c < u := v.heap.acyclic u hult c (by simp [hnd])
      have hc_r : c ∈ v.heap.reach v.root :=
        v.heap.child_mem_reach hu hult (by simp [hnd])
      rw [hnd] at hm; simp only [
                        VNode.remapAddr_constr, hc_r, ↓reduceDIte] at hm; rw [hm]
      dsimp only; rw [ih c hc_lt hc_r]

/-- Under a representation bijection `φ`, `φ(v.root)` is always the last index `H.len - 1`. -/
theorem vtgRepresents_root_eq_last {v : Vtg} {H : Heap}
    (φ : { u : ℕ // u ∈ v.heap.reach v.root } ≃ Fin H.len)
    (hmap : ∀ u : { u : ℕ // u ∈ v.heap.reach v.root },
      let hu := v.heap.reach_lt_len v.well_typed.lt_len u.2
      H.nodes[(φ u).1]'(φ u).2 =
        (v.heap.nodes[u.1]'hu).remapAddr
          (fun c ↦ if hc : c ∈ v.heap.reach v.root then (φ ⟨c, hc⟩).1 else 0)) :
    1 ≤ H.len ∧
    (φ ⟨v.root, v.heap.mem_reach_self v.well_typed.lt_len⟩).1 = H.len - 1 := by
  have hle_desc : ∀ (u : ℕ) (hu : u ∈ v.heap.reach v.root),
      ∀ w ∈ v.heap.reach u, ∀ hw : w ∈ v.heap.reach v.root,
        (φ ⟨w, hw⟩).1 ≤ (φ ⟨u, hu⟩).1 := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu w hwu hw
      have hult := v.heap.reach_lt_len v.well_typed.lt_len hu
      have hm := hmap ⟨u, hu⟩
      dsimp only at hm
      rw [v.heap.reach_eq hult] at hwu
      cases hnd : v.heap.nodes[u]'hult with
      | unit =>
        rw [hnd] at hwu; simp only [Finset.mem_singleton] at hwu; subst hwu; exact le_refl _
      | inj b t₁ t₂ c =>
        rw [hnd] at hwu; simp only [Finset.mem_insert] at hwu
        rcases hwu with rfl | hcw
        · exact le_refl _
        · have hc_lt : c < u := v.heap.acyclic u hult c (by simp [hnd])
          have hc_r : c ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          rw [hnd] at hm; simp only [VNode.remapAddr_inj,
                            hc_r, ↓reduceDIte] at hm
          have h1 := ih c hc_lt hc_r w hcw hw
          have h2 : (φ ⟨c, hc_r⟩).1 < (φ ⟨u, hu⟩).1 :=
            H.acyclic (φ ⟨u, hu⟩).1 (φ ⟨u, hu⟩).2 _ (by simp [hm])
          omega
      | pair t₁ t₂ c₁ c₂ =>
        rw [hnd] at hwu; simp only [Finset.mem_insert, Finset.mem_union] at hwu
        rcases hwu with rfl | h1 | h2
        · exact le_refl _
        · have hc₁ : c₁ < u := v.heap.acyclic u hult c₁ (by simp [hnd])
          have hr₁ : c₁ ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          have hr₂ : c₂ ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          rw [hnd] at hm; simp only [
                            VNode.remapAddr_pair, hr₁, hr₂,
                              ↓reduceDIte] at hm
          have ha := ih c₁ hc₁ hr₁ w h1 hw
          have hb : (φ ⟨c₁, hr₁⟩).1 < (φ ⟨u, hu⟩).1 :=
            H.acyclic (φ ⟨u, hu⟩).1 (φ ⟨u, hu⟩).2 _ (by simp [hm])
          omega
        · have hc₂ : c₂ < u := v.heap.acyclic u hult c₂ (by simp [hnd])
          have hr₁ : c₁ ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          have hr₂ : c₂ ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          rw [hnd] at hm; simp only [
                            VNode.remapAddr_pair, hr₁, hr₂,
                              ↓reduceDIte] at hm
          have ha := ih c₂ hc₂ hr₂ w h2 hw
          have hb : (φ ⟨c₂, hr₂⟩).1 < (φ ⟨u, hu⟩).1 :=
            H.acyclic (φ ⟨u, hu⟩).1 (φ ⟨u, hu⟩).2 _ (by simp [hm])
          omega
      | constr P c =>
        rw [hnd] at hwu; simp only [Finset.mem_insert] at hwu
        rcases hwu with rfl | hcw
        · exact le_refl _
        · have hc_lt : c < u := v.heap.acyclic u hult c (by simp [hnd])
          have hc_r : c ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          rw [hnd] at hm; simp only [
                            VNode.remapAddr_constr, hc_r, ↓reduceDIte] at hm
          have h1 := ih c hc_lt hc_r w hcw hw
          have h2 : (φ ⟨c, hc_r⟩).1 < (φ ⟨u, hu⟩).1 :=
            H.acyclic (φ ⟨u, hu⟩).1 (φ ⟨u, hu⟩).2 _ (by simp [hm])
          omega
  have hr_mem : v.root ∈ v.heap.reach v.root := v.heap.mem_reach_self v.well_typed.lt_len
  have hlt := (φ ⟨v.root, hr_mem⟩).2
  have hpos : 1 ≤ H.len := by omega
  have hlast_lt : H.len - 1 < H.len := by omega
  let u_last := φ.symm ⟨H.len - 1, hlast_lt⟩
  have hlast_le := hle_desc v.root hr_mem u_last.1 u_last.2 u_last.2
  have hφ_last : (φ u_last).1 = H.len - 1 := by simp [u_last]
  rw [hφ_last] at hlast_le
  exact ⟨hpos, by omega⟩

/-- Any `L` representing `v` has `L = encVtgNodes H.nodes` with `H.len = v.vertCount`,
`H.unfold (H.len - 1) = v.unfold`, `H.HasType (H.len - 1) v.ty`, and every vertex in `H`
reachable from `H.len - 1`. -/
theorem VtgRepresents.heap_spec {L : ValTree} {v : Vtg} (hrep : VtgRepresents L v) :
    ∃ H : Heap, L = encVtgNodes H.nodes ∧ 1 ≤ H.len ∧ H.len = v.vertCount ∧
      H.unfold (H.len - 1) = v.unfold ∧ H.HasType (H.len - 1) v.ty ∧
      (∀ j < H.len, j ∈ H.reach (H.len - 1)) := by
  obtain ⟨H, φ, rfl, hmap⟩ := hrep
  obtain ⟨hpos, hroot⟩ := vtgRepresents_root_eq_last φ hmap
  have hunf := vtgRepresents_unfold_eq φ hmap v.root (v.heap.mem_reach_self v.well_typed.lt_len)
  rw [hroot] at hunf
  have hcard : H.len = v.vertCount := by
    have h1 := Fintype.card_congr φ
    simp only [Fintype.card_coe, Fintype.card_fin] at h1
    exact h1.symm
  have hty : H.HasType (H.len - 1) v.ty := by
    have ht := v.heap.hasType_unfold v.well_typed
    rw [← hunf] at ht
    exact H.hasType_of_unfold (by omega) ht
  have hall : ∀ j < H.len, j ∈ H.reach (H.len - 1) := by
    have hreach_map : ∀ (u : ℕ) (hu : u ∈ v.heap.reach v.root),
        ∀ w ∈ v.heap.reach u, ∀ hw : w ∈ v.heap.reach v.root,
          (φ ⟨w, hw⟩).1 ∈ H.reach (φ ⟨u, hu⟩).1 := by
      intro u
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        intro hu w hwu hw
        have hult := v.heap.reach_lt_len v.well_typed.lt_len hu
        have hm := hmap ⟨u, hu⟩
        dsimp only at hm
        rw [v.heap.reach_eq hult] at hwu
        rw [H.reach_eq (φ ⟨u, hu⟩).2]
        cases hnd : v.heap.nodes[u]'hult with
        | unit =>
          rw [hnd] at hwu hm; simp only [VNode.remapAddr_unit] at hm; rw [hm]
          simp only [Finset.mem_singleton] at hwu ⊢; subst hwu; rfl
        | inj b t₁ t₂ c =>
          have hc_lt : c < u := v.heap.acyclic u hult c (by simp [hnd])
          have hc_r : c ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          rw [hnd] at hwu hm; simp only [VNode.remapAddr_inj,
                                hc_r,
                                  ↓reduceDIte] at hm; rw [hm]
          simp only [Finset.mem_insert] at hwu ⊢
          rcases hwu with rfl | hcw
          · exact Or.inl rfl
          · exact Or.inr (ih c hc_lt hc_r w hcw hw)
        | pair t₁ t₂ c₁ c₂ =>
          have hc₁ : c₁ < u := v.heap.acyclic u hult c₁ (by simp [hnd])
          have hc₂ : c₂ < u := v.heap.acyclic u hult c₂ (by simp [hnd])
          have hr₁ : c₁ ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          have hr₂ : c₂ ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          rw [hnd] at hwu hm; simp only [
                                VNode.remapAddr_pair, hr₁, hr₂,
                                ↓reduceDIte] at hm; rw [hm]
          simp only [Finset.mem_insert, Finset.mem_union] at hwu ⊢
          rcases hwu with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (ih c₁ hc₁ hr₁ w h1 hw))
          · exact Or.inr (Or.inr (ih c₂ hc₂ hr₂ w h2 hw))
        | constr P c =>
          have hc_lt : c < u := v.heap.acyclic u hult c (by simp [hnd])
          have hc_r : c ∈ v.heap.reach v.root :=
            v.heap.child_mem_reach hu hult (by simp [hnd])
          rw [hnd] at hwu hm; simp only [
                                VNode.remapAddr_constr, hc_r,
                                  ↓reduceDIte] at hm; rw [hm]
          simp only [Finset.mem_insert] at hwu ⊢
          rcases hwu with rfl | hcw
          · exact Or.inl rfl
          · exact Or.inr (ih c hc_lt hc_r w hcw hw)
    intro j hj
    let u := φ.symm ⟨j, hj⟩
    have hm := hreach_map v.root (v.heap.mem_reach_self v.well_typed.lt_len) u.1 u.2 u.2
    rw [hroot] at hm
    simpa [u] using hm
  exact ⟨H, rfl, hpos, hcard, hunf, hty, hall⟩

/-- Every garbage-free acyclic heap `H` with root `H.len - 1` is represented by
`encVtgNodes H.nodes`. -/
theorem vtgRepresents_self_of_all_reach (H : Heap) (τ : NormTy)
    (hpos : 1 ≤ H.len) (hty : H.HasType (H.len - 1) τ)
    (hall : ∀ j < H.len, j ∈ H.reach (H.len - 1)) :
    VtgRepresents (encVtgNodes H.nodes) ⟨H, H.len - 1, τ, hty⟩ := by
  have hroot_lt : H.len - 1 < H.len := by omega
  let φ : { u : ℕ // u ∈ H.reach (H.len - 1) } ≃ Fin H.len :=
    { toFun := fun u ↦ ⟨u.1, H.reach_lt_len hroot_lt u.2⟩
      invFun := fun i ↦ ⟨i.1, hall i.1 i.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  refine ⟨H, φ, rfl, fun u ↦ ?_⟩
  have hult : u.1 < H.len := H.reach_lt_len hroot_lt u.2
  dsimp only [φ]
  cases hnd : H.nodes[u.1]'hult with
  | unit => simp
  | inj b t₁ t₂ c =>
    have hc : c ∈ H.reach (H.len - 1) := H.child_mem_reach u.2 hult (by simp [hnd])
    simp [hc]
  | pair t₁ t₂ c₁ c₂ =>
    have hc₁ : c₁ ∈ H.reach (H.len - 1) :=
      H.child_mem_reach u.2 hult (by simp [hnd])
    have hc₂ : c₂ ∈ H.reach (H.len - 1) :=
      H.child_mem_reach u.2 hult (by simp [hnd])
    simp [hc₁, hc₂]
  | constr P c =>
    have hc : c ∈ H.reach (H.len - 1) := H.child_mem_reach u.2 hult (by simp [hnd])
    simp [hc]

/-- `encVtgNodes (compressNodes v.heap.nodes v.root)` represents the compressed version of `v`. -/
theorem vtgCompressedRep_of_compressNodes (v : Vtg) :
    VtgCompressedRep (encVtgNodes (compressNodes v.heap.nodes v.root)) v := by
  obtain ⟨H', hnodes, hpos, _, hunf, hms, hall, hty, _⟩ :=
    compressNodes_spec v.heap v.well_typed.lt_len
  let v' : Vtg := ⟨H', H'.len - 1, v.ty, hty v.ty v.well_typed⟩
  have hroot_lt : H'.len - 1 < H'.len := by omega
  have hbisim : v.Bisim v' := ⟨rfl, hunf.symm⟩
  have hcomp : v'.IsCompressed := fun u₁ hu₁ u₂ hu₂ heq ↦
    hms u₁ (H'.reach_lt_len hroot_lt hu₁) u₂ (H'.reach_lt_len hroot_lt hu₂) heq
  have hrep : VtgRepresents (encVtgNodes (compressNodes v.heap.nodes v.root)) v' := by
    rw [← hnodes]
    exact vtgRepresents_self_of_all_reach H' v.ty hpos (hty v.ty v.well_typed) hall
  exact ⟨v', hbisim, hcomp, hrep⟩

/-! ### Lemma `l:rep:size:bnd`: Quadratic Bound on Representation Size -/

/-- Explicit quadratic polynomial `q_γ` bounding `L.cSize` in terms of `v.size` for any `tyVtg`
representation `L` of a type-`γ` value `v` (Lemma `l:rep:size:bnd`, `ms.tex:2413-2434`). -/
noncomputable def repSizePoly (γ : NormTy) : Polynomial ℕ :=
  let k := Classical.choose (vtg_vertex_count_bound γ)
  let t := (γ.subTypes.image (fun σ ↦ σ.encodeBits.length)).sup id
  let nPoly := Polynomial.C k * (Polynomial.C 1 + Polynomial.X)
  Polynomial.C 1 + nPoly + nPoly * (Polynomial.C 2 * nPoly + Polynomial.C (t + 4))

/-- `repSizePoly γ` has degree at most `2` (quadratic). -/
theorem natDegree_repSizePoly_le_two (γ : NormTy) : (repSizePoly γ).natDegree ≤ 2 := by
  unfold repSizePoly
  dsimp only
  set k := Classical.choose (vtg_vertex_count_bound γ)
  set t := (γ.subTypes.image (fun σ ↦ σ.encodeBits.length)).sup id
  set nPoly := Polynomial.C k * (Polynomial.C 1 + Polynomial.X)
  have hn : nPoly.natDegree ≤ 1 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  have h2n : (Polynomial.C 2 * nPoly + Polynomial.C (t + 4)).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp [hn]
  have hprod : (nPoly * (Polynomial.C 2 * nPoly + Polynomial.C (t + 4))).natDegree ≤ 2 := by
    refine le_trans Polynomial.natDegree_mul_le ?_; omega
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ hprod)
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (le_trans hn (by decide)))
  simp

/-- **Lemma `l:rep:size:bnd`** (`ms.tex:2413-2434`): for every ground type `γ`, there is a
quadratic polynomial `q_γ` (`repSizePoly γ`, `natDegree ≤ 2`) such that for every type-`γ` value
`v` and every `L` representing `v`, `L.cSize ≤ q_γ(v.size)` (and hence every `tyVtg` VTG `L_vtg`
unfolding to `L` satisfies `L_vtg.size ≤ q_γ(v.size)`). -/
theorem lemma_rep_size_bnd (γ : NormTy) :
    (repSizePoly γ).natDegree ≤ 2 ∧
    ∀ (v : Vtg), v.ty = γ → ∀ (L : ValTree), VtgRepresents L v →
      L.cSize ≤ (repSizePoly γ).eval v.size ∧
      ∀ (L_vtg : Vtg), L_vtg.unfold = L → L_vtg.size ≤ (repSizePoly γ).eval v.size := by
  refine ⟨natDegree_repSizePoly_le_two γ, fun v hv L hrep ↦ ?_⟩
  subst hv
  obtain ⟨H, rfl, _, hlen_eq, _, hty_root, hall⟩ := hrep.heap_spec
  set k := Classical.choose (vtg_vertex_count_bound v.ty)
  set t := (v.ty.subTypes.image (fun σ ↦ σ.encodeBits.length)).sup id
  have hnode_bnd : ∀ i (hi : i < H.len),
      (encVNode (H.nodes[i]'hi)).cSize ≤ 2 * H.len + t + 4 := by
    intro i hi
    obtain ⟨σ, hσ_sub, hσ_ty⟩ := H.reach_hasType_subTypes hty_root i (hall i hi)
    have hσ_enc : σ.encodeBits.length ≤ t := by
      have hmem : σ.encodeBits.length ∈ v.ty.subTypes.image (fun s ↦ s.encodeBits.length) :=
        Finset.mem_image.mpr ⟨σ, hσ_sub, rfl⟩
      exact Finset.le_sup (f := id) hmem
    rw [H.hasType_eq hi] at hσ_ty
    cases hnd : H.nodes[i]'hi with
    | unit => simp [cSize_valVertUnit]
    | inj b t₁ t₂ c =>
      rw [hnd] at hσ_ty; obtain ⟨rfl, _⟩ := hσ_ty
      have hc : c < i := H.acyclic i hi c (by simp [hnd])
      cases b <;> simp [cSize_valVertInj1, cSize_valVertInj2] <;> omega
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hσ_ty; obtain ⟨rfl, _, _⟩ := hσ_ty
      have hc₁ : c₁ < i := H.acyclic i hi c₁ (by simp [hnd])
      have hc₂ : c₂ < i := H.acyclic i hi c₂ (by simp [hnd])
      simp [cSize_valVertPair]; omega
    | constr P c =>
      rw [hnd] at hσ_ty; obtain ⟨rfl, _⟩ := hσ_ty
      have hc : c < i := H.acyclic i hi c (by simp [hnd])
      simp [cSize_valVertMu]; omega
  have hsum_le : ((H.nodes.reverse.map encVNode).map ValTree.cSize).sum ≤
      H.len * (2 * H.len + t + 4) := by
    have hgen : ∀ (l : List VNode), (∀ nd ∈ l, (encVNode nd).cSize ≤ 2 * H.len + t + 4) →
        ((l.map encVNode).map ValTree.cSize).sum ≤ l.length * (2 * H.len + t + 4) := by
      intro l hl
      induction l with
      | nil => simp
      | cons nd rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.length_cons, Nat.succ_mul, Nat.add_comm (rest.length * _)]
        have h1 := hl nd List.mem_cons_self
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        exact Nat.add_le_add h1 h2
    have hall_nd : ∀ nd ∈ H.nodes.reverse, (encVNode nd).cSize ≤ 2 * H.len + t + 4 := by
      intro nd hnd
      have hm := List.mem_reverse.mp hnd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact hnode_bnd i hi
    have h1 := hgen H.nodes.reverse hall_nd
    simpa [Heap.len_eq_length] using h1
  have hcsize_le : (encVtgNodes H.nodes).cSize ≤ 1 + H.len + H.len * (2 * H.len + t + 4) := by
    have h1 := cSize_ofList tyVertex (H.nodes.reverse.map encVNode)
    simp only [encVtgNodes_eq_ofList, h1, List.length_map, List.length_reverse]
    change 1 + H.len + ((H.nodes.reverse.map encVNode).map ValTree.cSize).sum ≤ _
    omega
  have hnv_le : H.len ≤ k * (1 + v.size) := by
    rw [hlen_eq]
    exact Classical.choose_spec (vtg_vertex_count_bound v.ty) v rfl
  have heval : (repSizePoly v.ty).eval v.size =
      1 + k * (1 + v.size) + k * (1 + v.size) * (2 * (k * (1 + v.size)) + (t + 4)) := by
    simp [repSizePoly, k, t]
  have hcsize_poly : (encVtgNodes H.nodes).cSize ≤ (repSizePoly v.ty).eval v.size := by
    rw [heval]
    have hmul : H.len * (2 * H.len + t + 4) ≤
        k * (1 + v.size) * (2 * (k * (1 + v.size)) + (t + 4)) :=
      Nat.mul_le_mul hnv_le (by omega)
    omega
  refine ⟨hcsize_poly, fun L_vtg hunf ↦ ?_⟩
  have hsz := L_vtg.heap.size_le_unfold_cSize L_vtg.root
  change L_vtg.size ≤ L_vtg.unfold.cSize at hsz
  rw [hunf] at hsz
  exact le_trans hsz hcsize_poly

/-! ### Closure Properties of `tyFinset` -/

/-- `tyFinset` is transitive under membership. -/
theorem tyFinset_subset_of_mem :
    ∀ t s : NormTy, s ∈ tyFinset t → tyFinset s ⊆ tyFinset t := by
  refine @NormTy.rec
    (motive_1 := fun t ↦ ∀ s : NormTy, s ∈ tyFinset t → tyFinset s ⊆ tyFinset t)
    (motive_2 := fun P ↦ ∀ (x s : NormTy),
      s ∈ polyFinset P x → tyFinset s ⊆ polyFinset P x ∪ tyFinset x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [tyFinset, Finset.mem_singleton] at hs; subst hs; exact Finset.Subset.refl _
  · intro P ihP s hs
    simp only [tyFinset, Finset.mem_insert] at hs
    rcases hs with rfl | hsp
    · exact Finset.Subset.refl _
    · have h1 := ihP (.mu P) s hsp
      refine Finset.Subset.trans h1 ?_
      intro u hu
      simp only [Finset.mem_union] at hu
      rcases hu with hp | hm
      · simp [tyFinset, hp]
      · exact hm
  · intro t₁ t₂ ih₁ ih₂ s hs
    simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · intro u hu; simp [tyFinset, ih₁ s h1 hu]
    · intro u hu; simp [tyFinset, ih₂ s h2 hu]
  · intro t₁ t₂ ih₁ ih₂ s hs
    simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · intro u hu; simp [tyFinset, ih₁ s h1 hu]
    · intro u hu; simp [tyFinset, ih₂ s h2 hu]
  · intro x s hs
    simp only [polyFinset, Finset.mem_singleton] at hs; subst hs
    exact Finset.subset_union_right
  · intro c ihc x s hs
    exact Finset.Subset.trans (ihc s hs) Finset.subset_union_left
  · intro P₁ P₂ ih₁ ih₂ x s hs
    simp only [polyFinset, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | h1 | h2
    · intro u hu
      simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | hu₁ | hu₂
      · exact Finset.mem_union_left _ (by simp [polyFinset])
      · have hsub := ih₁ x (P₁.applyNorm x) (applyNorm_mem_polyFinset P₁ x) hu₁
        simp only [Finset.mem_union] at hsub ⊢
        rcases hsub with hp | hx
        · exact Or.inl (by simp [polyFinset, hp])
        · exact Or.inr hx
      · have hsub := ih₂ x (P₂.applyNorm x) (applyNorm_mem_polyFinset P₂ x) hu₂
        simp only [Finset.mem_union] at hsub ⊢
        rcases hsub with hp | hx
        · exact Or.inl (by simp [polyFinset, hp])
        · exact Or.inr hx
    · have hsub := ih₁ x s h1
      intro u hu; specialize hsub hu; simp only [Finset.mem_union] at hsub ⊢
      rcases hsub with hp | hx
      · exact Or.inl (by simp [polyFinset, hp])
      · exact Or.inr hx
    · have hsub := ih₂ x s h2
      intro u hu; specialize hsub hu; simp only [Finset.mem_union] at hsub ⊢
      rcases hsub with hp | hx
      · exact Or.inl (by simp [polyFinset, hp])
      · exact Or.inr hx
  · intro P₁ P₂ ih₁ ih₂ x s hs
    simp only [polyFinset, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | h1 | h2
    · intro u hu
      simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | hu₁ | hu₂
      · exact Finset.mem_union_left _ (by simp [polyFinset])
      · have hsub := ih₁ x (P₁.applyNorm x) (applyNorm_mem_polyFinset P₁ x) hu₁
        simp only [Finset.mem_union] at hsub ⊢
        rcases hsub with hp | hx
        · exact Or.inl (by simp [polyFinset, hp])
        · exact Or.inr hx
      · have hsub := ih₂ x (P₂.applyNorm x) (applyNorm_mem_polyFinset P₂ x) hu₂
        simp only [Finset.mem_union] at hsub ⊢
        rcases hsub with hp | hx
        · exact Or.inl (by simp [polyFinset, hp])
        · exact Or.inr hx
    · have hsub := ih₁ x s h1
      intro u hu; specialize hsub hu; simp only [Finset.mem_union] at hsub ⊢
      rcases hsub with hp | hx
      · exact Or.inl (by simp [polyFinset, hp])
      · exact Or.inr hx
    · have hsub := ih₂ x s h2
      intro u hu; specialize hsub hu; simp only [Finset.mem_union] at hsub ⊢
      rcases hsub with hp | hx
      · exact Or.inl (by simp [polyFinset, hp])
      · exact Or.inr hx

/-- Every vertex reachable from a type-`τ` root has a type in `tyFinset τ`. -/
theorem Heap.reach_hasType_tyFinset {H : Heap} {r : ℕ} {τ : NormTy} (h : H.HasType r τ) :
    ∀ u ∈ H.reach r, ∃ σ ∈ tyFinset τ, H.HasType u σ := by
  induction r using Nat.strong_induction_on generalizing τ with
  | ind r ih =>
    intro u hu
    have hr := h.lt_len
    rw [H.reach_eq hr] at hu
    have hcopy := h
    rw [H.hasType_eq hr] at h
    cases hnd : H.nodes[r]'hr with
    | unit =>
      rw [hnd] at hu; simp only [Finset.mem_singleton] at hu; subst hu
      exact ⟨τ, mem_tyFinset_self τ, hcopy⟩
    | inj b t₁ t₂ c =>
      rw [hnd] at hu h; simp only [Finset.mem_insert] at hu; obtain ⟨rfl, hc_ty⟩ := h
      rcases hu with rfl | hcu
      · exact ⟨.sum t₁ t₂, mem_tyFinset_self _, hcopy⟩
      · have hc : c < r := H.acyclic r hr c (by simp [hnd])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c hc hc_ty u hcu
        cases b
        · exact ⟨σ, tyFinset_subset_of_mem (.sum t₁ t₂) t₂
            (by simp [tyFinset, mem_tyFinset_self]) hσ, hu_ty⟩
        · exact ⟨σ, tyFinset_subset_of_mem (.sum t₁ t₂) t₁
            (by simp [tyFinset, mem_tyFinset_self]) hσ, hu_ty⟩
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hu h; simp only [Finset.mem_insert, Finset.mem_union] at hu
      obtain ⟨rfl, h₁, h₂⟩ := h
      rcases hu with rfl | hu₁ | hu₂
      · exact ⟨.prod t₁ t₂, mem_tyFinset_self _, hcopy⟩
      · have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c₁ hc₁ h₁ u hu₁
        exact ⟨σ, tyFinset_subset_of_mem (.prod t₁ t₂) t₁
          (by simp [tyFinset, mem_tyFinset_self]) hσ, hu_ty⟩
      · have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c₂ hc₂ h₂ u hu₂
        exact ⟨σ, tyFinset_subset_of_mem (.prod t₁ t₂) t₂
          (by simp [tyFinset, mem_tyFinset_self]) hσ, hu_ty⟩
    | constr P c =>
      rw [hnd] at hu h; simp only [Finset.mem_insert] at hu; obtain ⟨rfl, hc_ty⟩ := h
      rcases hu with rfl | hcu
      · exact ⟨.mu P, mem_tyFinset_self _, hcopy⟩
      · have hc : c < r := H.acyclic r hr c (by simp [hnd])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c hc hc_ty u hcu
        exact ⟨σ, tyFinset_subset_of_mem (.mu P) (P.applyNorm (.mu P))
          (by simp [tyFinset, applyNorm_mem_polyFinset]) hσ, hu_ty⟩

end Papers.arxiv_2205_10348
