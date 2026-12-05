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

public import Papers.arxiv_2205_10348.EvalHom
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Evaluation Costs, TD/DP Equivalence, and Lemma `l:costs`

This module formalizes Section 3.5 (Definition `d:cost` and Lemma `l:costs`(a)–(c),
`ms.tex:1340-1395`) of Danner and Royer (`arXiv:2205.10348`), establishing:

- `EvalDP.cVerts_new_le_cost` and `EvalTD`/`EvalDP` size-cost bounds (Lemma `l:costs`(a)).
- Vertex-level heap homomorphisms `IsHomAt` relating `EvalTD` and `EvalDP`, yielding totality
  and bisimilarity equivalence of `EvalTD` and `EvalDP` on all well-typed `S₁⁻` terms.
- `evalDP_cost_le_evalTD_cost` and `lemma_costs_b`: TD-poly-cost implies DP-poly-cost
  (Lemma `l:costs`(b)).
- `evalTD_cost_le_mul_evalDP_cost` and `lemma_costs_c`: on sequential-fold programs,
  DP-poly-cost implies TD-poly-cost (Lemma `l:costs`(c)).

## Main definitions

- `VNode.mapChildren`, `IsHomAt`, `EnvHomOn`: labeled DAG homomorphisms between rooted sub-VTGs.
- `IsPolyCostTD`, `IsPolyCostDP`: polynomial-cost `S₁⁻` functions (Definition `d:cost`(b)).
- `S1Computes`, `RS1Computable`, `RS11Computable`: semantic function computability notions.

## Main results

- `lemma_costs_a_TD`, `lemma_costs_a_DP` (Lemma `l:costs`(a)).
- `EvalTD.totality_and_hasType_S1`, `EvalTD.bisim_evalDP`.
- `lemma_costs_b` (Lemma `l:costs`(b)) and `lemma_costs_c` (Lemma `l:costs`(c)).
-/

public section

namespace Papers.arxiv_2205_10348


/-! ### Top-Down `liftPTyped` Simulation and Unified TD/DP Comparison -/

/-- Constant syntactic overhead of `liftPTyped F` under top-down evaluation. -/
@[expose] def liftCostBound : PolyF → ℕ
  | .id => 1
  | .const _ => 2
  | .prod F₁ F₂ => 6 + liftCostBound F₁ + liftCostBound F₂
  | .sum F₁ F₂ => 5 + max (liftCostBound F₁) (liftCostBound F₂)

private theorem polyIdChildren_empty_of_degree_zero {H : Heap} {F : PolyF} {u : ℕ}
    (hdeg : F.degree = 0) : H.polyIdChildren F u = ∅ := by
  have hle := H.card_polyIdChildren_le_degree F u
  rw [hdeg, Nat.le_zero, Finset.card_eq_zero] at hle
  exact hle

/-- Simulate `applyPHeap` in `EvalDP` via `liftPTyped` in `EvalTD`, tracking exact
homomorphisms, lower cost bounds (for all `F`), and conditional upper cost bounds (`P_ub`). -/
private theorem evalTD_liftPTyped_hom
    (F Q : PolyF) (γ : NormTy) (z : ℕ) (e₀ : Expr) (base : ℕ)
    (hbase : (Expr.lam z e₀).varBound ≤ base)
    {P_ub : Prop} {H_src_TD H_src_DP : Heap} {φ_src : ℕ → ℕ}
    {memo_bef : ℕ → ℕ} {lb ub : ℕ → ℕ}
    {θ_t : Env} {e_arg : Expr} {H_t H_cur_TD H_bef_DP H_arg_DP : Heap}
    {u_TD u_DP r_arg_DP c_arg : ℕ} {φ_cur : ℕ → ℕ}
    (hp_src_TD : H_src_TD.Prefix H_cur_TD)
    (hp_src_DP : H_src_DP.Prefix H_bef_DP)
    (hagree_src : ∀ v < H_src_TD.len, φ_cur v = φ_src v)
    (hφu : φ_src u_TD = u_DP)
    (hhom_u : IsHomAt H_src_TD H_src_DP φ_src u_TD)
    (hu_ty : H_src_DP.HasType u_DP (F.applyNorm (.mu Q)))
    (hmemo_ty : ∀ q ∈ H_src_DP.polyIdChildren F u_DP, H_bef_DP.HasType (memo_bef q) γ)
    (happ : H_src_DP.applyPHeap F γ memo_bef u_DP H_bef_DP = some (H_arg_DP, r_arg_DP))
    (he_arg : EvalTD e_arg θ_t H_t u_TD H_cur_TD c_arg)
    (hrec : ∀ v_TD ∈ H_src_TD.polyIdChildren F u_TD,
      ∀ (v_var : ℕ) (θ_r : Env) (H_r : Heap) (φ_r : ℕ → ℕ),
        H_cur_TD.Prefix H_r →
        (∀ x ∈ (Expr.lam z e₀).fv, θ_r.lookup x = θ_t.lookup x) →
        (∀ x < H_src_TD.len, φ_r x = φ_src x) →
        (∀ x < H_cur_TD.len, φ_r x = φ_cur x) →
        θ_r.lookup v_var = some v_TD →
        ∃ r_v H_r' c_v φ_r',
          EvalTD (.fold Q γ (.lam z e₀) (.var v_var)) θ_r H_r r_v H_r' c_v ∧
          (∀ x < H_r.len, φ_r' x = φ_r x) ∧
          φ_r' r_v = memo_bef (φ_src v_TD) ∧
          IsHomAt H_r' H_bef_DP φ_r' r_v ∧
          (H_src_DP.recNodes Q (φ_src v_TD)).sum lb ≤ c_v ∧
          (P_ub → c_v ≤ (H_src_DP.recNodes Q (φ_src v_TD)).sum ub)) :
    ∃ r_TD H_res_TD c_tot φ_res,
      EvalTD (.app (liftPTyped F Q γ (.lam z e₀) base) e_arg) θ_t H_t r_TD H_res_TD c_tot ∧
      (∀ x < H_cur_TD.len, φ_res x = φ_cur x) ∧
      φ_res r_TD = r_arg_DP ∧
      IsHomAt H_res_TD H_arg_DP φ_res r_TD ∧
      c_arg + ((H_src_DP.polyIdChildren F u_DP).biUnion (H_src_DP.recNodes Q)).sum lb ≤ c_tot ∧
      (P_ub → F.degree ≤ 1 →
        c_tot ≤ c_arg + liftCostBound F +
          ((H_src_DP.polyIdChildren F u_DP).biUnion (H_src_DP.recNodes Q)).sum ub) := by
  induction F using PolyF.recOn' generalizing base θ_t e_arg H_t H_cur_TD H_bef_DP H_arg_DP
      u_TD u_DP r_arg_DP c_arg φ_cur with
  | id =>
    rw [Heap.applyPHeap_id] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hH hr; subst hH; subst hr
    have hu_mem : u_TD ∈ H_src_TD.polyIdChildren .id u_TD := by simp
    have hθ_ext : ∀ x ∈ (Expr.lam z e₀).fv, (θ_t.extend base u_TD).lookup x = θ_t.lookup x := by
      intro x hx
      have hlt_x : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
      simp [Nat.ne_of_lt hlt_x]
    obtain ⟨r_v, H_r', c_v, φ_r', hev, hφ_ag, hφ_rv, hhom_v, hlb, hub⟩ :=
      hrec u_TD hu_mem base (θ_t.extend base u_TD) H_cur_TD φ_cur
        (Heap.prefix_refl _) hθ_ext hagree_src (fun _ _ ↦ rfl) (by simp)
    refine ⟨r_v, H_r', 1 + c_arg + c_v, φ_r', .app he_arg hev, hφ_ag,
      by rw [hφ_rv, hφu], hhom_v, ?_, ?_⟩
    · simp only [Heap.polyIdChildren_id, Finset.singleton_biUnion, ← hφu]
      exact Nat.le_trans (Nat.add_le_add_left hlb c_arg) (by omega)
    · intro hQ _
      simp only [Heap.polyIdChildren_id, Finset.singleton_biUnion, liftCostBound, ← hφu]
      have := hub hQ
      exact Nat.le_trans (by omega) (Nat.add_le_add_left this (c_arg + 1))
  | const A =>
    rw [Heap.applyPHeap_const] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hH hr; subst hH; subst hr
    have hu_cur : u_TD < H_cur_TD.len := Nat.lt_of_lt_of_le hhom_u.lt_len hp_src_TD.len_le
    refine ⟨u_TD, H_cur_TD, 1 + c_arg + 1, φ_cur,
      .app he_arg (.var (by simp) hu_cur), fun _ _ ↦ rfl,
      by rw [hagree_src u_TD hhom_u.lt_len, hφu],
      ((hhom_u.congr_map hagree_src).mono_left hp_src_TD).mono_right hp_src_DP,
      by simp; omega,
      fun _ _ ↦ by simp [liftCostBound]; omega⟩
  | prod F₁ F₂ ih₁ ih₂ =>
    have hu1 := hhom_u.lt_len
    have hu2 := hu_ty.lt_len
    have hnd_eq := hhom_u.node_eq
    have hwt_u := hu_ty
    rw [H_src_DP.hasType_eq hu2] at hwt_u
    cases hnd₁ : H_src_TD.nodes[u_TD]'hu1 with
    | pair t₁ t₂ c₁_TD c₂_TD =>
      rw [hnd₁] at hnd_eq
      have hnd₂ : H_src_DP.nodes[u_DP]'hu2 = .pair t₁ t₂ (φ_src c₁_TD) (φ_src c₂_TD) := by
        simpa [hφu] using hnd_eq.symm
      rw [hnd₂] at hwt_u
      simp only [PolyF.applyNorm_prod,
        NormTy.prod.injEq] at hwt_u
      obtain ⟨⟨rfl, rfl⟩, hc₁_ty, hc₂_ty⟩ := hwt_u
      have hc₁_lt : c₁_TD < H_src_TD.len :=
        Nat.lt_trans (H_src_TD.acyclic u_TD hu1 c₁_TD (by simp [hnd₁])) hu1
      have hc₂_lt : c₂_TD < H_src_TD.len :=
        Nat.lt_trans (H_src_TD.acyclic u_TD hu1 c₂_TD (by simp [hnd₁])) hu1
      have hc₁_mem : c₁_TD ∈ H_src_TD.reach u_TD := by
        rw [H_src_TD.reach_eq hu1, hnd₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (H_src_TD.mem_reach_self hc₁_lt))
      have hc₂_mem : c₂_TD ∈ H_src_TD.reach u_TD := by
        rw [H_src_TD.reach_eq hu1, hnd₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (H_src_TD.mem_reach_self hc₂_lt))
      have hhom_c₁ := hhom_u.of_mem_reach hc₁_mem
      have hhom_c₂ := hhom_u.of_mem_reach hc₂_mem
      have hch_u_TD : H_src_TD.polyIdChildren (.prod F₁ F₂) u_TD =
          H_src_TD.polyIdChildren F₁ c₁_TD ∪ H_src_TD.polyIdChildren F₂ c₂_TD := by
        conv_lhs => rw [Heap.polyIdChildren_prod]
        rw [List.getElem?_eq_getElem hu1, hnd₁]
      have hch_u_DP : H_src_DP.polyIdChildren (.prod F₁ F₂) u_DP =
          H_src_DP.polyIdChildren F₁ (φ_src c₁_TD) ∪ H_src_DP.polyIdChildren F₂ (φ_src c₂_TD) := by
        conv_lhs => rw [Heap.polyIdChildren_prod]
        rw [List.getElem?_eq_getElem hu2, hnd₂]
      have hm₁ : ∀ q ∈ H_src_DP.polyIdChildren F₁ (φ_src c₁_TD), H_bef_DP.HasType (memo_bef q) γ :=
        fun q hq ↦ hmemo_ty q (by rw [hch_u_DP]; exact Finset.mem_union_left _ hq)
      have hm₂0 : ∀ q ∈ H_src_DP.polyIdChildren F₂ (φ_src c₂_TD), H_bef_DP.HasType (memo_bef q) γ :=
        fun q hq ↦ hmemo_ty q (by rw [hch_u_DP]; exact Finset.mem_union_right _ hq)
      obtain ⟨H_mid_DP, r₁_DP, ha₁, hp_mid, ht₁_DP, _, _⟩ :=
        H_src_DP.applyPHeap_spec hp_src_DP hc₁_ty hm₁
      have hm₂ : ∀ q ∈ H_src_DP.polyIdChildren F₂ (φ_src c₂_TD), H_mid_DP.HasType (memo_bef q) γ :=
        fun q hq ↦ (hm₂0 q hq).mono hp_mid
      obtain ⟨H_pre_DP, r₂_DP, ha₂, hp_pre, ht₂_DP, _, _⟩ :=
        H_src_DP.applyPHeap_spec (Heap.prefix_trans hp_src_DP hp_mid) hc₂_ty hm₂
      have hr₁_pre : r₁_DP < H_pre_DP.len := Nat.lt_of_lt_of_le ht₁_DP.lt_len hp_pre.len_le
      have hr₂_pre : r₂_DP < H_pre_DP.len := ht₂_DP.lt_len
      have happ_eq : H_src_DP.applyPHeap (.prod F₁ F₂) γ memo_bef u_DP H_bef_DP =
          some (H_pre_DP.push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP r₂_DP)
            (children_pair_lt hr₁_pre hr₂_pre), H_pre_DP.len) := by
        rw [Heap.applyPHeap_prod]
        rw [List.getElem?_eq_getElem hu2, hnd₂]; dsimp only
        rw [ha₁]; dsimp only; rw [ha₂]; simp [hr₁_pre, hr₂_pre]
      rw [happ_eq] at happ
      injection happ with heq; injection heq with hH_arg hr_arg
      subst hH_arg; subst hr_arg
      -- Evaluate `proj true (.var base)` in `θ' := θ_t.extend base u_TD`.
      set θ' := θ_t.extend base u_TD
      have hθ'_ag : ∀ x ∈ (Expr.lam z e₀).fv, θ'.lookup x = θ_t.lookup x := fun x hx ↦ by
        have hlt_x : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
        simp [θ', Nat.ne_of_lt hlt_x]
      have hu_cur : u_TD < H_cur_TD.len := Nat.lt_of_lt_of_le hu1 hp_src_TD.len_le
      have hnd_cur : H_cur_TD.nodes[u_TD]? =
          some (.pair (F₁.applyNorm (.mu Q)) (F₂.applyNorm (.mu Q)) c₁_TD c₂_TD) := by
        rw [hp_src_TD.getElem?_eq hu1, List.getElem?_eq_getElem hu1, hnd₁]
      have hproj₁ : EvalTD (.proj true (.var base)) θ' H_cur_TD c₁_TD H_cur_TD (1 + 1) :=
        .proj (.var (by simp [θ']) hu_cur) hnd_cur
      obtain ⟨r₁_TD, H_mid_TD, c₁_app, φ₁, hev₁, hφ₁_ag, hφ₁_r₁, hhom₁, hlb₁, hub₁⟩ :=
        ih₁ (base + 1) (by omega) hp_src_TD hp_src_DP hagree_src rfl hhom_c₁ hc₁_ty hm₁ ha₁ hproj₁
          (fun v_TD hv v_var θ_r H_r φ_r hp_r hθ_r hφ_s hφ_c hlu ↦
            hrec v_TD (by rw [hch_u_TD]; exact Finset.mem_union_left _ hv) v_var θ_r H_r φ_r hp_r
              (fun x hx ↦ by rw [hθ_r x hx, hθ'_ag x hx]) hφ_s hφ_c hlu)
      have hp_mid_TD : H_cur_TD.Prefix H_mid_TD := hev₁.prefix_le
      have hu_mid : u_TD < H_mid_TD.len := Nat.lt_of_lt_of_le hu_cur hp_mid_TD.len_le
      have hnd_mid : H_mid_TD.nodes[u_TD]? =
          some (.pair (F₁.applyNorm (.mu Q)) (F₂.applyNorm (.mu Q)) c₁_TD c₂_TD) := by
        rw [hp_mid_TD.getElem?_eq hu_cur]; exact hnd_cur
      have hproj₂ : EvalTD (.proj false (.var base)) θ' H_mid_TD c₂_TD H_mid_TD (1 + 1) :=
        .proj (.var (by simp [θ']) hu_mid) hnd_mid
      have hφ₁_src : ∀ v < H_src_TD.len, φ₁ v = φ_src v := fun v hv ↦ by
        rw [hφ₁_ag v (Nat.lt_of_lt_of_le hv hp_src_TD.len_le), hagree_src v hv]
      obtain ⟨r₂_TD, H_pre_TD, c₂_app, φ₂, hev₂, hφ₂_ag, hφ₂_r₂, hhom₂, hlb₂, hub₂⟩ :=
        ih₂ (base + 1 + F₁.binderSpan) (by omega)
          (Heap.prefix_trans hp_src_TD hp_mid_TD) (Heap.prefix_trans hp_src_DP hp_mid)
          hφ₁_src rfl hhom_c₂ hc₂_ty hm₂ ha₂ hproj₂
          (fun v_TD hv v_var θ_r H_r φ_r hp_r hθ_r hφ_s hφ_c hlu ↦ by
            obtain ⟨r_v, H_r', c_v, φ_r', hev, ha, hr, hh, hl, hu'⟩ :=
              hrec v_TD (by rw [hch_u_TD]; exact Finset.mem_union_right _ hv) v_var θ_r H_r φ_r
                (Heap.prefix_trans hp_mid_TD hp_r)
                (fun x hx ↦ by rw [hθ_r x hx, hθ'_ag x hx]) hφ_s
                (fun x hx ↦ by
                  rw [hφ_c x (Nat.lt_of_lt_of_le hx hp_mid_TD.len_le), hφ₁_ag x hx]) hlu
            exact ⟨r_v, H_r', c_v, φ_r', hev, ha, hr, hh.mono_right hp_mid, hl, hu'⟩)
      have hp_pre_TD : H_mid_TD.Prefix H_pre_TD := hev₂.prefix_le
      have hhom₁' : IsHomAt H_pre_TD H_pre_DP φ₂ r₁_TD :=
        ((hhom₁.congr_map hφ₂_ag).mono_left hp_pre_TD).mono_right hp_pre
      have hφ₂_r₁ : φ₂ r₁_TD = r₁_DP := by rw [hφ₂_ag r₁_TD hhom₁.lt_len, hφ₁_r₁]
      have hty₁_eq : H_pre_TD.nodeTy r₁_TD = F₁.applyNorm γ := by
        rw [hhom₁'.nodeTy_eq, hφ₂_r₁, H_pre_DP.nodeTy_eq_of_hasType (ht₁_DP.mono hp_pre)]
      have hty₂_eq : H_pre_TD.nodeTy r₂_TD = F₂.applyNorm γ := by
        rw [hhom₂.nodeTy_eq, hφ₂_r₂, H_pre_DP.nodeTy_eq_of_hasType ht₂_DP]
      have hr₁_TD : r₁_TD < H_pre_TD.len := hhom₁'.lt_len
      have hr₂_TD : r₂_TD < H_pre_TD.len := hhom₂.lt_len
      set nd_TD := VNode.pair (H_pre_TD.nodeTy r₁_TD) (H_pre_TD.nodeTy r₂_TD) r₁_TD r₂_TD
      have hnd_map : nd_TD.mapChildren φ₂ =
          VNode.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP r₂_DP := by
        simp [nd_TD, hty₁_eq, hty₂_eq, hφ₂_r₁, hφ₂_r₂]
      have hhom_push : IsHomAt (H_pre_TD.push nd_TD (children_pair_lt hr₁_TD hr₂_TD))
          (H_pre_DP.push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP r₂_DP)
            (children_pair_lt hr₁_pre hr₂_pre))
          (Function.update φ₂ H_pre_TD.len H_pre_DP.len) H_pre_TD.len := by
        have hch₂ : ∀ c ∈ (nd_TD.mapChildren φ₂).children, c < H_pre_DP.len := by
          rw [hnd_map]; exact children_pair_lt hr₁_pre hr₂_pre
        have hsub : ∀ c ∈ nd_TD.children, IsHomAt H_pre_TD H_pre_DP φ₂ c := by
          intro c hc
          simp only [nd_TD, VNode.children_pair,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hhom₁'
          · exact hhom₂
        have hp := IsHomAt.push nd_TD (children_pair_lt hr₁_TD hr₂_TD) hch₂ hsub
        simpa [hnd_map] using hp
      refine ⟨H_pre_TD.len, H_pre_TD.push nd_TD (children_pair_lt hr₁_TD hr₂_TD),
        1 + c_arg + (1 + c₁_app + c₂_app), Function.update φ₂ H_pre_TD.len H_pre_DP.len,
        .app he_arg (.pair hev₁ hev₂ hr₁_TD hr₂_TD), ?_, by simp, hhom_push, ?_, ?_⟩
      · intro x hx
        have hx_mid : x < H_mid_TD.len := Nat.lt_of_lt_of_le hx hp_mid_TD.len_le
        have hx_pre : x < H_pre_TD.len := Nat.lt_of_lt_of_le hx_mid hp_pre_TD.len_le
        rw [Function.update_of_ne (Nat.ne_of_lt hx_pre), hφ₂_ag x hx_mid, hφ₁_ag x hx]
      · rw [hch_u_DP, Finset.union_biUnion]
        have hun : (((H_src_DP.polyIdChildren F₁ (φ_src c₁_TD)).biUnion (H_src_DP.recNodes Q)) ∪
            ((H_src_DP.polyIdChildren F₂ (φ_src c₂_TD)).biUnion (H_src_DP.recNodes Q))).sum lb ≤
            ((H_src_DP.polyIdChildren F₁ (φ_src c₁_TD)).biUnion (H_src_DP.recNodes Q)).sum lb +
            ((H_src_DP.polyIdChildren F₂ (φ_src c₂_TD)).biUnion (H_src_DP.recNodes Q)).sum lb :=
          Nat.le_trans (Nat.le_add_right _ _) (le_of_eq (Finset.sum_union_inter (f := lb)))
        omega
      · intro hQ hdeg
        simp only [PolyF.degree_prod] at hdeg
        have h1 := hub₁ hQ (by omega)
        have h2 := hub₂ hQ (by omega)
        rw [hch_u_DP, Finset.union_biUnion]
        have hzero :
            ((H_src_DP.polyIdChildren F₁ (φ_src c₁_TD)).biUnion (H_src_DP.recNodes Q)).sum ub +
            ((H_src_DP.polyIdChildren F₂ (φ_src c₂_TD)).biUnion (H_src_DP.recNodes Q)).sum ub =
            (((H_src_DP.polyIdChildren F₁ (φ_src c₁_TD)).biUnion (H_src_DP.recNodes Q)) ∪
             ((H_src_DP.polyIdChildren F₂ (φ_src c₂_TD)).biUnion
               (H_src_DP.recNodes Q))).sum ub := by
          rcases (show F₁.degree = 0 ∨ F₂.degree = 0 by omega) with hd1 | hd2
          · rw [polyIdChildren_empty_of_degree_zero hd1]; simp
          · rw [polyIdChildren_empty_of_degree_zero hd2]; simp
        simp only [liftCostBound]
        omega
    | _ =>
      subst hφu
      rw [hnd₁] at hnd_eq
      rw [← hnd_eq] at hwt_u
      simp at hwt_u
  | sum F₁ F₂ ih₁ ih₂ =>
    have hu1 := hhom_u.lt_len
    have hu2 := hu_ty.lt_len
    have hnd_eq := hhom_u.node_eq
    have hwt_u := hu_ty
    rw [H_src_DP.hasType_eq hu2] at hwt_u
    cases hnd₁ : H_src_TD.nodes[u_TD]'hu1 with
    | inj b t₁ t₂ c_TD =>
      rw [hnd₁] at hnd_eq
      have hnd₂ : H_src_DP.nodes[u_DP]'hu2 = .inj b t₁ t₂ (φ_src c_TD) := by
        simpa [hφu] using hnd_eq.symm
      rw [hnd₂] at hwt_u
      simp only [PolyF.applyNorm_sum,
        NormTy.sum.injEq] at hwt_u
      have hc_lt : c_TD < H_src_TD.len :=
        Nat.lt_trans (H_src_TD.acyclic u_TD hu1 c_TD (by simp [hnd₁])) hu1
      have hc_mem : c_TD ∈ H_src_TD.reach u_TD := by
        rw [H_src_TD.reach_eq hu1, hnd₁]
        exact Finset.mem_insert_of_mem (H_src_TD.mem_reach_self hc_lt)
      have hhom_c := hhom_u.of_mem_reach hc_mem
      have hu_cur : u_TD < H_cur_TD.len := Nat.lt_of_lt_of_le hu1 hp_src_TD.len_le
      have hc_cur : c_TD < H_cur_TD.len := Nat.lt_of_lt_of_le hc_lt hp_src_TD.len_le
      have hnd_cur : H_cur_TD.nodes[u_TD]? = some (.inj b t₁ t₂ c_TD) := by
        rw [hp_src_TD.getElem?_eq hu1, List.getElem?_eq_getElem hu1, hnd₁]
      set θ' := θ_t.extend base u_TD
      have hθ'_ag : ∀ x ∈ (Expr.lam z e₀).fv, θ'.lookup x = θ_t.lookup x := fun x hx ↦ by
        have hlt_x : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
        simp [θ', Nat.ne_of_lt hlt_x]
      cases b with
      | true =>
        simp only [↓reduceIte] at hwt_u
        obtain ⟨⟨rfl, rfl⟩, hc_ty⟩ := hwt_u
        have hch_u_TD : H_src_TD.polyIdChildren (.sum F₁ F₂) u_TD =
            H_src_TD.polyIdChildren F₁ c_TD := by
          conv_lhs => rw [Heap.polyIdChildren_sum]
          rw [List.getElem?_eq_getElem hu1, hnd₁]
        have hch_u_DP : H_src_DP.polyIdChildren (.sum F₁ F₂) u_DP =
            H_src_DP.polyIdChildren F₁ (φ_src c_TD) := by
          conv_lhs => rw [Heap.polyIdChildren_sum]
          rw [List.getElem?_eq_getElem hu2, hnd₂]
        have hm₁ : ∀ q ∈ H_src_DP.polyIdChildren F₁ (φ_src c_TD), H_bef_DP.HasType (memo_bef q) γ :=
          fun q hq ↦ hmemo_ty q (by rw [hch_u_DP]; exact hq)
        obtain ⟨H_pre_DP, r₁_DP, ha₁, hp_pre, ht₁_DP, _, _⟩ :=
          H_src_DP.applyPHeap_spec hp_src_DP hc_ty hm₁
        have hr₁_pre := ht₁_DP.lt_len
        have happ_eq : H_src_DP.applyPHeap (.sum F₁ F₂) γ memo_bef u_DP H_bef_DP =
            some (H_pre_DP.push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP)
              (children_inj_lt hr₁_pre), H_pre_DP.len) := by
          rw [Heap.applyPHeap_sum]
          rw [List.getElem?_eq_getElem hu2, hnd₂]; dsimp only
          rw [ha₁]; simp [hr₁_pre]
        rw [happ_eq] at happ
        injection happ with heq; injection heq with hH_arg hr_arg
        subst hH_arg; subst hr_arg
        set θ'' := θ'.extend (base + 1) c_TD
        have hθ''_ag : ∀ x ∈ (Expr.lam z e₀).fv, θ''.lookup x = θ_t.lookup x := fun x hx ↦ by
          have hlt_x : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
          have hne1 : x ≠ base + 1 := by omega
          rw [Env.lookup_extend_ne _ hne1, hθ'_ag x hx]
        have hvar : EvalTD (.var (base + 1)) θ'' H_cur_TD c_TD H_cur_TD 1 :=
          .var (by simp [θ'']) hc_cur
        obtain ⟨r₁_TD, H_pre_TD, c₁_app, φ₁, hev₁, hφ₁_ag, hφ₁_r₁, hhom₁, hlb₁, hub₁⟩ :=
          ih₁ (base + 3) (by omega) hp_src_TD hp_src_DP hagree_src rfl hhom_c hc_ty hm₁ ha₁ hvar
            (fun v_TD hv v_var θ_r H_r φ_r hp_r hθ_r hφ_s hφ_c hlu ↦
              hrec v_TD (by rw [hch_u_TD]; exact hv) v_var θ_r H_r φ_r hp_r
                (fun x hx ↦ by rw [hθ_r x hx, hθ''_ag x hx]) hφ_s hφ_c hlu)
        have hr₁_TD := hhom₁.lt_len
        set nd_TD := VNode.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_TD
        have hnd_map : nd_TD.mapChildren φ₁ =
            VNode.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP := by
          simp [nd_TD, hφ₁_r₁]
        have hhom_push : IsHomAt (H_pre_TD.push nd_TD (children_inj_lt hr₁_TD))
            (H_pre_DP.push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP)
              (children_inj_lt hr₁_pre))
            (Function.update φ₁ H_pre_TD.len H_pre_DP.len) H_pre_TD.len := by
          have hch₂ : ∀ c ∈ (nd_TD.mapChildren φ₁).children, c < H_pre_DP.len := by
            rw [hnd_map]; exact children_inj_lt hr₁_pre
          have hsub : ∀ c ∈ nd_TD.children, IsHomAt H_pre_TD H_pre_DP φ₁ c := by
            intro c hc; simp only [nd_TD, VNode.children_inj,
              List.mem_singleton] at hc
            subst hc; exact hhom₁
          simpa [hnd_map] using IsHomAt.push nd_TD (children_inj_lt hr₁_TD) hch₂ hsub
        refine ⟨H_pre_TD.len, H_pre_TD.push nd_TD (children_inj_lt hr₁_TD),
          1 + c_arg + (1 + 1 + (1 + c₁_app)), Function.update φ₁ H_pre_TD.len H_pre_DP.len,
          .app he_arg (.case (.var (by simp) hu_cur) hnd_cur (.inj hev₁ hr₁_TD)),
          ?_, by simp, hhom_push, ?_, ?_⟩
        · intro x hx
          have hx_pre : x < H_pre_TD.len := Nat.lt_of_lt_of_le hx hev₁.prefix_le.len_le
          rw [Function.update_of_ne (Nat.ne_of_lt hx_pre), hφ₁_ag x hx]
        · rw [hch_u_DP]; omega
        · intro hQ hdeg
          simp only [PolyF.degree_sum,
            Nat.max_le] at hdeg
          have h1 := hub₁ hQ hdeg.1
          rw [hch_u_DP]; simp only [liftCostBound]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hwt_u
        obtain ⟨⟨rfl, rfl⟩, hc_ty⟩ := hwt_u
        have hch_u_TD : H_src_TD.polyIdChildren (.sum F₁ F₂) u_TD =
            H_src_TD.polyIdChildren F₂ c_TD := by
          conv_lhs => simp only [Heap.polyIdChildren_prod, Heap.polyIdChildren_sum]
          rw [List.getElem?_eq_getElem hu1, hnd₁]
        have hch_u_DP : H_src_DP.polyIdChildren (.sum F₁ F₂) u_DP =
            H_src_DP.polyIdChildren F₂ (φ_src c_TD) := by
          conv_lhs => simp only [Heap.polyIdChildren_prod, Heap.polyIdChildren_sum]
          rw [List.getElem?_eq_getElem hu2, hnd₂]
        have hm₂ : ∀ q ∈ H_src_DP.polyIdChildren F₂ (φ_src c_TD), H_bef_DP.HasType (memo_bef q) γ :=
          fun q hq ↦ hmemo_ty q (by rw [hch_u_DP]; exact hq)
        obtain ⟨H_pre_DP, r₁_DP, ha₂, hp_pre, ht₁_DP, _, _⟩ :=
          H_src_DP.applyPHeap_spec hp_src_DP hc_ty hm₂
        have hr₁_pre := ht₁_DP.lt_len
        have happ_eq : H_src_DP.applyPHeap (.sum F₁ F₂) γ memo_bef u_DP H_bef_DP =
            some (H_pre_DP.push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP)
              (children_inj_lt hr₁_pre), H_pre_DP.len) := by
          simp only [Heap.applyPHeap_sum]
          rw [List.getElem?_eq_getElem hu2, hnd₂]; dsimp only
          rw [ha₂]; simp [hr₁_pre]
        rw [happ_eq] at happ
        injection happ with heq; injection heq with hH_arg hr_arg
        subst hH_arg; subst hr_arg
        set θ'' := θ'.extend (base + 2) c_TD
        have hθ''_ag : ∀ x ∈ (Expr.lam z e₀).fv, θ''.lookup x = θ_t.lookup x := fun x hx ↦ by
          have hlt_x : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
          have hne2 : x ≠ base + 2 := by omega
          rw [Env.lookup_extend_ne _ hne2, hθ'_ag x hx]
        have hvar : EvalTD (.var (base + 2)) θ'' H_cur_TD c_TD H_cur_TD 1 :=
          .var (by simp [θ'']) hc_cur
        obtain ⟨r₁_TD, H_pre_TD, c₁_app, φ₁, hev₁, hφ₁_ag, hφ₁_r₁, hhom₁, hlb₁, hub₁⟩ :=
          ih₂ (base + 3 + F₁.binderSpan) (by omega) hp_src_TD hp_src_DP hagree_src rfl hhom_c hc_ty
            hm₂ ha₂ hvar
            (fun v_TD hv v_var θ_r H_r φ_r hp_r hθ_r hφ_s hφ_c hlu ↦
              hrec v_TD (by rw [hch_u_TD]; exact hv) v_var θ_r H_r φ_r hp_r
                (fun x hx ↦ by rw [hθ_r x hx, hθ''_ag x hx]) hφ_s hφ_c hlu)
        have hr₁_TD := hhom₁.lt_len
        set nd_TD := VNode.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_TD
        have hnd_map : nd_TD.mapChildren φ₁ =
            VNode.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP := by
          simp [nd_TD, hφ₁_r₁]
        have hhom_push : IsHomAt (H_pre_TD.push nd_TD (children_inj_lt hr₁_TD))
            (H_pre_DP.push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_DP)
              (children_inj_lt hr₁_pre))
            (Function.update φ₁ H_pre_TD.len H_pre_DP.len) H_pre_TD.len := by
          have hch₂ : ∀ c ∈ (nd_TD.mapChildren φ₁).children, c < H_pre_DP.len := by
            rw [hnd_map]; exact children_inj_lt hr₁_pre
          have hsub : ∀ c ∈ nd_TD.children, IsHomAt H_pre_TD H_pre_DP φ₁ c := by
            intro c hc; simp only [nd_TD, VNode.children_inj,
              List.mem_singleton] at hc
            subst hc; exact hhom₁
          simpa [hnd_map] using IsHomAt.push nd_TD (children_inj_lt hr₁_TD) hch₂ hsub
        refine ⟨H_pre_TD.len, H_pre_TD.push nd_TD (children_inj_lt hr₁_TD),
          1 + c_arg + (1 + 1 + (1 + c₁_app)), Function.update φ₁ H_pre_TD.len H_pre_DP.len,
          .app he_arg (.case (.var (by simp) hu_cur) hnd_cur (.inj hev₁ hr₁_TD)),
          ?_, by simp, hhom_push, ?_, ?_⟩
        · intro x hx
          have hx_pre : x < H_pre_TD.len := Nat.lt_of_lt_of_le hx hev₁.prefix_le.len_le
          rw [Function.update_of_ne (Nat.ne_of_lt hx_pre), hφ₁_ag x hx]
        · rw [hch_u_DP]; omega
        · intro hQ hdeg
          simp only [PolyF.degree_sum,
            Nat.max_le] at hdeg
          have h1 := hub₁ hQ hdeg.2
          rw [hch_u_DP]; simp only [liftCostBound]; omega
    | _ =>
      subst hφu
      rw [hnd₁] at hnd_eq
      rw [← hnd_eq] at hwt_u
      simp at hwt_u

/-- Unified TD/DP homomorphism and cost comparison theorem for every well-typed `S₁⁻` expression:
proves simultaneously `EvalTD` existence, bisimilarity with `EvalDP`, `c_DP ≤ c_TD` (for all terms),
and `c_TD ≤ K * c_DP` whenever every `fold` in `e` is sequential. -/
theorem evalDP_to_evalTD_hom {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {H₁ H₂ H₂' : Heap} {θ₁ θ₂ : Env} {φ : ℕ → ℕ} {r₂ c₂ : ℕ},
        Env.WellTyped H₂ Γ θ₂ →
        EnvHomOn H₁ H₂ φ θ₁ θ₂ e.fv →
        EvalDP e θ₂ H₂ r₂ H₂' c₂ →
        ∃ r₁ H₁' c₁ φ',
          EvalTD e θ₁ H₁ r₁ H₁' c₁ ∧
          (∀ v < H₁.len, φ' v = φ v) ∧
          φ' r₁ = r₂ ∧
          IsHomAt H₁' H₂' φ' r₁ ∧
          c₂ ≤ c₁ ∧
          (e.allFoldsSequential = true → c₁ ≤ K * c₂) := by
  suffices hgen : ∀ {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}, HasTypeS1 Γ e τ →
      match τ with
      | .ground _ =>
        ∃ K : ℕ, 1 ≤ K ∧
          ∀ {H₁ H₂ H₂' : Heap} {θ₁ θ₂ : Env} {φ : ℕ → ℕ} {r₂ c₂ : ℕ},
            Env.WellTyped H₂ Γ θ₂ →
            EnvHomOn H₁ H₂ φ θ₁ θ₂ e.fv →
            EvalDP e θ₂ H₂ r₂ H₂' c₂ →
            ∃ r₁ H₁' c₁ φ',
              EvalTD e θ₁ H₁ r₁ H₁' c₁ ∧
              (∀ v < H₁.len, φ' v = φ v) ∧
              φ' r₁ = r₂ ∧
              IsHomAt H₁' H₂' φ' r₁ ∧
              c₂ ≤ c₁ ∧
              (e.allFoldsSequential = true → c₁ ≤ K * c₂)
      | .arrow γ₁ _ =>
        ∃ x body K, e = .lam x body ∧ 1 ≤ K ∧
          ∀ {H₁ H₂ H₂' : Heap} {θ₁ θ₂ : Env} {φ : ℕ → ℕ} {r₁_a r₂_a r₂ c₂ : ℕ},
            Env.WellTyped H₂ Γ θ₂ → H₂.HasType r₂_a γ₁ →
            EnvHomOn H₁ H₂ φ θ₁ θ₂ (body.fv.erase x) →
            φ r₁_a = r₂_a → IsHomAt H₁ H₂ φ r₁_a →
            EvalDP body (θ₂.extend x r₂_a) H₂ r₂ H₂' c₂ →
            ∃ r₁ H₁' c₁ φ',
              EvalTD body (θ₁.extend x r₁_a) H₁ r₁ H₁' c₁ ∧
              (∀ v < H₁.len, φ' v = φ v) ∧
              φ' r₁ = r₂ ∧
              IsHomAt H₁' H₂' φ' r₁ ∧
              c₂ ≤ c₁ ∧
              (body.allFoldsSequential = true → c₁ ≤ K * c₂) by
    exact hgen ht
  intro Γ e τ hder
  induction hder with
  | @var _ x _ _ _ =>
    refine ⟨1, le_refl 1, fun _ hhom he ↦ ?_⟩
    cases he with
    | var hlu₂ _ =>
      obtain ⟨r₁, r₂', hlu₁, hlu₂', hφ, hhr⟩ := hhom x (by simp)
      rw [hlu₂] at hlu₂'; injection hlu₂' with hreq; subst hreq
      exact ⟨r₁, _, 1, _, .var hlu₁ hhr.lt_len, fun _ _ ↦ rfl, hφ, hhr, le_refl 1, fun _ ↦ by omega⟩
  | @lam _ x γ₁ γ₀ body _ _ ih =>
    obtain ⟨K, hK, hbody⟩ := ih
    exact ⟨x, body, K, rfl, hK, fun hwt hr₂ hhom hφ hr₁ he ↦
      hbody (hwt.extend x hr₂) (hhom.extend hφ hr₁) he⟩
  | @app _ _ _ _ _ _ ha ihf iha =>
    obtain ⟨x, body, K₀, rfl, hK₀, hfn⟩ := ihf
    obtain ⟨K₁, hK₁, ha_ih⟩ := iha
    refine ⟨max K₀ K₁, le_trans hK₀ (le_max_left _ _), fun hwt hhom he ↦ ?_⟩
    cases he with
    | app h₁ h₂ =>
      have ht₁ := EvalDP.hasType_S1 ha hwt h₁
      obtain ⟨r₁, H₁a, c₁, φ₁, he₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
        ha_ih hwt (hhom.mono (by intro y hy; simp [hy]) (Heap.prefix_refl _)
          (Heap.prefix_refl _) (fun _ _ ↦ rfl)) h₁
      have hhom_b : EnvHomOn H₁a _ φ₁ _ _ (body.fv.erase x) :=
        hhom.mono (by intro y hy; simp [Finset.mem_erase.mp hy])
          he₁.prefix_le h₁.prefix_le hφ₁
      obtain ⟨r, H₁b, c₂', φ₂, he₂, hφ₂, hφ₂_r, hh₂, hle₂, hub₂⟩ :=
        hfn (hwt.mono h₁.prefix_le) ht₁ hhom_b hφ₁_r hh₁ h₂
      refine ⟨r, H₁b, 1 + c₁ + c₂', φ₂, .app he₁ he₂,
        fun v hv ↦ by rw [hφ₂ v (Nat.lt_of_lt_of_le hv he₁.prefix_le.len_le), hφ₁ v hv],
        hφ₂_r, hh₂, by omega, fun hseq ↦ ?_⟩
      simp only [Expr.allFoldsSequential_lam,
        Expr.allFoldsSequential_app,
        Bool.and_eq_true] at hseq
      have hb1 := hub₁ hseq.2
      have hb2 := hub₂ hseq.1
      have hM0 : K₀ ≤ max K₀ K₁ := le_max_left _ _
      have hM1 : K₁ ≤ max K₀ K₁ := le_max_right _ _
      have hMge : 1 ≤ max K₀ K₁ := le_trans hK₀ hM0
      nlinarith
  | unit =>
    refine ⟨1, le_refl 1, fun {H₁ H₂ _} {_ _ φ _ _} _ _ he ↦ ?_⟩
    cases he with
    | unit =>
      refine ⟨H₁.len, H₁.push .unit (children_unit_lt' H₁), 1,
        Function.update φ H₁.len H₂.len, .unit,
        fun v hv ↦ Function.update_of_ne (Nat.ne_of_lt hv) _ _,
        by simp, ?_, le_refl 1, fun _ ↦ by omega⟩
      exact IsHomAt.push .unit (children_unit_lt' H₁) (children_unit_lt' H₂)
        (fun _ hc ↦ by simp at hc)
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨K₁, hK₁, ih₁'⟩ := ih₁
    obtain ⟨K₂, hK₂, ih₂'⟩ := ih₂
    refine ⟨max K₁ K₂, le_trans hK₁ (le_max_left _ _), fun hwt hhom he ↦ ?_⟩
    cases he with
    | @pair _ _ _ _ r₂a H₂a c₂a r₂b H₂b c₂b h₁ h₂ hr₂a hr₂b =>
      obtain ⟨r₁a, H₁a, c₁a, φ₁, he₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
        ih₁' hwt (hhom.mono (by intro y hy; simp [hy]) (Heap.prefix_refl _)
          (Heap.prefix_refl _) (fun _ _ ↦ rfl)) h₁
      obtain ⟨r₁b, H₁b, c₁b, φ₂, he₂, hφ₂, hφ₂_r, hh₂, hle₂, hub₂⟩ :=
        ih₂' (hwt.mono h₁.prefix_le)
          (hhom.mono (by intro y hy; simp [hy]) he₁.prefix_le h₁.prefix_le hφ₁) h₂
      have hh₁' : IsHomAt H₁b H₂b φ₂ r₁a :=
        ((hh₁.congr_map hφ₂).mono_left he₂.prefix_le).mono_right h₂.prefix_le
      have hφ₂_ra : φ₂ r₁a = r₂a := by rw [hφ₂ r₁a hh₁.lt_len, hφ₁_r]
      have hr₁a := hh₁'.lt_len
      have hr₁b := hh₂.lt_len
      set nd₁ := VNode.pair (H₁b.nodeTy r₁a) (H₁b.nodeTy r₁b) r₁a r₁b
      have hnd_map : nd₁.mapChildren φ₂ = VNode.pair (H₂b.nodeTy r₂a) (H₂b.nodeTy r₂b) r₂a r₂b := by
        simp [nd₁, hh₁'.nodeTy_eq, hh₂.nodeTy_eq, hφ₂_ra, hφ₂_r]
      have hhom_push : IsHomAt (H₁b.push nd₁ (children_pair_lt hr₁a hr₁b))
          (H₂b.push (.pair (H₂b.nodeTy r₂a) (H₂b.nodeTy r₂b) r₂a r₂b)
            (children_pair_lt hr₂a hr₂b))
          (Function.update φ₂ H₁b.len H₂b.len) H₁b.len := by
        have hch₂ : ∀ c ∈ (nd₁.mapChildren φ₂).children, c < H₂b.len := by
          rw [hnd_map]; exact children_pair_lt hr₂a hr₂b
        have hsub : ∀ c ∈ nd₁.children, IsHomAt H₁b H₂b φ₂ c := by
          intro c hc
          simp only [nd₁, VNode.children_pair,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hh₁'
          · exact hh₂
        simpa [hnd_map] using IsHomAt.push nd₁ (children_pair_lt hr₁a hr₁b) hch₂ hsub
      refine ⟨H₁b.len, H₁b.push nd₁ (children_pair_lt hr₁a hr₁b), 1 + c₁a + c₁b,
        Function.update φ₂ H₁b.len H₂b.len, .pair he₁ he₂ hr₁a hr₁b,
        fun v hv ↦ by
          have hv1 := Nat.lt_of_lt_of_le hv he₁.prefix_le.len_le
          have hv2 := Nat.lt_of_lt_of_le hv1 he₂.prefix_le.len_le
          rw [Function.update_of_ne (Nat.ne_of_lt hv2), hφ₂ v hv1, hφ₁ v hv],
        by simp, hhom_push, by omega, fun hseq ↦ ?_⟩
      simp only [Expr.allFoldsSequential_pair,
        Bool.and_eq_true] at hseq
      have hb1 := hub₁ hseq.1
      have hb2 := hub₂ hseq.2
      have hM1 : K₁ ≤ max K₁ K₂ := le_max_left _ _
      have hM2 : K₂ ≤ max K₁ K₂ := le_max_right _ _
      have hMge : 1 ≤ max K₁ K₂ := le_trans hK₁ hM1
      nlinarith
  | @proj _ fst _ _ _ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨K, hK, fun hwt hhom he ↦ ?_⟩
    cases he with
    | @proj _ _ _ _ r₂a H₂a _ t₁ t₂ a₂ b₂ h₁ hnd₂ =>
      obtain ⟨r₁a, H₁a, c₁, φ₁, he₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
        ih' hwt (by simpa using hhom) h₁
      have hlt1 := hh₁.lt_len
      have hlt2 := hh₁.map_lt_len
      have hnd_eq := hh₁.node_eq
      rw [List.getElem?_eq_getElem (hφ₁_r ▸ hlt2), Option.some.injEq] at hnd₂
      cases hnd₁ : H₁a.nodes[r₁a]'hlt1 with
      | pair t₁' t₂' a₁ b₁ =>
        rw [hnd₁] at hnd_eq
        have heq_nd : VNode.pair t₁' t₂' (φ₁ a₁) (φ₁ b₁) = VNode.pair t₁ t₂ a₂ b₂ := by
          simpa [hφ₁_r, hnd₂] using hnd_eq
        injection heq_nd with _ _ ha_eq hb_eq
        have ha_mem : a₁ ∈ H₁a.reach r₁a := by
          rw [H₁a.reach_eq hlt1, hnd₁]
          have hlt := Nat.lt_trans (H₁a.acyclic r₁a hlt1 a₁ (by simp [hnd₁])) hlt1
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (H₁a.mem_reach_self hlt))
        have hb_mem : b₁ ∈ H₁a.reach r₁a := by
          rw [H₁a.reach_eq hlt1, hnd₁]
          have hlt := Nat.lt_trans (H₁a.acyclic r₁a hlt1 b₁ (by simp [hnd₁])) hlt1
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (H₁a.mem_reach_self hlt))
        have hnd₁? : H₁a.nodes[r₁a]? = some (.pair t₁' t₂' a₁ b₁) := by
          rw [List.getElem?_eq_getElem hlt1, hnd₁]
        refine ⟨if fst then a₁ else b₁, H₁a, 1 + c₁, φ₁, .proj he₁ hnd₁?, hφ₁,
          by cases fst <;> assumption,
          by
            cases fst
            · exact hh₁.of_mem_reach hb_mem
            · exact hh₁.of_mem_reach ha_mem,
          by omega, fun hseq ↦ by
            have := hub₁ (by simpa using hseq); nlinarith⟩
      | _ =>
        rw [hnd₁] at hnd_eq
        simp [hφ₁_r, hnd₂] at hnd_eq
  | @inj _ left _ t₁ t₂ _ _ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨K, hK, fun hwt hhom he ↦ ?_⟩
    cases he with
    | @inj _ _ _ _ _ _ r₂a H₂a c₂a h₁ hr₂a =>
      obtain ⟨r₁a, H₁a, c₁a, φ₁, he₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
        ih' hwt (by simpa using hhom) h₁
      have hr₁a := hh₁.lt_len
      set nd₁ := VNode.inj left t₁ t₂ r₁a
      have hnd_map : nd₁.mapChildren φ₁ = VNode.inj left t₁ t₂ r₂a := by
        simp [nd₁, hφ₁_r]
      have hhom_push : IsHomAt (H₁a.push nd₁ (children_inj_lt hr₁a))
          (H₂a.push (.inj left t₁ t₂ r₂a) (children_inj_lt hr₂a))
          (Function.update φ₁ H₁a.len H₂a.len) H₁a.len := by
        have hch₂ : ∀ c ∈ (nd₁.mapChildren φ₁).children, c < H₂a.len := by
          rw [hnd_map]; exact children_inj_lt hr₂a
        have hsub : ∀ c ∈ nd₁.children, IsHomAt H₁a H₂a φ₁ c := by
          intro c hc; simp only [nd₁, VNode.children_inj,
                        List.mem_singleton] at hc
          subst hc; exact hh₁
        simpa [hnd_map] using IsHomAt.push nd₁ (children_inj_lt hr₁a) hch₂ hsub
      refine ⟨H₁a.len, H₁a.push nd₁ (children_inj_lt hr₁a), 1 + c₁a,
        Function.update φ₁ H₁a.len H₂a.len, .inj he₁ hr₁a,
        fun v hv ↦ by
          rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv he₁.prefix_le.len_le)),
            hφ₁ v hv],
        by simp, hhom_push, by omega, fun hseq ↦ by
          have := hub₁ (by simpa using hseq); nlinarith⟩
  | @case _ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ h₀ _ _ ih₀ ih₁ ih₂ =>
    obtain ⟨K₀, hK₀, ih₀'⟩ := ih₀
    obtain ⟨K₁, hK₁, ih₁'⟩ := ih₁
    obtain ⟨K₂, hK₂, ih₂'⟩ := ih₂
    refine ⟨max K₀ (max K₁ K₂), le_trans hK₀ (le_max_left _ _),
      fun {H₁ H₂ H₂'} {θ₁ θ₂ φ r₂ c₂} hwt hhom he ↦ ?_⟩
    cases he with
    | @case _ _ _ _ _ _ _ r₂₀ H₂₀ c₂₀ b t₁ t₂ a₂ _ _ c₂₁ he₀ hnd₂ he_b =>
      have ht₀ := EvalDP.hasType_S1 h₀ hwt he₀
      have hr₂₀ := ht₀.lt_len
      rw [H₂₀.hasType_eq hr₂₀] at ht₀
      rw [List.getElem?_eq_getElem hr₂₀, Option.some.injEq] at hnd₂
      rw [hnd₂] at ht₀
      obtain ⟨r₁₀, H₁₀, c₁₀, φ₀, he₁₀, hφ₀, hφ₀_r, hh₀, hle₀, hub₀⟩ :=
        ih₀' hwt (hhom.mono (by intro y hy; simp [hy]) (Heap.prefix_refl _)
          (Heap.prefix_refl _) (fun _ _ ↦ rfl)) he₀
      have hlt1 := hh₀.lt_len
      have hnd_eq := hh₀.node_eq
      cases hnd₁ : H₁₀.nodes[r₁₀]'hlt1 with
      | inj b₁ t₁' t₂' a₁ =>
        rw [hnd₁] at hnd_eq
        have heq_nd : VNode.inj b₁ t₁' t₂' (φ₀ a₁) = VNode.inj b t₁ t₂ a₂ := by
          simpa [hφ₀_r, hnd₂] using hnd_eq
        injection heq_nd with hb_eq _ _ ha_eq
        subst hb_eq
        have ha_mem : a₁ ∈ H₁₀.reach r₁₀ := by
          rw [H₁₀.reach_eq hlt1, hnd₁]
          have hlt := Nat.lt_trans (H₁₀.acyclic r₁₀ hlt1 a₁ (by simp [hnd₁])) hlt1
          exact Finset.mem_insert_of_mem (H₁₀.mem_reach_self hlt)
        have hh_a := hh₀.of_mem_reach ha_mem
        have hnd₁? : H₁₀.nodes[r₁₀]? = some (.inj b₁ t₁' t₂' a₁) := by
          rw [List.getElem?_eq_getElem hlt1, hnd₁]
        cases b₁ with
        | true =>
          simp only [↓reduceIte, NormTy.sum.injEq] at ht₀ he_b
          have hhom₁ : EnvHomOn H₁₀ H₂₀ φ₀ (θ₁.extend x₁ a₁) (θ₂.extend x₁ a₂) e₁.fv := by
            intro y hy
            by_cases hyx : y = x₁
            · subst hyx; exact ⟨a₁, a₂, by simp, by simp, ha_eq, hh_a⟩
            · obtain ⟨r₁y, r₂y, hl1, hl2, hφy, hhy⟩ :=
                hhom y (by simp [hy, hyx])
              exact ⟨r₁y, r₂y, by rw [Env.lookup_extend_ne _ hyx, hl1],
                by rw [Env.lookup_extend_ne _ hyx, hl2],
                by rw [hφ₀ r₁y hhy.lt_len, hφy],
                ((hhy.congr_map hφ₀).mono_left he₁₀.prefix_le).mono_right he₀.prefix_le⟩
          obtain ⟨r₁, H₁₁, c₁₁, φ₁, he₁₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
            ih₁' ((hwt.mono he₀.prefix_le).extend x₁ (ht₀.1.1 ▸ ht₀.2)) hhom₁ he_b
          refine ⟨r₁, H₁₁, 1 + c₁₀ + c₁₁, φ₁, .case he₁₀ hnd₁? he₁₁,
            fun v hv ↦ by rw [hφ₁ v (Nat.lt_of_lt_of_le hv he₁₀.prefix_le.len_le), hφ₀ v hv],
            hφ₁_r, hh₁, by omega, fun hseq ↦ ?_⟩
          simp only [Expr.allFoldsSequential_case,
            Bool.and_eq_true] at hseq
          have hb0 := hub₀ hseq.1.1
          have hb1 := hub₁ hseq.1.2
          have hM0 : K₀ ≤ max K₀ (max K₁ K₂) := le_max_left _ _
          have hM1 : K₁ ≤ max K₀ (max K₁ K₂) := le_trans (le_max_left _ _) (le_max_right _ _)
          have hMge : 1 ≤ max K₀ (max K₁ K₂) := le_trans hK₀ hM0
          nlinarith
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, NormTy.sum.injEq] at ht₀ he_b
          have hhom₂ : EnvHomOn H₁₀ H₂₀ φ₀ (θ₁.extend x₂ a₁) (θ₂.extend x₂ a₂) e₂.fv := by
            intro y hy
            by_cases hyx : y = x₂
            · subst hyx; exact ⟨a₁, a₂, by simp, by simp, ha_eq, hh_a⟩
            · obtain ⟨r₁y, r₂y, hl1, hl2, hφy, hhy⟩ :=
                hhom y (by simp [hy, hyx])
              exact ⟨r₁y, r₂y, by rw [Env.lookup_extend_ne _ hyx, hl1],
                by rw [Env.lookup_extend_ne _ hyx, hl2],
                by rw [hφ₀ r₁y hhy.lt_len, hφy],
                ((hhy.congr_map hφ₀).mono_left he₁₀.prefix_le).mono_right he₀.prefix_le⟩
          obtain ⟨r₁, H₁₁, c₁₁, φ₁, he₁₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
            ih₂' ((hwt.mono he₀.prefix_le).extend x₂ (ht₀.1.2 ▸ ht₀.2)) hhom₂ he_b
          refine ⟨r₁, H₁₁, 1 + c₁₀ + c₁₁, φ₁, .case he₁₀ hnd₁? he₁₁,
            fun v hv ↦ by rw [hφ₁ v (Nat.lt_of_lt_of_le hv he₁₀.prefix_le.len_le), hφ₀ v hv],
            hφ₁_r, hh₁, by omega, fun hseq ↦ ?_⟩
          simp only [Expr.allFoldsSequential_case,
            Bool.and_eq_true] at hseq
          have hb0 := hub₀ hseq.1.1
          have hb2 := hub₁ hseq.2
          have hM0 : K₀ ≤ max K₀ (max K₁ K₂) := le_max_left _ _
          have hM2 : K₂ ≤ max K₀ (max K₁ K₂) := le_trans (le_max_right _ _) (le_max_right _ _)
          have hMge : 1 ≤ max K₀ (max K₁ K₂) := le_trans hK₀ hM0
          nlinarith
      | _ =>
        rw [hnd₁] at hnd_eq
        simp [hφ₀_r, hnd₂] at hnd_eq
  | @constr _ P _ _ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨K, hK, fun hwt hhom he ↦ ?_⟩
    cases he with
    | @constr _ _ _ _ r₂a H₂a c₂a h₁ hr₂a =>
      obtain ⟨r₁a, H₁a, c₁a, φ₁, he₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
        ih' hwt (by simpa using hhom) h₁
      have hr₁a := hh₁.lt_len
      set nd₁ := VNode.constr P r₁a
      have hnd_map : nd₁.mapChildren φ₁ = VNode.constr P r₂a := by
        simp [nd₁, hφ₁_r]
      have hhom_push : IsHomAt (H₁a.push nd₁ (children_constr_lt hr₁a))
          (H₂a.push (.constr P r₂a) (children_constr_lt hr₂a))
          (Function.update φ₁ H₁a.len H₂a.len) H₁a.len := by
        have hch₂ : ∀ c ∈ (nd₁.mapChildren φ₁).children, c < H₂a.len := by
          rw [hnd_map]; exact children_constr_lt hr₂a
        have hsub : ∀ c ∈ nd₁.children, IsHomAt H₁a H₂a φ₁ c := by
          intro c hc; simp only [nd₁,
                        VNode.children_constr, List.mem_singleton] at hc
          subst hc; exact hh₁
        simpa [hnd_map] using IsHomAt.push nd₁ (children_constr_lt hr₁a) hch₂ hsub
      refine ⟨H₁a.len, H₁a.push nd₁ (children_constr_lt hr₁a), 1 + c₁a,
        Function.update φ₁ H₁a.len H₂a.len, .constr he₁ hr₁a,
        fun v hv ↦ by
          rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv he₁.prefix_le.len_le)),
            hφ₁ v hv],
        by simp, hhom_push, by omega, fun hseq ↦ by
          have := hub₁ (by simpa using hseq); nlinarith⟩
  | @destr _ P _ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨K, hK, fun {H₁ H₂ H₂'} {θ₁ θ₂ φ r₂ c₂} hwt hhom he ↦ ?_⟩
    cases he with
    | @destr _ _ _ _ r₂a _ _ _ h₁ hnd₂ =>
      obtain ⟨r₁a, H₁a, c₁, φ₁, he₁, hφ₁, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
        ih' hwt (by simpa using hhom) h₁
      have hlt1 := hh₁.lt_len
      have hlt2 := hh₁.map_lt_len
      have hnd_eq := hh₁.node_eq
      rw [List.getElem?_eq_getElem (hφ₁_r ▸ hlt2), Option.some.injEq] at hnd₂
      cases hnd₁ : H₁a.nodes[r₁a]'hlt1 with
      | constr P' a₁ =>
        rw [hnd₁] at hnd_eq
        have heq_nd : VNode.constr P' (φ₁ a₁) = VNode.constr P r₂ := by
          simpa [hφ₁_r, hnd₂] using hnd_eq
        injection heq_nd with hP_eq ha_eq
        subst hP_eq
        have ha_mem : a₁ ∈ H₁a.reach r₁a := by
          rw [H₁a.reach_eq hlt1, hnd₁]
          have hlt := Nat.lt_trans (H₁a.acyclic r₁a hlt1 a₁ (by simp [hnd₁])) hlt1
          exact Finset.mem_insert_of_mem (H₁a.mem_reach_self hlt)
        have hnd₁? : H₁a.nodes[r₁a]? = some (.constr P' a₁) := by
          rw [List.getElem?_eq_getElem hlt1, hnd₁]
        refine ⟨a₁, H₁a, 1 + c₁, φ₁, .destr he₁ hnd₁?, hφ₁, ha_eq, hh₁.of_mem_reach ha_mem,
          by omega, fun hseq ↦ by
            have := hub₁ (by simpa using hseq); nlinarith⟩
      | _ =>
        rw [hnd₁] at hnd_eq
        simp [hφ₁_r, hnd₂] at hnd_eq
  | @fold Γ₀ P z e₀ e₁ γ _ hstep he₁ ih₀ ih₁ =>
    obtain ⟨z', e₀', K₀, heq, hK₀, hfn⟩ := ih₀
    injection heq with hz he₀'
    subst hz; subst he₀'
    obtain ⟨K₁, hK₁, ih₁'⟩ := ih₁
    let K_tot := 5 + liftCostBound P + K₀ + K₁
    refine ⟨K_tot, by omega, fun {H₁ H₂ H₂'} {θ₁ θ₂ φ r₂_res c₂_tot} hwt hhom he ↦ ?_⟩
    cases he with
    | @fold _ _ _ _ _ _ _ r₂ H₂_1 c₂_1 memo H₂_fin c₂_fold h₁ hfold hr₂ =>
      have ht₁ := EvalDP.hasType_S1 he₁ hwt h₁
      have hstep_body : HasTypeS1 (Γ₀.extend z (P.applyNorm γ)) e₀ (.ground γ) := by
        cases hstep with | lam _ hb => exact hb
      obtain ⟨stepCost, hsum_fold, hall_dp⟩ :=
        EvalDPFold.decomp_typed hfold (sort_pairwise_lt _) ht₁ (Heap.prefix_refl _)
          (fun w hw ↦ (Finset.mem_sort _).mp hw)
          (fun u hu hnot ↦ absurd ((Finset.mem_sort _).mpr hu) hnot)
          (fun hp_c harg hev ↦ EvalDP.hasType_S1 hstep_body
            ((hwt.mono (Heap.prefix_trans h₁.prefix_le hp_c)).extend z harg) hev)
      have hfold_sum : c₂_fold = (H₂_1.recNodes P r₂).sum (fun w ↦ 1 + stepCost w) := by
        rw [hsum_fold, sum_sort_eq]
      obtain ⟨r₁, H₁_1, c₁_1, φ₁, he₁_td, hφ₁_ag, hφ₁_r, hh₁, hle₁, hub₁⟩ :=
        ih₁' hwt (hhom.mono (by intro y hy; simp [hy]) (Heap.prefix_refl _)
          (Heap.prefix_refl _) (fun _ _ ↦ rfl)) h₁
      have hwt₁ := hwt.mono h₁.prefix_le
      have hhom_step : EnvHomOn H₁_1 H₂_1 φ₁ θ₁ θ₂ (e₀.fv.erase z) :=
        hhom.mono (by intro y hy; simp [Finset.mem_erase.mp hy])
          he₁_td.prefix_le h₁.prefix_le hφ₁_ag
      have hspec := H₂_1.recNodes_spec ht₁
      let lb : ℕ → ℕ := fun w ↦ 1 + stepCost w
      let ub : ℕ → ℕ := fun w ↦ 5 + liftCostBound P + K₀ * stepCost w
      -- Strong induction on `u_TD < H₁_1.len` with `φ₁ u_TD ∈ H₂_1.recNodes P r₂`:
      have hrec_td : ∀ u_TD,
          IsHomAt H₁_1 H₂_1 φ₁ u_TD →
          φ₁ u_TD ∈ H₂_1.recNodes P r₂ →
          ∀ (e_arg : Expr) (θ_c : Env) (H_t H_c : Heap) (c_arg : ℕ) (φ_c : ℕ → ℕ),
            H₁_1.Prefix H_c →
            (∀ x ∈ (Expr.lam z e₀).fv, θ_c.lookup x = θ₁.lookup x) →
            (∀ x < H₁_1.len, φ_c x = φ₁ x) →
            EvalTD e_arg θ_c H_t u_TD H_c c_arg →
            ∃ r_u H_u c_u φ_u,
              EvalTD (.fold P γ (.lam z e₀) e_arg) θ_c H_t r_u H_u c_u ∧
              (∀ x < H_c.len, φ_u x = φ_c x) ∧
              φ_u r_u = memo (φ₁ u_TD) ∧
              IsHomAt H_u H₂' φ_u r_u ∧
              1 + c_arg + (H₂_1.recNodes P (φ₁ u_TD)).sum lb ≤ c_u ∧
              (P.degree ≤ 1 → e₀.allFoldsSequential = true →
                c_u ≤ c_arg + 4 + liftCostBound P + K₀ * stepCost (φ₁ u_TD) +
                  ((H₂_1.recNodes P (φ₁ u_TD)).erase (φ₁ u_TD)).sum ub) := by
        intro u_TD
        induction u_TD using Nat.strong_induction_on with
        | ind u_TD ihu =>
          intro hhom_u hu_mem e_arg θ_c H_t H_c c_arg φ_c hp_c hθ_c hφ_c he_arg
          set w := φ₁ u_TD
          obtain ⟨hw_ty, c_w', hnd_w', hch_spec⟩ := hspec w hu_mem
          obtain ⟨c_w, H_bef, H_arg, H_next, r_arg, r_w, memo_bef,
            hp_bef, hp_next, hnd_w, hcw_ty, hmb, hmc, happ, ht_arg, hstep_ev, hmw⟩ :=
            hall_dp w ((Finset.mem_sort _).mpr hu_mem)
          have hcw_eq : c_w' = c_w := by
            rw [hnd_w'] at hnd_w; injection hnd_w with h1; injection h1
          subst c_w'
          have hu1 := hhom_u.lt_len
          have hw_lt := hw_ty.lt_len
          have hnd_eq := hhom_u.node_eq
          rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd_w
          cases hnd_u : H₁_1.nodes[u_TD]'hu1 with
          | constr P' c_u =>
            rw [hnd_u] at hnd_eq
            have heq_nd : VNode.constr P' (φ₁ c_u) = VNode.constr P c_w := by
              simpa [w, hnd_w] using hnd_eq
            injection heq_nd with hP_eq hc_eq
            subst hP_eq
            have hcu_lt : c_u < u_TD := H₁_1.acyclic u_TD hu1 c_u (by simp [hnd_u])
            have hcu_mem : c_u ∈ H₁_1.reach u_TD := by
              rw [H₁_1.reach_eq hu1, hnd_u]
              exact Finset.mem_insert_of_mem (H₁_1.mem_reach_self (Nat.lt_trans hcu_lt hu1))
            have hhom_cu := hhom_u.of_mem_reach hcu_mem
            have hnd_c : H_c.nodes[u_TD]? = some (.constr P' c_u) := by
              rw [hp_c.getElem?_eq hu1, List.getElem?_eq_getElem hu1, hnd_u]
            have hdestr : EvalTD (.destr P' e_arg) θ_c H_t c_u H_c (1 + c_arg) :=
              .destr he_arg hnd_c
            obtain ⟨r_arg_TD, H_arg_TD, c_lift, φ_arg, hev_lift, hφ_arg_ag, hφ_arg_r,
              hhom_arg, hlb_lift, hub_lift⟩ :=
              evalTD_liftPTyped_hom P' P' γ z e₀ (Expr.lam z e₀).varBound (le_refl _)
                (P_ub := P'.degree ≤ 1 ∧ e₀.allFoldsSequential = true) (lb := lb) (ub := ub)
                hp_c hp_bef hφ_c hc_eq hhom_cu hcw_ty hmc happ hdestr
                (fun v_TD hv v_var θ_r H_r φ_r hp_r hθ_r hφ_s hφ_cr hlu_r ↦ by
                  have hv_lt_cu : v_TD ≤ c_u :=
                    H₁_1.reach_le (H₁_1.polyIdChildren_subset_reach P' (Nat.lt_trans hcu_lt hu1) hv)
                  have hv_lt : v_TD < u_TD := Nat.lt_of_le_of_lt hv_lt_cu hcu_lt
                  have hv_hom : IsHomAt H₁_1 H₂_1 φ₁ v_TD :=
                    hhom_cu.of_mem_reach
                      (H₁_1.polyIdChildren_subset_reach P' (Nat.lt_trans hcu_lt hu1) hv)
                  have hφv_ch : φ₁ v_TD ∈ H₂_1.polyIdChildren P' c_w := by
                    rw [← hc_eq, ← hhom_cu.polyIdChildren_image P']
                    exact Finset.mem_image_of_mem φ₁ hv
                  obtain ⟨hφv_lt, hφv_mem⟩ := hch_spec (φ₁ v_TD) hφv_ch
                  have hv_len : v_TD < H_r.len :=
                    Nat.lt_of_lt_of_le hv_hom.lt_len (Heap.prefix_trans hp_c hp_r).len_le
                  obtain ⟨r_v, H_r', c_v, φ_r', hev_v, hφv_ag, hφv_r, hhv, hlb_v, hub_v⟩ :=
                    ihu v_TD hv_lt hv_hom hφv_mem (.var v_var) θ_r H_r H_r 1 φ_r
                      (Heap.prefix_trans hp_c hp_r)
                      (fun x hx ↦ by rw [hθ_r x hx, hθ_c x hx]) hφ_s (.var hlu_r hv_len)
                  have hφv_mb : φ_r' r_v = memo_bef (φ₁ v_TD) := by
                    rw [hφv_r, ← hmb (φ₁ v_TD) hφv_lt]
                  have hhv_bef : IsHomAt H_r' H_bef φ_r' r_v := by
                    have hp_arg_only := (Heap.applyPHeap_prefix_only happ).1
                    have hp_bef_fin := Heap.prefix_trans
                      (Heap.prefix_trans hp_arg_only hstep_ev.prefix_le) hp_next
                    exact hhv.restrict_right hp_bef_fin
                      (by rw [hφv_mb]; exact (hmc (φ₁ v_TD) hφv_ch).lt_len)
                  refine ⟨r_v, H_r', c_v, φ_r', hev_v, hφv_ag, hφv_mb, hhv_bef, by omega, ?_⟩
                  intro ⟨hPdeg, he₀_seq⟩
                  have hvb := hub_v hPdeg he₀_seq
                  have hmem_v : φ₁ v_TD ∈ H₂_1.recNodes P' (φ₁ v_TD) :=
                    H₂_1.mem_recNodes_self (hspec (φ₁ v_TD) hφv_mem).1
                  have hsplit : (5 + liftCostBound P' + K₀ * stepCost (φ₁ v_TD)) +
                      ((H₂_1.recNodes P' (φ₁ v_TD)).erase (φ₁ v_TD)).sum ub =
                      (H₂_1.recNodes P' (φ₁ v_TD)).sum ub :=
                    Finset.add_sum_erase (H₂_1.recNodes P' (φ₁ v_TD)) ub hmem_v
                  omega)
            have hp_arg_only := (Heap.applyPHeap_prefix_only happ).1
            have hp_H1_arg := Heap.prefix_trans hp_bef hp_arg_only
            have hp_lift : H_c.Prefix H_arg_TD := by
              set f_lift := liftPTyped P' P' γ (.lam z e₀) (Expr.lam z e₀).varBound
              clear_value f_lift
              cases hev_lift with
              | app hd hb =>
                obtain ⟨_, rfl, _⟩ := EvalTD.det hd hdestr
                exact hb.prefix_le
            have hp_H1_argTD := Heap.prefix_trans hp_c hp_lift
            have hφ_arg_src : ∀ x < H₁_1.len, φ_arg x = φ₁ x := fun x hx ↦ by
              rw [hφ_arg_ag x (Nat.lt_of_lt_of_le hx hp_c.len_le), hφ_c x hx]
            have hhom_e₀ : EnvHomOn H_arg_TD H_arg φ_arg θ_c θ₂ (e₀.fv.erase z) := by
              intro x hx
              obtain ⟨r₁x, r₂x, hlu₁, hlu₂, hφx, hhhx⟩ := hhom_step x hx
              have hx_lam : x ∈ (Expr.lam z e₀).fv := by simpa using hx
              exact ⟨r₁x, r₂x, by rw [hθ_c x hx_lam, hlu₁], hlu₂,
                by rw [hφ_arg_src r₁x hhhx.lt_len, hφx],
                ((hhhx.congr_map hφ_arg_src).mono_left hp_H1_argTD).mono_right hp_H1_arg⟩
            obtain ⟨r_u, H_u, c_e₀, φ_u, hev_e₀, hφu_ag, hφu_r, hhu, hle_e₀, hub_e₀⟩ :=
              hfn (hwt₁.mono hp_H1_arg) ht_arg hhom_e₀ hφ_arg_r hhom_arg hstep_ev
            have hrec_eq : H₂_1.recNodes P' w =
                insert w ((H₂_1.polyIdChildren P' c_w).biUnion (H₂_1.recNodes P')) := by
              rw [H₂_1.recNodes_eq hw_lt, hnd_w]
              simp only [↓reduceIte]
              congr 1
              apply Finset.biUnion_congr rfl
              intro q hq
              have hqw : q < w := (hch_spec q hq).1
              simp only [hqw, ↓reduceIte]
            have hw_not_ch : w ∉ (H₂_1.polyIdChildren P' c_w).biUnion (H₂_1.recNodes P') := by
              intro hmem
              simp only [Finset.mem_biUnion] at hmem
              obtain ⟨q, hq, hqw⟩ := hmem
              have h1 : w ≤ q := H₂_1.reach_le
                (Finset.mem_filter.mp (H₂_1.recNodes_subset_cVerts P' q hqw)).1
              have h2 : q < w := (hch_spec q hq).1
              omega
            have herase_eq : (H₂_1.recNodes P' w).erase w =
                (H₂_1.polyIdChildren P' c_w).biUnion (H₂_1.recNodes P') := by
              rw [hrec_eq, Finset.erase_insert hw_not_ch]
            refine ⟨r_u, H_u, 1 + (1 + c_lift + c_e₀), φ_u,
              .fold (.app hev_lift hev_e₀),
              fun x hx ↦ by
                rw [hφu_ag x (Nat.lt_of_lt_of_le hx hp_lift.len_le), hφ_arg_ag x hx],
              by rw [hφu_r, hmw], hhu.mono_right hp_next, ?_, ?_⟩
            · have hsum_lb : (H₂_1.recNodes P' w).sum lb =
                  (1 + stepCost w) +
                  ((H₂_1.polyIdChildren P' c_w).biUnion (H₂_1.recNodes P')).sum lb := by
                rw [hrec_eq, Finset.sum_insert hw_not_ch]
              omega
            · intro hPdeg he₀_seq
              have hb_lift := hub_lift ⟨hPdeg, he₀_seq⟩ hPdeg
              have hb_e₀ := hub_e₀ he₀_seq
              rw [herase_eq]
              omega
          | _ =>
            rw [hnd_u] at hnd_eq
            simp [w, hnd_w] at hnd_eq
      obtain ⟨r_u, H_u, c_u, φ_u, hev_fold, hφu_ag, hφu_r, hhu, hlb_u, hub_u⟩ :=
        hrec_td r₁ hh₁ (hφ₁_r.symm ▸ hr₂) e₁ θ₁ H₁ H₁_1 c₁_1 φ₁
          (Heap.prefix_refl _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) he₁_td
      refine ⟨r_u, H_u, c_u, φ_u, hev_fold,
        fun v hv ↦ by rw [hφu_ag v (Nat.lt_of_lt_of_le hv he₁_td.prefix_le.len_le), hφ₁_ag v hv],
        by rw [hφu_r, hφ₁_r], hhu, ?_, ?_⟩
      · rw [hφ₁_r] at hlb_u
        rw [hfold_sum]
        dsimp only [lb] at hlb_u
        omega
      · intro hseq
        simp only [Expr.allFoldsSequential_lam,
          Expr.allFoldsSequential_fold,
          Bool.and_eq_true,
          decide_eq_true_eq] at hseq
        have hb₁ := hub₁ hseq.2
        have hbu := hub_u hseq.1.1 hseq.1.2
        rw [hφ₁_r] at hbu
        have hsplit : (5 + liftCostBound P + K₀ * stepCost r₂) +
            ((H₂_1.recNodes P r₂).erase r₂).sum ub =
            (H₂_1.recNodes P r₂).sum ub :=
          Finset.add_sum_erase (H₂_1.recNodes P r₂) ub hr₂
        have hub_sum : (H₂_1.recNodes P r₂).sum ub ≤
            (5 + liftCostBound P + K₀) * (H₂_1.recNodes P r₂).sum (fun w ↦ 1 + stepCost w) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro w _
          change 5 + liftCostBound P + K₀ * stepCost w ≤ _
          nlinarith
        have htotal : c_u ≤ c₁_1 + (H₂_1.recNodes P r₂).sum ub := by omega
        rw [hfold_sum]
        dsimp only [K_tot]
        nlinarith

/-! ### Totality, Bisimilarity Equivalence, Definition `d:cost`, and Lemma `l:costs` -/

/-- Every well-typed `S₁⁻` expression terminates under top-down evaluation `EvalTD` with a
well-typed result. -/
theorem EvalTD.totality_and_hasType_S1 {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) {H : Heap} {θ : Env} (hwt : Env.WellTyped H Γ θ) :
    ∃ r H' c, EvalTD e θ H r H' c ∧ H'.HasType r γ := by
  obtain ⟨r₂, H₂', c₂, hdp, hty₂⟩ := EvalDP.totality_and_hasType_S1 ht hwt
  obtain ⟨_, _, hrel⟩ := evalDP_to_evalTD_hom ht
  have hhom : EnvHomOn H H id θ θ e.fv := by
    intro x hx
    obtain ⟨σ, hσ⟩ := ht.fv_mem_ctx hx
    obtain ⟨rx, hlu, htyx⟩ := hwt x σ hσ
    exact ⟨rx, rx, hlu, hlu, rfl, IsHomAt.id H htyx.lt_len⟩
  obtain ⟨r₁, H₁', c₁, φ', htd, _, hφr, hh, _, _⟩ := hrel hwt hhom hdp
  exact ⟨r₁, H₁', c₁, htd, (hh.hasType_iff γ).mpr (hφr ▸ hty₂)⟩

/-- Type preservation for `EvalTD` on `S₁⁻`. -/
theorem EvalTD.hasType_S1 {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) {H H' : Heap} {θ : Env} {r c : ℕ}
    (hwt : Env.WellTyped H Γ θ) (he : EvalTD e θ H r H' c) : H'.HasType r γ := by
  obtain ⟨r', H'', c', he', hty'⟩ := EvalTD.totality_and_hasType_S1 ht hwt
  obtain ⟨rfl, rfl, rfl⟩ := EvalTD.det he he'
  exact hty'

/-- Top-down and dynamic-programming evaluation of any well-typed `S₁⁻` expression always yield
bisimilar VTGs (identical unfoldings), with `c_DP ≤ c_TD`. -/
theorem EvalTD.bisim_and_cost_evalDP {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) {H H_TD H_DP : Heap} {θ : Env} {r_TD r_DP c_TD c_DP : ℕ}
    (hwt : Env.WellTyped H Γ θ)
    (htd : EvalTD e θ H r_TD H_TD c_TD) (hdp : EvalDP e θ H r_DP H_DP c_DP) :
    H_TD.unfold r_TD = H_DP.unfold r_DP ∧ c_DP ≤ c_TD := by
  obtain ⟨_, _, hrel⟩ := evalDP_to_evalTD_hom ht
  have hhom : EnvHomOn H H id θ θ e.fv := by
    intro x hx
    obtain ⟨σ, hσ⟩ := ht.fv_mem_ctx hx
    obtain ⟨rx, hlu, htyx⟩ := hwt x σ hσ
    exact ⟨rx, rx, hlu, hlu, rfl, IsHomAt.id H htyx.lt_len⟩
  obtain ⟨r₁, H₁', c₁, φ', htd', _, hφr, hh, hle, _⟩ := hrel hwt hhom hdp
  obtain ⟨rfl, rfl, rfl⟩ := EvalTD.det htd htd'
  exact ⟨by rw [hh.unfold_eq, hφr], hle⟩

/-- Polynomial evaluation over `ℕ` is monotone. -/
theorem Polynomial.eval_mono_nat (q : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    q.eval m ≤ q.eval n := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro e _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h e)

/-- Top-down polynomial-cost predicate for a closed `S₁⁻` function `f : γ₁ → γ₀`
(Definition `d:cost`(b), `ms.tex:1361-1368`). -/
@[expose] def IsPolyCostTD (f : Expr) (γ₁ : NormTy) : Prop :=
  ∃ q : Polynomial ℕ,
    ∀ (H : Heap) (x₁ r₁ : ℕ), H.HasType r₁ γ₁ →
      ∀ r₀ H' c, EvalTD (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c → c ≤ q.eval (H.size r₁)

/-- Dynamic-programming polynomial-cost predicate for a closed `S₁⁻` / `RS₁⁻` / `RS₁.₁⁻` function
`f : γ₁ → γ₀` (Definition `d:cost`(b), `ms.tex:1361-1368`). -/
@[expose] def IsPolyCostDP (f : Expr) (γ₁ : NormTy) : Prop :=
  ∃ q : Polynomial ℕ,
    ∀ (H : Heap) (x₁ r₁ : ℕ), H.HasType r₁ γ₁ →
      ∀ r₀ H' c, EvalDP (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c → c ≤ q.eval (H.size r₁)

/-- `f` semantically computes a value-tree function `F : ValTree → ValTree` on `γ₁ → γ₀`
(under `EvalDP`, equivalently `EvalTD` on `S₁⁻`, up to VTG bisimilarity). -/
@[expose] def ComputesFun (f : Expr) (γ₁ γ₀ : NormTy) (F : ValTree → ValTree) : Prop :=
  ∀ (H : Heap) (x₁ r₁ : ℕ), H.HasType r₁ γ₁ →
    ∃ r₀ H' c, EvalDP (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c ∧
      H'.HasType r₀ γ₀ ∧ H'.unfold r₀ = F (H.unfold r₁)

/-- Semantic computability by a closed `RS₁⁻` function `f : γ₁ → γ₀` (normal input `γ₁`). -/
@[expose] def RS1Computable (γ₁ γ₀ : NormTy) (F : ValTree → ValTree) : Prop :=
  ∃ f : Expr,
    HasTypeRS1 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)) ∧
    ComputesFun f γ₁ γ₀ F

/-- Semantic computability by a closed `RS₁.₁⁻` function `f : γ₁ → γ₀` (normal input `γ₁`). -/
@[expose] def RS11Computable (γ₁ γ₀ : NormTy) (F : ValTree → ValTree) : Prop :=
  ∃ f : Expr,
    HasTypeRS11 [] f (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)) ∧
    ComputesFun f γ₁ γ₀ F

/-- **Lemma `l:costs`(a) (Top-Down)** (`ms.tex:1375-1380`):
for any closed `⊢_{S₁⁻} f : γ₁ → γ₀` and input `θ : (x₁ : γ₁)`,
`size((f x₁) θ) ≤ size(θ(x₁)) + cost_TD((f x₁) θ)`. -/
theorem lemma_costs_a_TD {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀)) {H H' : Heap} {x₁ r₁ r₀ c : ℕ}
    (hr₁ : H.HasType r₁ γ₁) (he : EvalTD (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c) :
    H'.size r₀ ≤ H.size r₁ + c := by
  have hfv_f : f.fv = ∅ := by
    ext y; simp only [Finset.notMem_empty, iff_false]
    intro hy; obtain ⟨_, hσ⟩ := hf.fv_mem_ctx hy; simp at hσ
  have hfv : (Expr.app f (.var x₁)).fv = {x₁} := by simp [hfv_f]
  have hib : ∀ x ∈ (Expr.app f (.var x₁)).fv, ∀ rx,
      Env.lookup [(x₁, r₁)] x = some rx → rx < H.len := by
    intro x hx rx hlu
    rw [hfv, Finset.mem_singleton] at hx; subst hx
    simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu; exact hr₁.lt_len
  have hle := he.size_le_env_add_cost hib
  have henv : Env.cVertsOf H [(x₁, r₁)] (Expr.app f (.var x₁)).fv = H.cVerts r₁ := by
    rw [hfv]; simp [Env.cVertsOf_eq_biUnion]
  rw [henv] at hle
  exact hle

/-- **Lemma `l:costs`(a) (Dynamic Programming)** (`ms.tex:1375-1380`):
for any closed `⊢_{S₁⁻} f : γ₁ → γ₀` and input `θ : (x₁ : γ₁)`,
`size((f x₁) θ) ≤ size(θ(x₁)) + cost_DP((f x₁) θ)`. -/
theorem lemma_costs_a_DP {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀)) {H H' : Heap} {x₁ r₁ r₀ c : ℕ}
    (hr₁ : H.HasType r₁ γ₁) (he : EvalDP (.app f (.var x₁)) [(x₁, r₁)] H r₀ H' c) :
    H'.size r₀ ≤ H.size r₁ + c := by
  have hfv_f : f.fv = ∅ := by
    ext y; simp only [Finset.notMem_empty, iff_false]
    intro hy; obtain ⟨_, hσ⟩ := hf.fv_mem_ctx hy; simp at hσ
  have hfv : (Expr.app f (.var x₁)).fv = {x₁} := by simp [hfv_f]
  have hγ₁ := hf.inhabited.1
  have hctx : HasTypeS1 [(x₁, γ₁)] (.app f (.var x₁)) (.ground γ₀) :=
    .app (hf.ctx_congr fun x hx ↦ by rw [hfv_f] at hx; simp at hx)
      (.var (by simp) hγ₁)
  have hwt : Env.WellTyped H [(x₁, γ₁)] [(x₁, r₁)] := by
    intro x τ hlu
    simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
    split_ifs at hlu with hxx
    · injection hlu with hτ; subst hτ
      exact ⟨r₁, by simp [hxx], hr₁⟩
  have hle := EvalDP.size_le_env_add_cost hctx hwt he
  have henv : Env.cVertsOf H [(x₁, r₁)] (Expr.app f (.var x₁)).fv = H.cVerts r₁ := by
    rw [hfv]; simp [Env.cVertsOf_eq_biUnion]
  rw [henv] at hle
  exact hle

/-- **Lemma `l:costs`(b)** (`ms.tex:1381-1383`):
if a closed `S₁⁻` function `f : γ₁ → γ₀` is TD-poly-cost, then it is DP-poly-cost. -/
theorem lemma_costs_b {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀)) (htd : IsPolyCostTD f γ₁) :
    IsPolyCostDP f γ₁ := by
  obtain ⟨q, hq⟩ := htd
  refine ⟨q, fun H x₁ r₁ hr₁ r₀ H' c hdp ↦ ?_⟩
  have hfv_f : f.fv = ∅ := by
    ext y; simp only [Finset.notMem_empty, iff_false]
    intro hy; obtain ⟨_, hσ⟩ := hf.fv_mem_ctx hy; simp at hσ
  have hctx : HasTypeS1 [(x₁, γ₁)] (.app f (.var x₁)) (.ground γ₀) :=
    .app (hf.ctx_congr fun x hx ↦ by rw [hfv_f] at hx; simp at hx)
      (.var (by simp) hf.inhabited.1)
  have hwt : Env.WellTyped H [(x₁, γ₁)] [(x₁, r₁)] := by
    intro x τ hlu
    simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
    split_ifs at hlu with hxx
    · injection hlu with hτ; subst hτ
      exact ⟨r₁, by simp [hxx], hr₁⟩
  obtain ⟨r_td, H_td, c_td, he_td, _⟩ := EvalTD.totality_and_hasType_S1 hctx hwt
  have ⟨_, hle⟩ := EvalTD.bisim_and_cost_evalDP hctx hwt he_td hdp
  exact le_trans hle (hq H x₁ r₁ hr₁ r_td H_td c_td he_td)

/-- **Lemma `l:costs`(c)** (`ms.tex:1384-1387`):
if a closed `S₁⁻` function `f : γ₁ → γ₀` is DP-poly-cost and every `fold_{μP}` in `f` has `μP`
sequential, then `f` is TD-poly-cost. -/
theorem lemma_costs_c {f : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀)) (hseq : f.allFoldsSequential = true)
    (hdp : IsPolyCostDP f γ₁) :
    IsPolyCostTD f γ₁ := by
  obtain ⟨q, hq⟩ := hdp
  have hfv_f : f.fv = ∅ := by
    ext y; simp only [Finset.notMem_empty, iff_false]
    intro hy; obtain ⟨_, hσ⟩ := hf.fv_mem_ctx hy; simp at hσ
  -- Obtain a uniform constant `K` from `evalDP_to_evalTD_hom` on `f = .lam x body`.
  cases hf with
  | @lam _ x _ _ body hγ₁ hbody =>
    obtain ⟨K, _, hrel⟩ := evalDP_to_evalTD_hom hbody
    refine ⟨Polynomial.C (2 + K) * (q + 1), fun H x₁ r₁ hr₁ r₀ H' c he_td ↦ ?_⟩
    cases he_td with
    | app he_var he_body =>
      cases he_var with
      | var hlu _ =>
        simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        have hwt_b : Env.WellTyped H (Ctx.extend [] x γ₁) (Env.extend [(x₁, r₁)] x r₁) := by
          intro y τ hlu'
          by_cases hyx : y = x
          · subst hyx; simp only [Ctx.lookup_extend_self, Option.some.injEq] at hlu'
            subst hlu'; exact ⟨r₁, by simp, hr₁⟩
          · simp [Ctx.lookup_extend_ne _ hyx] at hlu'
        obtain ⟨r_dp, H_dp, c_dp, he_dp, _⟩ := EvalDP.totality_and_hasType_S1 hbody hwt_b
        have hhom : EnvHomOn H H id (Env.extend [(x₁, r₁)] x r₁)
            (Env.extend [(x₁, r₁)] x r₁) body.fv := by
          intro y hy
          obtain ⟨σ, hσ⟩ := hbody.fv_mem_ctx hy
          obtain ⟨ry, hluy, htyy⟩ := hwt_b y σ hσ
          exact ⟨ry, ry, hluy, hluy, rfl, IsHomAt.id H htyy.lt_len⟩
        obtain ⟨r₁', H₁', c₁', _, he_td', _, _, _, _, hub⟩ := hrel hwt_b hhom he_dp
        have hseq_b : body.allFoldsSequential = true := by
          simpa using hseq
        have hcb : c₁' ≤ K * c_dp := hub hseq_b
        obtain ⟨rfl, rfl, rfl⟩ := EvalTD.det he_body he_td'
        have hdp_app : EvalDP (.app (.lam x body) (.var x₁)) [(x₁, r₁)] H r_dp H_dp
            (1 + 1 + c_dp) :=
          .app (.var (by simp) hr₁.lt_len) he_dp
        have hq_bd := hq H x₁ r₁ hr₁ r_dp H_dp (1 + 1 + c_dp) hdp_app
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
        nlinarith

end Papers.arxiv_2205_10348
