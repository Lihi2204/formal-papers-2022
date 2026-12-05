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

public import Papers.arxiv_2205_10348.DpCekMachine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Fold-Case `HeapEmbed` Simulation of `EvalDP` by the DP-CEK Machine

This module proves the memoized top-down `fold_{μP}` simulation step for `evalDP_to_dpCekRun_gen`
(`DpCekSim.lean`). Given linear-step simulation hypotheses for the step body `e₀` and scrutinee
`e₁`, it shows that the DP-CEK machine's `foldCall` / `applyP` / `foldFinish` / `foldStore`
transitions simulate `EvalDP.fold` in linear overhead while preserving `HeapEmbed` and allocating
strictly inside the disjoint `EvalDPFold` allocation intervals.

## Main results

- `evalDP_fold_to_dpCekRun`: linear-step `HeapEmbed` simulation for `Expr.fold P γ (.lam z e₀) e₁`.
-/

public section

namespace Papers.arxiv_2205_10348

private theorem finset_sum_sdiff_add {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (f : α → ℕ) :
    (B \ A).sum f + (C \ B).sum f = (C \ A).sum f := by
  have hdisj : Disjoint (B \ A) (C \ B) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hunion : (B \ A) ∪ (C \ B) = C \ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hB, hnotA⟩ | ⟨hC, _⟩)
      · exact ⟨hBC hB, hnotA⟩
      · exact ⟨hC, fun hA ↦ ‹x ∉ B› (hAB hA)⟩
    · intro ⟨hC, hnotA⟩
      by_cases hB : x ∈ B
      · exact Or.inl ⟨hB, hnotA⟩
      · exact Or.inr ⟨hC, hB⟩
  rw [← Finset.sum_union hdisj, hunion]

private theorem dpLookup_cons_eq (u r : ℕ) (m : List (ℕ × ℕ)) (u' : ℕ) :
    dpLookup ((u, r) :: m) u' = if u' = u then some r else dpLookup m u' := by
  simp only [dpLookup_cons]
  by_cases h : u' = u
  · subst h; simp
  · have hne : (u == u') = false := beq_false_of_ne (Ne.symm h)
    simp [h, hne]

/-- Memoized top-down `fold_{μP}` simulation step for `evalDP_to_dpCekRun_gen`. -/
theorem evalDP_fold_to_dpCekRun {tbl : DpTables} {U_all : Finset NormTy}
    (hsub_expr : ∀ e ∈ tbl.exprs, ∀ e' ∈ exprSub e, e' ∈ tbl.exprs)
    (hvars_sub : ∀ e ∈ tbl.exprs, ∀ x ∈ exprVars e, x ∈ tbl.vars)
    (hfolds_sub : ∀ P γ z b e₁, Expr.fold P γ (.lam z b) e₁ ∈ tbl.exprs →
      ⟨P, γ, z, b⟩ ∈ tbl.folds)
    (hpolys_sub : ∀ fd ∈ tbl.folds, ∀ F ∈ polySub fd.P, (F, fd.γ) ∈ tbl.polys)
    {Γ₀ : Ctx NormTy} {P : PolyF} {z : ℕ} {e₀ e₁ : Expr} {γ : NormTy}
    (hstep_b : HasTypeS1 (Γ₀.extend z (P.applyNorm γ)) e₀ (.ground γ))
    (he₁ : HasTypeS1 Γ₀ e₁ (.ground (.mu P)))
    {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) (hK₁ : 1 ≤ K₁)
    (hfn : ∀ {H_DP H_DP' H_amb H_c : Heap} {θ_DP ρ_c : Env} {r_DP c_DP : ℕ}
      {φ : ℕ → ℕ} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))},
      e₀ ∈ tbl.exprs →
      Env.WellTyped H_DP (Γ₀.extend z (P.applyNorm γ)) θ_DP →
      EvalDP e₀ θ_DP H_DP r_DP H_DP' c_DP →
      H_DP'.Prefix H_amb →
      (∀ nd ∈ H_amb.nodes, nd.ty ∈ U_all) →
      HeapEmbed H_c H_amb φ →
      (∀ v < H_c.len, ¬(H_DP.len ≤ φ v ∧ φ v < H_DP'.len)) →
      (∀ y ∈ e₀.fv, ∃ r_c r_d, Env.lookup ρ_c y = some r_c ∧ Env.lookup θ_DP y = some r_d ∧
        r_c < H_c.len ∧ φ r_c = r_d) →
      (∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_c.len) →
      (∀ fr ∈ k, fr.InTable tbl H_c.len) →
      (∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c.len ∧ p.2 < H_c.len) →
      ∃ (n : ℕ) (H_c' : Heap) (r_c : ℕ) (φ' : ℕ → ℕ),
        H_c.Prefix H_c' ∧
        dpCekRun n ⟨H_c.nodes, .expr e₀, ρ_c, k, ms⟩ = ⟨H_c'.nodes, .val r_c, ρ_c, k, ms⟩ ∧
        (∀ t ≤ n, (dpCekRun t ⟨H_c.nodes, .expr e₀, ρ_c, k, ms⟩).InTable tbl U_all) ∧
        HeapEmbed H_c' H_amb φ' ∧
        (∀ v < H_c.len, φ' v = φ v) ∧
        (∀ v, H_c.len ≤ v → v < H_c'.len → H_DP.len ≤ φ' v ∧ φ' v < H_DP'.len) ∧
        r_c < H_c'.len ∧ φ' r_c = r_DP ∧ n ≤ K₀ * c_DP)
    (ih₁' : ∀ {H_DP H_DP' H_amb H_c : Heap} {θ_DP ρ_c : Env} {r_DP c_DP : ℕ}
      {φ : ℕ → ℕ} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))},
      e₁ ∈ tbl.exprs →
      Env.WellTyped H_DP Γ₀ θ_DP →
      EvalDP e₁ θ_DP H_DP r_DP H_DP' c_DP →
      H_DP'.Prefix H_amb →
      (∀ nd ∈ H_amb.nodes, nd.ty ∈ U_all) →
      HeapEmbed H_c H_amb φ →
      (∀ v < H_c.len, ¬(H_DP.len ≤ φ v ∧ φ v < H_DP'.len)) →
      (∀ y ∈ e₁.fv, ∃ r_c r_d, Env.lookup ρ_c y = some r_c ∧ Env.lookup θ_DP y = some r_d ∧
        r_c < H_c.len ∧ φ r_c = r_d) →
      (∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_c.len) →
      (∀ fr ∈ k, fr.InTable tbl H_c.len) →
      (∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c.len ∧ p.2 < H_c.len) →
      ∃ (n : ℕ) (H_c' : Heap) (r_c : ℕ) (φ' : ℕ → ℕ),
        H_c.Prefix H_c' ∧
        dpCekRun n ⟨H_c.nodes, .expr e₁, ρ_c, k, ms⟩ = ⟨H_c'.nodes, .val r_c, ρ_c, k, ms⟩ ∧
        (∀ t ≤ n, (dpCekRun t ⟨H_c.nodes, .expr e₁, ρ_c, k, ms⟩).InTable tbl U_all) ∧
        HeapEmbed H_c' H_amb φ' ∧
        (∀ v < H_c.len, φ' v = φ v) ∧
        (∀ v, H_c.len ≤ v → v < H_c'.len → H_DP.len ≤ φ' v ∧ φ' v < H_DP'.len) ∧
        r_c < H_c'.len ∧ φ' r_c = r_DP ∧ n ≤ K₁ * c_DP) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {H_DP H_DP' H_amb H_c : Heap} {θ_DP ρ_c : Env} {r_DP c_DP : ℕ}
        {φ : ℕ → ℕ} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))},
        Expr.fold P γ (.lam z e₀) e₁ ∈ tbl.exprs →
        Env.WellTyped H_DP Γ₀ θ_DP →
        EvalDP (.fold P γ (.lam z e₀) e₁) θ_DP H_DP r_DP H_DP' c_DP →
        H_DP'.Prefix H_amb →
        (∀ nd ∈ H_amb.nodes, nd.ty ∈ U_all) →
        HeapEmbed H_c H_amb φ →
        (∀ v < H_c.len, ¬(H_DP.len ≤ φ v ∧ φ v < H_DP'.len)) →
        (∀ x ∈ (Expr.fold P γ (.lam z e₀) e₁).fv,
          ∃ r_c r_d, Env.lookup ρ_c x = some r_c ∧ Env.lookup θ_DP x = some r_d ∧
            r_c < H_c.len ∧ φ r_c = r_d) →
        (∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_c.len) →
        (∀ fr ∈ k, fr.InTable tbl H_c.len) →
        (∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c.len ∧ p.2 < H_c.len) →
        ∃ (n : ℕ) (H_c' : Heap) (r_c : ℕ) (φ' : ℕ → ℕ),
          H_c.Prefix H_c' ∧
          dpCekRun n ⟨H_c.nodes, .expr (.fold P γ (.lam z e₀) e₁), ρ_c, k, ms⟩ =
            ⟨H_c'.nodes, .val r_c, ρ_c, k, ms⟩ ∧
          (∀ t ≤ n,
            (dpCekRun t ⟨H_c.nodes, .expr (.fold P γ (.lam z e₀) e₁), ρ_c, k, ms⟩).InTable
              tbl U_all) ∧
          HeapEmbed H_c' H_amb φ' ∧
          (∀ v < H_c.len, φ' v = φ v) ∧
          (∀ v, H_c.len ≤ v → v < H_c'.len → H_DP.len ≤ φ' v ∧ φ' v < H_DP'.len) ∧
          r_c < H_c'.len ∧ φ' r_c = r_DP ∧ n ≤ K * c_DP := by
  let K_tot := 4 + polyStepOverhead P + K₀ + K₁
  refine ⟨K_tot, by omega, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
      he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
  cases he with
  | @fold _ _ _ _ _ _ _ r₂ H₂_1 c₂_1 memo H₂_fin c₂_fold h₁ hfold hr₂ =>
    let fd : FoldDesc := ⟨P, γ, z, e₀⟩
    have hfd_in : fd ∈ tbl.folds := hfolds_sub P γ z e₀ e₁ he_in
    have he₁_in : e₁ ∈ tbl.exprs := hsub_expr _ he_in e₁ (by simp [mem_exprSub_self])
    have he₀_in : e₀ ∈ tbl.exprs := hsub_expr _ he_in e₀ (by simp [mem_exprSub_self])
    have hz_in : z ∈ tbl.vars := hvars_sub _ he_in z (by simp)
    have ht₁ := EvalDP.hasType_S1 he₁ hwt h₁
    obtain ⟨hp_fold, _, _⟩ := EvalDP.prefix_and_root_mutual.2 hfold
    have hp_H21 := Heap.prefix_trans hp_fold hp_amb
    obtain ⟨stepCost, H_bef, H_arg, H_next, r_arg, r_w, memo_bef,
      hsum_fold, hall_dp, hdisj⟩ :=
      EvalDPFold.decomp_intervals hfold (sort_pairwise_lt _) ht₁ (Heap.prefix_refl _)
        (fun w hw ↦ (Finset.mem_sort _).mp hw)
        (fun u hu hnot ↦ absurd ((Finset.mem_sort _).mpr hu) hnot)
        (fun hp_c harg hev ↦ EvalDP.hasType_S1 hstep_b
          ((hwt.mono (Heap.prefix_trans h₁.prefix_le hp_c)).extend z harg) hev)
    have hfold_sum : c₂_fold = (H₂_1.recNodes P r₂).sum (fun w ↦ 1 + stepCost w) := by
      rw [hsum_fold, sum_sort_eq]
    have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.fold P γ (.lam z e₀) e₁), ρ_c, k, ms⟩ =
        some ⟨H_c.nodes, .expr e₁, ρ_c, .exprFrame (.fold P γ (.lam z e₀) e₁) :: k, ms⟩ := rfl
    have h0_in := mk_dpInTable hemb hamb_U
      (ctrl := .expr (.fold P γ (.lam z e₀) e₁)) he_in hρ hk hms
    have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.fold P γ (.lam z e₀) e₁) :: k),
        fr.InTable tbl H_c.len := fun fr hfr ↦ by
      rcases List.mem_cons.mp hfr with rfl | hfr'
      · exact he_in
      · exact hk fr hfr'
    obtain ⟨n₁, H_c1, r_c1, φ₁, hp_c1, hrun₁, hinv₁, hemb₁, hφ₁_ag, hφ₁_new, hrc1_lt, hφ1_r, hn₁⟩ :=
      ih₁' he₁_in hwt h₁ hp_H21 hamb_U hemb
        (fun v hv ⟨hge, hlt⟩ ↦ hfresh v hv ⟨hge, Nat.lt_of_lt_of_le hlt hp_fold.len_le⟩)
        (fun y hy ↦ henv y (by simp [hy])) hρ hk1 hms
    have hfresh_fold : ∀ v < H_c1.len, ¬(H₂_1.len ≤ φ₁ v ∧ φ₁ v < H_DP'.len) := by
      intro v hv ⟨hge, hlt⟩
      by_cases hv0 : v < H_c.len
      · rw [hφ₁_ag v hv0] at hge hlt
        exact hfresh v hv0 ⟨le_trans h₁.prefix_le.len_le hge, hlt⟩
      · have ⟨_, hlt1⟩ := hφ₁_new v (Nat.le_of_not_lt hv0) hv; omega
    have hspec := H₂_1.recNodes_spec ht₁
    let C : ℕ → ℕ := fun q ↦ 3 + polyStepOverhead P + K₀ * stepCost q
    let MemoInv (H_cur : Heap) (φ_cur : ℕ → ℕ) (m : List (ℕ × ℕ)) (Done : Finset ℕ) (B : ℕ) :
        Prop :=
      H_c1.Prefix H_cur ∧
      HeapEmbed H_cur H_amb φ_cur ∧
      (∀ v < H_c1.len, φ_cur v = φ₁ v) ∧
      Done ⊆ H₂_1.recNodes P r₂ ∧
      (∀ p ∈ m, p.1 < H_c1.len ∧ p.2 < H_cur.len ∧
        φ₁ p.1 ∈ Done ∧ φ_cur p.2 = memo (φ₁ p.1)) ∧
      (∀ q ∈ Done, ∃ uq < H_c1.len, φ₁ uq = q ∧
        ∃ rq < H_cur.len, dpLookup m uq = some rq ∧ φ_cur rq = memo q) ∧
      (∀ q ∈ H₂_1.recNodes P r₂, q ≤ B → q ∉ Done →
        ∀ v < H_cur.len, ¬((H_bef q).len ≤ φ_cur v ∧ φ_cur v < (H_next q).len))
    have hmemo_hit : ∀ {H_cur φ_cur m Done B u},
        MemoInv H_cur φ_cur m Done B → u < H_c1.len → φ₁ u ∈ Done →
        ∃ r < H_cur.len, dpLookup m u = some r ∧ φ_cur r = memo (φ₁ u) := by
      intro H_cur φ_cur m Done B u hMI hu_lt hmem
      obtain ⟨u', hu'_lt, hφu', r, hr_lt, hlu, hφr⟩ := hMI.2.2.2.2.2.1 (φ₁ u) hmem
      have hu_eq : u' = u := hemb₁.2 u' hu'_lt u hu_lt hφu'
      subst hu_eq; exact ⟨r, hr_lt, hlu, hφr⟩
    have hmemo_miss : ∀ {H_cur φ_cur m Done B u},
        MemoInv H_cur φ_cur m Done B → φ₁ u ∉ Done → dpLookup m u = none := by
      intro H_cur φ_cur m Done B u hMI hnot
      rw [dpLookup_eq_find?]
      cases hf : m.find? (fun p ↦ p.1 == u) with
      | none => rfl
      | some p =>
        have hp_mem := List.mem_of_find?_eq_some hf
        have hp_eq : p.1 = u := by simpa [beq_iff_eq] using List.find?_some hf
        have h1 := (hMI.2.2.2.2.1 p hp_mem).2.2.1
        rw [hp_eq] at h1; exact absurd h1 hnot
    have hms_of_MI : ∀ {H_cur φ_cur m Done B},
        MemoInv H_cur φ_cur m Done B →
        ∀ m' ∈ (m :: ms), ∀ p ∈ m', p.1 < H_cur.len ∧ p.2 < H_cur.len := by
      intro H_cur φ_cur m Done B hMI m' hm' p hp
      rcases List.mem_cons.mp hm' with rfl | hm''
      · exact ⟨Nat.lt_of_lt_of_le (hMI.2.2.2.2.1 p hp).1 hMI.1.len_le,
          (hMI.2.2.2.2.1 p hp).2.1⟩
      · exact ⟨Nat.lt_of_lt_of_le (hms m' hm'' p hp).1 (Heap.prefix_trans hp_c1 hMI.1).len_le,
          Nat.lt_of_lt_of_le (hms m' hm'' p hp).2 (Heap.prefix_trans hp_c1 hMI.1).len_le⟩
    have hMI_mono_B : ∀ {H_cur φ_cur m Done B₁ B₂},
        B₁ ≤ B₂ → MemoInv H_cur φ_cur m Done B₂ → MemoInv H_cur φ_cur m Done B₁ :=
      fun hle hMI ↦ ⟨hMI.1, hMI.2.1, hMI.2.2.1, hMI.2.2.2.1, hMI.2.2.2.2.1, hMI.2.2.2.2.2.1,
        fun q hq hqle ↦ hMI.2.2.2.2.2.2 q hq (le_trans hqle hle)⟩
    have hMI_extend_hi : ∀ {H_a H_b φ_a φ_b m Done B w},
        MemoInv H_a φ_a m Done B →
        H_a.Prefix H_b → HeapEmbed H_b H_amb φ_b →
        (∀ v < H_a.len, φ_b v = φ_a v) →
        w ∈ H₂_1.recNodes P r₂ → B < w →
        (∀ v, H_a.len ≤ v → v < H_b.len → (H_bef w).len ≤ φ_b v ∧ φ_b v < (H_next w).len) →
        MemoInv H_b φ_b m Done B := by
      intro H_a H_b φ_a φ_b m Done B w hMI hp_ab hemb_b hφ_ag hw_rec hBw hnew
      have hw_ws : w ∈ (H₂_1.recNodes P r₂).sort (· ≤ ·) := (Finset.mem_sort _).mpr hw_rec
      refine ⟨Heap.prefix_trans hMI.1 hp_ab, hemb_b,
        fun v hv ↦ by rw [hφ_ag v (Nat.lt_of_lt_of_le hv hMI.1.len_le), hMI.2.2.1 v hv],
        hMI.2.2.2.1,
        fun p hp ↦ by
          obtain ⟨h1, h2, h3, h4⟩ := hMI.2.2.2.2.1 p hp
          exact ⟨h1, Nat.lt_of_lt_of_le h2 hp_ab.len_le, h3, by rw [hφ_ag p.2 h2, h4]⟩,
        fun q hq ↦ by
          obtain ⟨uq, huq, hφu, rq, hrq, hlu, hφr⟩ := hMI.2.2.2.2.2.1 q hq
          exact ⟨uq, huq, hφu, rq, Nat.lt_of_lt_of_le hrq hp_ab.len_le, hlu,
            by rw [hφ_ag rq hrq, hφr]⟩,
        fun q hq hqle hqnot v hv ⟨hge, hlt⟩ ↦ ?_⟩
      by_cases hva : v < H_a.len
      · rw [hφ_ag v hva] at hge hlt
        exact hMI.2.2.2.2.2.2 q hq hqle hqnot v hva ⟨hge, hlt⟩
      · have ⟨h1, _⟩ := hnew v (Nat.le_of_not_lt hva) hv
        have hq_ws : q ∈ (H₂_1.recNodes P r₂).sort (· ≤ ·) := (Finset.mem_sort _).mpr hq
        have := hdisj q hq_ws w hw_ws (lt_of_le_of_lt hqle hBw)
        omega
    -- Strong induction on `w = φ₁ u` for `foldCall`!
    have hfoldCall_sim : ∀ (w : ℕ) (u : ℕ),
        u < H_c1.len → φ₁ u = w → w ∈ H₂_1.recNodes P r₂ →
        ∀ {H_cur : Heap} {φ_cur : ℕ → ℕ} {m : List (ℕ × ℕ)} {Done : Finset ℕ}
          {k_f : List DpCekFrame},
          MemoInv H_cur φ_cur m Done w →
          (∀ fr ∈ k_f, fr.InTable tbl H_cur.len) →
          ∃ (n_fc : ℕ) (H_out : Heap) (r_out : ℕ) (φ_out : ℕ → ℕ)
            (m_out : List (ℕ × ℕ)) (Done_out : Finset ℕ),
            H_cur.Prefix H_out ∧
            Done ⊆ Done_out ∧
            (∀ q ∈ Done_out \ Done, q ≤ w) ∧
            w ∈ Done_out ∧
            MemoInv H_out φ_out m_out Done_out w ∧
            (∀ v < H_cur.len, φ_out v = φ_cur v) ∧
            (∀ v, H_cur.len ≤ v → v < H_out.len →
              ∃ q ∈ Done_out \ Done, (H_bef q).len ≤ φ_out v ∧ φ_out v < (H_next q).len) ∧
            dpCekRun n_fc ⟨H_cur.nodes, .foldCall fd u, ρ_c, k_f, m :: ms⟩ =
              ⟨H_out.nodes, .val r_out, ρ_c, k_f, m_out :: ms⟩ ∧
            (∀ t ≤ n_fc, (dpCekRun t ⟨H_cur.nodes, .foldCall fd u, ρ_c, k_f, m :: ms⟩).InTable
              tbl U_all) ∧
            r_out < H_out.len ∧ φ_out r_out = memo w ∧
            n_fc ≤ (if w ∈ Done then 1 else 0) + (Done_out \ Done).sum C := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih_fc =>
        intro u hu_lt hφu hw_rec H_cur φ_cur m Done k_f hMI hk_f
        have hu_cur : u < H_cur.len := Nat.lt_of_lt_of_le hu_lt hMI.1.len_le
        have hρ_cur : ∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_cur.len := fun p hp ↦
          ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 (Heap.prefix_trans hp_c1 hMI.1).len_le⟩
        have h0_fc := mk_dpInTable hMI.2.1 hamb_U (ctrl := .foldCall fd u)
          ⟨hfd_in, hu_cur⟩ hρ_cur hk_f (hms_of_MI hMI)
        by_cases hw_done : w ∈ Done
        · -- **CACHE HIT**: 1 step!
          obtain ⟨r_hit, hr_lt, hlu_hit, hφ_hit⟩ := hmemo_hit hMI hu_lt (hφu ▸ hw_done)
          rw [hφu] at hφ_hit
          have hstep_hit : dpCekStep ⟨H_cur.nodes, .foldCall fd u, ρ_c, k_f, m :: ms⟩ =
              some ⟨H_cur.nodes, .val r_hit, ρ_c, k_f, m :: ms⟩ := by
            simp [hlu_hit]
          have h1_fc := mk_dpInTable hMI.2.1 hamb_U (ctrl := .val r_hit)
            hr_lt hρ_cur hk_f (hms_of_MI hMI)
          obtain ⟨hrun_h, hinv_h⟩ := dpCekRun_step_cons (n := 0) h0_fc hstep_hit rfl (fun t ht ↦ by
            have ht0 : t = 0 := by omega
            subst ht0; exact h1_fc)
          exact ⟨1, H_cur, r_hit, φ_cur, m, Done, Heap.prefix_refl _, Finset.Subset.refl _,
            fun _ hq ↦ by simp at hq, hw_done, hMI, fun _ _ ↦ rfl,
            fun _ h1 h2 ↦ by omega, hrun_h, hinv_h, hr_lt, hφ_hit, by simp [hw_done]⟩
        · -- **CACHE MISS**:
          have hlu_none : dpLookup m u = none := hmemo_miss hMI (hφu ▸ hw_done)
          have hw_ws : w ∈ (H₂_1.recNodes P r₂).sort (· ≤ ·) := (Finset.mem_sort _).mpr hw_rec
          obtain ⟨hp_bef_w, hp_arg_w, hp_next_w, hp_fin_w,
            ⟨c_w, hnd_w, hcw_ty, hmb_w, happ_w⟩, ht_arg_w, hst_w, hmw_eq⟩ := hall_dp w hw_ws
          obtain ⟨hw_ty, c_w', hnd_w', hch_spec⟩ := hspec w hw_rec
          rw [hnd_w] at hnd_w'; injection hnd_w' with h1'; injection h1' with _ h1'; subst h1'
          have hw_lt : w < H₂_1.len := hw_ty.lt_len
          have hnd_u_eq := hemb₁.node_eq hu_lt
          rw [hp_H21.getElem_eq (hφu ▸ hw_lt)] at hnd_u_eq
          rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd_w
          have hw_pos : 0 < w := by
            have := H₂_1.acyclic w hw_lt c_w (by simp [hnd_w]); omega
          cases hnd_u : H_c1.nodes[u]'hu_lt with
          | constr P' c_u =>
            rw [hnd_u] at hnd_u_eq
            have heq_nd : VNode.constr P' (φ₁ c_u) = VNode.constr P c_w := by
              simpa [hφu, hnd_w] using hnd_u_eq
            injection heq_nd with hP_eq hcu_eq
            subst hP_eq
            have hcu_lt_u : c_u < u := H_c1.acyclic u hu_lt c_u (by simp [hnd_u])
            have hcu_lt : c_u < H_c1.len := Nat.lt_trans hcu_lt_u hu_lt
            have hnd_u_cur : H_cur.nodes[u]? = some (.constr P' c_u) := by
              rw [hMI.1.getElem?_eq hu_lt, List.getElem?_eq_getElem hu_lt, hnd_u]
            have hstep_miss : dpCekStep ⟨H_cur.nodes, .foldCall fd u, ρ_c, k_f, m :: ms⟩ =
                some ⟨H_cur.nodes, .applyP fd fd.P c_u, ρ_c, .foldFinish fd u :: k_f, m :: ms⟩ := by
              simp [hlu_none, hnd_u_cur]
            -- Inner structural induction on `F ∈ polySub P'` for `applyP`!
            have happlyP_sim : ∀ (F : PolyF), F ∈ polySub P' →
                ∀ {u_F : ℕ} {H_F_s H_F_e : Heap} {r_F : ℕ}
                  {H_a : Heap} {φ_a : ℕ → ℕ} {m_a : List (ℕ × ℕ)} {Done_a : Finset ℕ}
                  {k_a : List DpCekFrame},
                  u_F < H_c1.len →
                  H₂_1.HasType (φ₁ u_F) (F.applyNorm (.mu P')) →
                  (∀ q ∈ H₂_1.polyIdChildren F (φ₁ u_F), q < w ∧ q ∈ H₂_1.recNodes P' r₂) →
                  (H_bef w).Prefix H_F_s → H_F_s.Prefix H_F_e → H_F_e.Prefix (H_arg w) →
                  H₂_1.applyPHeap F γ (memo_bef w) (φ₁ u_F) H_F_s = some (H_F_e, r_F) →
                  (∀ q ∈ H₂_1.polyIdChildren F (φ₁ u_F),
                    memo_bef w q = memo q ∧ H_F_s.HasType (memo_bef w q) γ) →
                  MemoInv H_a φ_a m_a Done_a (w - 1) →
                  w ∉ Done_a →
                  (∀ v < H_a.len, ¬(H_F_s.len ≤ φ_a v ∧ φ_a v < (H_next w).len)) →
                  (∀ fr ∈ k_a, fr.InTable tbl H_a.len) →
                  ∃ (n_ap : ℕ) (H_b : Heap) (r_b : ℕ) (φ_b : ℕ → ℕ)
                    (m_b : List (ℕ × ℕ)) (Done_b : Finset ℕ),
                    H_a.Prefix H_b ∧
                    Done_a ⊆ Done_b ∧
                    (∀ q ∈ Done_b \ Done_a, q < w) ∧
                    w ∉ Done_b ∧
                    MemoInv H_b φ_b m_b Done_b (w - 1) ∧
                    (∀ v < H_a.len, φ_b v = φ_a v) ∧
                    (∀ v, H_a.len ≤ v → v < H_b.len →
                      (∃ q ∈ Done_b \ Done_a, (H_bef q).len ≤ φ_b v ∧ φ_b v < (H_next q).len) ∨
                      (H_F_s.len ≤ φ_b v ∧ φ_b v < H_F_e.len)) ∧
                    (∀ v < H_b.len, ¬(H_F_e.len ≤ φ_b v ∧ φ_b v < (H_next w).len)) ∧
                    dpCekRun n_ap ⟨H_a.nodes, .applyP fd F u_F, ρ_c, k_a, m_a :: ms⟩ =
                      ⟨H_b.nodes, .val r_b, ρ_c, k_a, m_b :: ms⟩ ∧
                    (∀ t ≤ n_ap,
                      (dpCekRun t ⟨H_a.nodes, .applyP fd F u_F, ρ_c, k_a, m_a :: ms⟩).InTable
                        tbl U_all) ∧
                    r_b < H_b.len ∧ φ_b r_b = r_F ∧
                    n_ap ≤ polyStepOverhead F + (Done_b \ Done_a).sum C := by
              intro F
              induction F using PolyF.recOn' with
              | id =>
                intro hF_sub u_F H_F_s H_F_e r_F H_a φ_a m_a Done_a k_a
                  huF_lt _ hch_F hp_Fs _ _ happ_F hmb_F hMI_a hw_not hfr_a hk_a
                rw [Heap.applyPHeap_id] at happ_F
                split_ifs at happ_F with hlt_m
                injection happ_F with heqF; injection heqF with hHeq hreq
                subst hHeq; subst hreq
                have hq_mem : φ₁ u_F ∈ H₂_1.polyIdChildren .id (φ₁ u_F) := by
                  simp
                obtain ⟨hq_lt_w, hq_rec⟩ := hch_F (φ₁ u_F) hq_mem
                have hmb_eq : memo_bef w (φ₁ u_F) = memo (φ₁ u_F) := (hmb_F _ hq_mem).1
                have huF_a : u_F < H_a.len := Nat.lt_of_lt_of_le huF_lt hMI_a.1.len_le
                have hρ_a : ∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_a.len := fun p hp ↦
                  ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
                    (Heap.prefix_trans hp_c1 hMI_a.1).len_le⟩
                have h0_ap := mk_dpInTable hMI_a.2.1 hamb_U (ctrl := .applyP fd .id u_F)
                  ⟨hfd_in, hpolys_sub fd hfd_in .id hF_sub, huF_a⟩
                  hρ_a hk_a (hms_of_MI hMI_a)
                have hstep_id : dpCekStep ⟨H_a.nodes, .applyP fd .id u_F, ρ_c, k_a, m_a :: ms⟩ =
                    some ⟨H_a.nodes, .foldCall fd u_F, ρ_c, k_a, m_a :: ms⟩ := rfl
                obtain ⟨n_fc, H_b, r_b, φ_b, m_b, Done_b, hp_ab, hsub_D, hle_q, _, hMI_b_q,
                  hφ_ag, hnew_b, hrun_fc, hinv_fc, hrb_lt, hφb_r, hn_fc⟩ :=
                  ih_fc (φ₁ u_F) hq_lt_w u_F huF_lt rfl hq_rec
                    (hMI_mono_B (by omega) hMI_a) hk_a
                have hlt_w_new : ∀ q ∈ Done_b \ Done_a, q < w :=
                  fun q hq ↦ lt_of_le_of_lt (hle_q q hq) hq_lt_w
                have hw_not_b : w ∉ Done_b := fun hwb ↦ by
                  have := hlt_w_new w (Finset.mem_sdiff.mpr ⟨hwb, hw_not⟩); omega
                have hMI_b : MemoInv H_b φ_b m_b Done_b (w - 1) := by
                  refine ⟨hMI_b_q.1, hMI_b_q.2.1, hMI_b_q.2.2.1, hMI_b_q.2.2.2.1,
                    hMI_b_q.2.2.2.2.1, hMI_b_q.2.2.2.2.2.1,
                    fun q₂ hq₂ hq₂le hq₂not v hv ⟨hge, hlt⟩ ↦ ?_⟩
                  by_cases hva : v < H_a.len
                  · rw [hφ_ag v hva] at hge hlt
                    exact hMI_a.2.2.2.2.2.2 q₂ hq₂ hq₂le (fun h ↦ hq₂not (hsub_D h)) v hva
                      ⟨hge, hlt⟩
                  · obtain ⟨q', hq', h1', h2'⟩ := hnew_b v (Nat.le_of_not_lt hva) hv
                    have hq'_D : q' ∈ Done_b := (Finset.mem_sdiff.mp hq').1
                    have hne : q' ≠ q₂ := fun heq ↦ hq₂not (heq ▸ hq'_D)
                    have hq'_ws : q' ∈ (H₂_1.recNodes P' r₂).sort (· ≤ ·) :=
                      (Finset.mem_sort _).mpr (hMI_b_q.2.2.2.1 hq'_D)
                    have hq₂_ws : q₂ ∈ (H₂_1.recNodes P' r₂).sort (· ≤ ·) :=
                      (Finset.mem_sort _).mpr hq₂
                    rcases lt_or_gt_of_ne hne with hlt' | hgt'
                    · have := hdisj q' hq'_ws q₂ hq₂_ws hlt'; omega
                    · have := hdisj q₂ hq₂_ws q' hq'_ws hgt'; omega
                have hfr_b : ∀ v < H_b.len, ¬(H_F_s.len ≤ φ_b v ∧ φ_b v < (H_next w).len) := by
                  intro v hv ⟨hge, hlt⟩
                  by_cases hva : v < H_a.len
                  · rw [hφ_ag v hva] at hge hlt; exact hfr_a v hva ⟨hge, hlt⟩
                  · obtain ⟨q', hq', _, h2'⟩ := hnew_b v (Nat.le_of_not_lt hva) hv
                    have hq'_ws : q' ∈ (H₂_1.recNodes P' r₂).sort (· ≤ ·) :=
                      (Finset.mem_sort _).mpr (hMI_b_q.2.2.2.1 (Finset.mem_sdiff.mp hq').1)
                    have h1 := hdisj q' hq'_ws w hw_ws (hlt_w_new q' hq')
                    have h2 := hp_Fs.len_le
                    omega
                obtain ⟨hrun_tot, hinv_tot⟩ := dpCekRun_step_cons h0_ap hstep_id hrun_fc hinv_fc
                refine ⟨1 + n_fc, H_b, r_b, φ_b, m_b, Done_b, hp_ab, hsub_D, hlt_w_new,
                  hw_not_b, hMI_b, hφ_ag, fun v hv1 hv2 ↦ Or.inl (hnew_b v hv1 hv2), hfr_b,
                  hrun_tot, hinv_tot, hrb_lt, by rw [hφb_r, hmb_eq], ?_⟩
                simp only [polyStepOverhead_id]
                split_ifs at hn_fc <;> omega
              | const A =>
                intro hF_sub u_F H_F_s H_F_e r_F H_a φ_a m_a Done_a k_a
                  huF_lt _ _ _ _ _ happ_F _ hMI_a hw_not hfr_a hk_a
                rw [Heap.applyPHeap_const] at happ_F
                split_ifs at happ_F with hlt_u
                injection happ_F with heqF; injection heqF with hHeq hreq
                subst hHeq; subst hreq
                have huF_a : u_F < H_a.len := Nat.lt_of_lt_of_le huF_lt hMI_a.1.len_le
                have hρ_a : ∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_a.len := fun p hp ↦
                  ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
                    (Heap.prefix_trans hp_c1 hMI_a.1).len_le⟩
                have h0_ap := mk_dpInTable hMI_a.2.1 hamb_U (ctrl := .applyP fd (.const A) u_F)
                  ⟨hfd_in, hpolys_sub fd hfd_in (.const A) hF_sub, huF_a⟩
                  hρ_a hk_a (hms_of_MI hMI_a)
                have h1_ap := mk_dpInTable hMI_a.2.1 hamb_U (ctrl := .val u_F)
                  huF_a hρ_a hk_a (hms_of_MI hMI_a)
                have hstep_c : dpCekStep ⟨H_a.nodes, .applyP fd (.const A) u_F, ρ_c, k_a,
                      m_a :: ms⟩ = some ⟨H_a.nodes, .val u_F, ρ_c, k_a, m_a :: ms⟩ := rfl
                obtain ⟨hrun_c, hinv_c⟩ := dpCekRun_step_cons (n := 0) h0_ap hstep_c rfl
                  (fun t ht ↦ by
                    have ht0 : t = 0 := by omega
                    subst ht0; exact h1_ap)
                exact ⟨1, H_a, u_F, φ_a, m_a, Done_a, Heap.prefix_refl _, Finset.Subset.refl _,
                  fun _ h ↦ by simp at h, hw_not, hMI_a, fun _ _ ↦ rfl,
                  fun _ h1 h2 ↦ by omega, hfr_a, hrun_c, hinv_c,
                  huF_a, hMI_a.2.2.1 u_F huF_lt, by simp⟩
              | sum F₁ F₂ ih₁_F ih₂_F =>
                intro hF_sub u_F H_F_s H_F_e r_F H_a φ_a m_a Done_a k_a
                  huF_lt huF_ty hch_F hp_Fs hp_Fe hp_Fa happ_F hmb_F hMI_a hw_not hfr_a hk_a
                have huF_lt2 := huF_ty.lt_len
                have hwt_uF := huF_ty; rw [H₂_1.hasType_eq huF_lt2] at hwt_uF
                have hnd_uF_eq := hemb₁.node_eq huF_lt
                rw [hp_H21.getElem_eq huF_lt2] at hnd_uF_eq
                cases hnd_uF : H_c1.nodes[u_F]'huF_lt with
                | inj b_u t₁' t₂' c_u =>
                  rw [hnd_uF] at hnd_uF_eq
                  have hnd_d : H₂_1.nodes[φ₁ u_F]'huF_lt2 = .inj b_u t₁' t₂' (φ₁ c_u) := by
                    simpa using hnd_uF_eq.symm
                  rw [hnd_d] at hwt_uF
                  have hcu_lt : c_u < H_c1.len :=
                    Nat.lt_trans (H_c1.acyclic u_F huF_lt c_u (by simp [hnd_uF]))
                      huF_lt
                  have hF₁_sub : F₁ ∈ polySub P' :=
                    polySub_subset_of_mem hF_sub F₁ (by simp [mem_polySub_self])
                  have hF₂_sub : F₂ ∈ polySub P' :=
                    polySub_subset_of_mem hF_sub F₂ (by simp [mem_polySub_self])
                  have hpoly_sum : (PolyF.sum F₁ F₂, fd.γ) ∈ tbl.polys :=
                    hpolys_sub fd hfd_in (.sum F₁ F₂) hF_sub
                  have huF_a : u_F < H_a.len := Nat.lt_of_lt_of_le huF_lt hMI_a.1.len_le
                  have hnd_uF_a : H_a.nodes[u_F]? = some (.inj b_u t₁' t₂' c_u) := by
                    rw [hMI_a.1.getElem?_eq huF_lt, List.getElem?_eq_getElem huF_lt, hnd_uF]
                  have hρ_a : ∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_a.len := fun p hp ↦
                    ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
                      (Heap.prefix_trans hp_c1 hMI_a.1).len_le⟩
                  have h0_ap := mk_dpInTable hMI_a.2.1 hamb_U
                    (ctrl := .applyP fd (.sum F₁ F₂) u_F)
                    ⟨hfd_in, hpoly_sum, huF_a⟩ hρ_a hk_a (hms_of_MI hMI_a)
                  have hstep_s : dpCekStep ⟨H_a.nodes, .applyP fd (.sum F₁ F₂) u_F, ρ_c, k_a,
                        m_a :: ms⟩ =
                      some ⟨H_a.nodes, .applyP fd (if b_u then F₁ else F₂) c_u, ρ_c,
                        .apInj b_u F₁ F₂ fd.γ :: k_a, m_a :: ms⟩ := by
                    simp [hnd_uF_a]
                  have hk_a1 : ∀ fr ∈ (DpCekFrame.apInj b_u F₁ F₂ fd.γ :: k_a),
                      fr.InTable tbl H_a.len := fun fr hfr ↦ by
                    rcases List.mem_cons.mp hfr with rfl | hfr'
                    · exact hpoly_sum
                    · exact hk_a fr hfr'
                  rw [Heap.applyPHeap_sum] at happ_F
                  rw [List.getElem?_eq_getElem huF_lt2, hnd_d] at happ_F
                  have hsub_run : ∃ (H_F_pre : Heap) (r_pre : ℕ) (hpre_lt : r_pre < H_F_pre.len),
                      H_F_s.Prefix H_F_pre ∧
                      H_F_e = H_F_pre.push (.inj b_u (F₁.applyNorm γ) (F₂.applyNorm γ) r_pre)
                        (children_inj_lt hpre_lt) ∧
                      r_F = H_F_pre.len ∧
                      ∃ (n_sub : ℕ) (H_mid : Heap) (r_mid : ℕ) (φ_mid : ℕ → ℕ)
                        (m_mid : List (ℕ × ℕ)) (Done_mid : Finset ℕ),
                        H_a.Prefix H_mid ∧ Done_a ⊆ Done_mid ∧
                        (∀ q ∈ Done_mid \ Done_a, q < w) ∧ w ∉ Done_mid ∧
                        MemoInv H_mid φ_mid m_mid Done_mid (w - 1) ∧
                        (∀ v < H_a.len, φ_mid v = φ_a v) ∧
                        (∀ v, H_a.len ≤ v → v < H_mid.len →
                          (∃ q ∈ Done_mid \ Done_a,
                            (H_bef q).len ≤ φ_mid v ∧ φ_mid v < (H_next q).len) ∨
                          (H_F_s.len ≤ φ_mid v ∧ φ_mid v < H_F_pre.len)) ∧
                        (∀ v < H_mid.len, ¬(H_F_pre.len ≤ φ_mid v ∧ φ_mid v < (H_next w).len)) ∧
                        dpCekRun n_sub ⟨H_a.nodes, .applyP fd (if b_u then F₁ else F₂) c_u, ρ_c,
                          .apInj b_u F₁ F₂ fd.γ :: k_a, m_a :: ms⟩ =
                          ⟨H_mid.nodes, .val r_mid, ρ_c,
                            .apInj b_u F₁ F₂ fd.γ :: k_a, m_mid :: ms⟩ ∧
                        (∀ t ≤ n_sub, (dpCekRun t ⟨H_a.nodes,
                          .applyP fd (if b_u then F₁ else F₂) c_u, ρ_c,
                          .apInj b_u F₁ F₂ fd.γ :: k_a, m_a :: ms⟩).InTable tbl U_all) ∧
                        r_mid < H_mid.len ∧ φ_mid r_mid = r_pre ∧
                        n_sub ≤ max (polyStepOverhead F₁) (polyStepOverhead F₂) +
                          (Done_mid \ Done_a).sum C := by
                    cases b_u with
                    | true =>
                      simp only [↓reduceIte,
                        PolyF.applyNorm_sum,
                        NormTy.sum.injEq] at hwt_uF ⊢
                      dsimp only at happ_F
                      cases ha1 : H₂_1.applyPHeap F₁ γ (memo_bef w) (φ₁ c_u) H_F_s with
                      | none => rw [ha1] at happ_F; simp at happ_F
                      | some p1 =>
                        rcases p1 with ⟨H_pre, r_pre⟩; rw [ha1] at happ_F; dsimp only at happ_F
                        split_ifs at happ_F with hpre_lt
                        injection happ_F with heqF; injection heqF with hHeq hreq
                        subst hHeq; subst hreq
                        have hch_eq : H₂_1.polyIdChildren (.sum F₁ F₂) (φ₁ u_F) =
                            H₂_1.polyIdChildren F₁ (φ₁ c_u) := by
                          conv_lhs => simp only [Heap.polyIdChildren_prod, Heap.polyIdChildren_sum]
                          rw [List.getElem?_eq_getElem huF_lt2, hnd_d]
                        obtain ⟨hp_s_pre, _⟩ := Heap.applyPHeap_prefix_only ha1
                        have hp_pre_arg := Heap.prefix_trans
                          (H_pre.prefix_push _ (children_inj_lt hpre_lt)) hp_Fa
                        obtain ⟨n_s, H_m, r_m, φ_m, m_m, D_m, h1, h2, h3, h4, h5, h6, h7, h8,
                          h9, h10, h11, h12, h13⟩ :=
                          ih₁_F hF₁_sub hcu_lt (hwt_uF.1.1 ▸ hwt_uF.2) (by rwa [← hch_eq]) hp_Fs
                            hp_s_pre hp_pre_arg ha1 (by rwa [← hch_eq]) hMI_a hw_not hfr_a hk_a1
                        exact ⟨H_pre, r_pre, hpre_lt, hp_s_pre, rfl, rfl,
                          n_s, H_m, r_m, φ_m, m_m, D_m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
                          h11, h12, le_trans h13 (Nat.add_le_add_right (le_max_left _ _) _)⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte,
                        PolyF.applyNorm_sum, NormTy.sum.injEq] at hwt_uF ⊢
                      dsimp only at happ_F
                      cases ha2 : H₂_1.applyPHeap F₂ γ (memo_bef w) (φ₁ c_u) H_F_s with
                      | none => rw [ha2] at happ_F; simp at happ_F
                      | some p2 =>
                        rcases p2 with ⟨H_pre, r_pre⟩; rw [ha2] at happ_F; dsimp only at happ_F
                        split_ifs at happ_F with hpre_lt
                        injection happ_F with heqF; injection heqF with hHeq hreq
                        subst hHeq; subst hreq
                        have hch_eq : H₂_1.polyIdChildren (.sum F₁ F₂) (φ₁ u_F) =
                            H₂_1.polyIdChildren F₂ (φ₁ c_u) := by
                          conv_lhs => simp only [Heap.polyIdChildren_prod, Heap.polyIdChildren_sum]
                          rw [List.getElem?_eq_getElem huF_lt2, hnd_d]
                        obtain ⟨hp_s_pre, _⟩ := Heap.applyPHeap_prefix_only ha2
                        have hp_pre_arg := Heap.prefix_trans
                          (H_pre.prefix_push _ (children_inj_lt hpre_lt)) hp_Fa
                        obtain ⟨n_s, H_m, r_m, φ_m, m_m, D_m, h1, h2, h3, h4, h5, h6, h7, h8,
                          h9, h10, h11, h12, h13⟩ :=
                          ih₂_F hF₂_sub hcu_lt (hwt_uF.1.2 ▸ hwt_uF.2) (by rwa [← hch_eq]) hp_Fs
                            hp_s_pre hp_pre_arg ha2 (by rwa [← hch_eq]) hMI_a hw_not hfr_a hk_a1
                        exact ⟨H_pre, r_pre, hpre_lt, hp_s_pre, rfl, rfl,
                          n_s, H_m, r_m, φ_m, m_m, D_m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
                          h11, h12, le_trans h13 (Nat.add_le_add_right (le_max_right _ _) _)⟩
                  obtain ⟨H_F_pre, r_pre, hpre_lt, hp_s_pre, hHFe_eq, hrF_eq,
                    n_sub, H_mid, r_mid, φ_mid, m_mid, Done_mid, hp_a_mid, hsub_D, hlt_w_D,
                    hw_not_m, hMI_mid, hφ_m_ag, hnew_mid, hfr_mid, hrun_sub, hinv_sub,
                    hrm_lt, hφm_r, hn_sub⟩ := hsub_run
                  subst hHFe_eq; subst hrF_eq
                  set nd_inj := VNode.inj b_u (F₁.applyNorm γ) (F₂.applyNorm γ) r_mid
                  set H_b := H_mid.push nd_inj (children_inj_lt hrm_lt)
                  set φ_b := Function.update φ_mid H_mid.len H_F_pre.len
                  have hp_Fe_amb : (H_F_pre.push
                      (.inj b_u (F₁.applyNorm γ) (F₂.applyNorm γ) r_pre)
                      (children_inj_lt hpre_lt)).Prefix H_amb :=
                    Heap.prefix_trans (Heap.prefix_trans hp_Fa hp_next_w)
                      (Heap.prefix_trans hp_fin_w hp_amb)
                  have hidx : H_F_pre.len < H_amb.len :=
                    Nat.lt_of_lt_of_le (H_F_pre.lt_len_push _ _) hp_Fe_amb.len_le
                  have hnd_eq : nd_inj.mapChildren φ_mid = H_amb.nodes[H_F_pre.len]'hidx := by
                    rw [hp_Fe_amb.getElem_eq (H_F_pre.lt_len_push _ _), Heap.getElem_push_self]
                    simp [nd_inj, hφm_r]
                  have hfresh_idx : ∀ v < H_mid.len, φ_mid v ≠ H_F_pre.len := fun v hv heq ↦
                    hfr_mid v hv ⟨by omega, by
                      have h1 := (Heap.prefix_trans hp_Fa hp_next_w).len_le
                      rw [Heap.len_push] at h1; omega⟩
                  have hemb_b : HeapEmbed H_b H_amb φ_b :=
                    hMI_mid.2.1.push nd_inj (children_inj_lt hrm_lt) hidx hfresh_idx hnd_eq
                  have hp_m_b := H_mid.prefix_push nd_inj (children_inj_lt hrm_lt)
                  have hMI_b : MemoInv H_b φ_b m_mid Done_mid (w - 1) :=
                    hMI_extend_hi hMI_mid hp_m_b hemb_b
                      (fun v hv ↦ Function.update_of_ne (Nat.ne_of_lt hv) _ _) hw_rec (by omega)
                      (fun v hv1 hv2 ↦ by
                        rw [Heap.len_push] at hv2
                        have hveq : v = H_mid.len := by omega
                        subst hveq; simp only [φ_b, Function.update_self]
                        have h1 := (Heap.prefix_trans hp_Fs hp_s_pre).len_le
                        have h2 := (Heap.prefix_trans hp_Fa hp_next_w).len_le
                        rw [Heap.len_push] at h2; omega)
                  have hp_a_b := Heap.prefix_trans hp_a_mid hp_m_b
                  have hstep_push : dpCekStep ⟨H_mid.nodes, .val r_mid, ρ_c,
                        .apInj b_u F₁ F₂ fd.γ :: k_a, m_mid :: ms⟩ =
                      some ⟨H_b.nodes, .val H_mid.len, ρ_c, k_a, m_mid :: ms⟩ := rfl
                  have hfin_ap := mk_dpInTable hemb_b hamb_U (ctrl := .val H_mid.len)
                    (H_mid.lt_len_push _ _)
                    (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
                      (Heap.prefix_trans hp_c1 hMI_b.1).len_le⟩)
                    (fun fr hfr ↦ (hk_a fr hfr).mono hp_a_b.len_le) (hms_of_MI hMI_b)
                  obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_ap hstep_s hrun_sub hinv_sub
                  obtain ⟨hrunB, hinvB⟩ := dpCekRun_step_snoc hrunA hinvA hstep_push hfin_ap
                  refine ⟨1 + n_sub + 1, H_b, H_mid.len, φ_b, m_mid, Done_mid, hp_a_b,
                    hsub_D, hlt_w_D, hw_not_m, hMI_b,
                    fun v hv ↦ by
                      dsimp only [φ_b]
                      rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv
                        hp_a_mid.len_le)), hφ_m_ag v hv],
                    fun v hv1 hv2 ↦ ?_, fun v hv ⟨hge, hlt⟩ ↦ ?_, hrunB, hinvB,
                    H_mid.lt_len_push _ _, by simp [φ_b],
                    by simp only [polyStepOverhead_sum]; omega⟩
                  · rw [Heap.len_push] at hv2
                    by_cases hvm : v < H_mid.len
                    · dsimp only [φ_b]; rw [Function.update_of_ne (Nat.ne_of_lt hvm)]
                      rcases hnew_mid v hv1 hvm with hq | ⟨h1, h2⟩
                      · exact Or.inl hq
                      · exact Or.inr ⟨h1, by rw [Heap.len_push]; omega⟩
                    · have hveq : v = H_mid.len := by omega
                      subst hveq; right; simp only [φ_b, Function.update_self, Heap.len_push]
                      exact ⟨hp_s_pre.len_le, by omega⟩
                  · rw [Heap.len_push] at hv hge
                    by_cases hvm : v < H_mid.len
                    · dsimp only [φ_b] at hge hlt
                      rw [Function.update_of_ne (Nat.ne_of_lt hvm)] at hge hlt
                      exact hfr_mid v hvm ⟨by omega, hlt⟩
                    · have hveq : v = H_mid.len := by omega
                      subst hveq; simp only [φ_b, Function.update_self] at hge; omega
                | _ =>
                  rw [hnd_uF] at hnd_uF_eq
                  rw [← hnd_uF_eq] at hwt_uF
                  simp at hwt_uF
              | prod F₁ F₂ ih₁_F ih₂_F =>
                intro hF_sub u_F H_F_s H_F_e r_F H_a φ_a m_a Done_a k_a
                  huF_lt huF_ty hch_F hp_Fs hp_Fe hp_Fa happ_F hmb_F hMI_a hw_not hfr_a hk_a
                have huF_lt2 := huF_ty.lt_len
                have hwt_uF := huF_ty; rw [H₂_1.hasType_eq huF_lt2] at hwt_uF
                have hnd_uF_eq := hemb₁.node_eq huF_lt
                rw [hp_H21.getElem_eq huF_lt2] at hnd_uF_eq
                cases hnd_uF : H_c1.nodes[u_F]'huF_lt with
                | pair t₁' t₂' c₁_u c₂_u =>
                  rw [hnd_uF] at hnd_uF_eq
                  have hnd_d : H₂_1.nodes[φ₁ u_F]'huF_lt2 =
                      .pair t₁' t₂' (φ₁ c₁_u) (φ₁ c₂_u) := by
                    simpa using hnd_uF_eq.symm
                  rw [hnd_d] at hwt_uF
                  simp only [
                    PolyF.applyNorm_prod,
                    NormTy.prod.injEq] at hwt_uF
                  obtain ⟨⟨ht1_eq, ht2_eq⟩, hc₁_ty, hc₂_ty⟩ := hwt_uF
                  have hc₁_lt : c₁_u < H_c1.len :=
                    Nat.lt_trans (H_c1.acyclic u_F huF_lt c₁_u (by simp [hnd_uF]))
                      huF_lt
                  have hc₂_lt : c₂_u < H_c1.len :=
                    Nat.lt_trans (H_c1.acyclic u_F huF_lt c₂_u (by simp [hnd_uF]))
                      huF_lt
                  have hch_eq : H₂_1.polyIdChildren (.prod F₁ F₂) (φ₁ u_F) =
                      H₂_1.polyIdChildren F₁ (φ₁ c₁_u) ∪ H₂_1.polyIdChildren F₂ (φ₁ c₂_u) := by
                    conv_lhs => rw [Heap.polyIdChildren_prod]
                    rw [List.getElem?_eq_getElem huF_lt2, hnd_d]
                  rw [Heap.applyPHeap_prod] at happ_F
                  rw [List.getElem?_eq_getElem huF_lt2, hnd_d] at happ_F
                  dsimp only at happ_F
                  cases ha1 : H₂_1.applyPHeap F₁ γ (memo_bef w) (φ₁ c₁_u) H_F_s with
                  | none => rw [ha1] at happ_F; simp at happ_F
                  | some p1 =>
                    rcases p1 with ⟨H_F_1, r₁_d⟩; rw [ha1] at happ_F; dsimp only at happ_F
                    cases ha2 : H₂_1.applyPHeap F₂ γ (memo_bef w) (φ₁ c₂_u) H_F_1 with
                    | none => rw [ha2] at happ_F; simp at happ_F
                    | some p2 =>
                      rcases p2 with ⟨H_F_2, r₂_d⟩; rw [ha2] at happ_F; dsimp only at happ_F
                      split_ifs at happ_F with hr₁_lt hr₂_lt
                      injection happ_F with heqF; injection heqF with hHeq hreq
                      subst hHeq; subst hreq
                      obtain ⟨hp_s_1, _⟩ := Heap.applyPHeap_prefix_only ha1
                      obtain ⟨hp_1_2, _⟩ := Heap.applyPHeap_prefix_only ha2
                      have hp_2_e := H_F_2.prefix_push
                        (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_d r₂_d)
                        (children_pair_lt hr₁_lt hr₂_lt)
                      have hF₁_sub : F₁ ∈ polySub P' :=
                        polySub_subset_of_mem hF_sub F₁ (by simp [mem_polySub_self])
                      have hF₂_sub : F₂ ∈ polySub P' :=
                        polySub_subset_of_mem hF_sub F₂ (by simp [mem_polySub_self])
                      have hpoly_pr : (PolyF.prod F₁ F₂, fd.γ) ∈ tbl.polys :=
                        hpolys_sub fd hfd_in (.prod F₁ F₂) hF_sub
                      have huF_a : u_F < H_a.len := Nat.lt_of_lt_of_le huF_lt hMI_a.1.len_le
                      have hc₂_a : c₂_u < H_a.len := Nat.lt_of_lt_of_le hc₂_lt hMI_a.1.len_le
                      have hnd_uF_a : H_a.nodes[u_F]? = some (.pair t₁' t₂' c₁_u c₂_u) := by
                        rw [hMI_a.1.getElem?_eq huF_lt, List.getElem?_eq_getElem huF_lt, hnd_uF]
                      have hρ_a : ∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_a.len := fun p hp ↦
                        ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
                          (Heap.prefix_trans hp_c1 hMI_a.1).len_le⟩
                      have h0_ap := mk_dpInTable hMI_a.2.1 hamb_U
                        (ctrl := .applyP fd (.prod F₁ F₂) u_F)
                        ⟨hfd_in, hpoly_pr, huF_a⟩ hρ_a hk_a (hms_of_MI hMI_a)
                      have hstep_p0 : dpCekStep ⟨H_a.nodes, .applyP fd (.prod F₁ F₂) u_F, ρ_c,
                            k_a, m_a :: ms⟩ =
                          some ⟨H_a.nodes, .applyP fd F₁ c₁_u, ρ_c,
                            .apPair1 fd F₁ F₂ c₂_u :: k_a, m_a :: ms⟩ := by
                        simp [hnd_uF_a]
                      have hk_a1 : ∀ fr ∈ (DpCekFrame.apPair1 fd F₁ F₂ c₂_u :: k_a),
                          fr.InTable tbl H_a.len := fun fr hfr ↦ by
                        rcases List.mem_cons.mp hfr with rfl | hfr'
                        · exact ⟨hfd_in, hpoly_pr, hc₂_a⟩
                        · exact hk_a fr hfr'
                      obtain ⟨n₁_p, H_1, r₁_c, φ₁_p, m_1, Done_1, hp_a_1, hsub_D1, hlt_D1,
                        hw_not_1, hMI_1, hφ1_ag, hnew_1, hfr_1, hrun_p1, hinv_p1,
                        hr1_lt_c, hφ1_rc, hn1_p⟩ :=
                        ih₁_F hF₁_sub hc₁_lt (ht1_eq ▸ hc₁_ty)
                          (fun q hq ↦ hch_F q (by rw [hch_eq]; exact Finset.mem_union_left _ hq))
                          hp_Fs hp_s_1 (Heap.prefix_trans (Heap.prefix_trans hp_1_2 hp_2_e) hp_Fa)
                          ha1
                          (fun q hq ↦ hmb_F q (by rw [hch_eq]; exact Finset.mem_union_left _ hq))
                          hMI_a hw_not hfr_a hk_a1
                      have hstep_p1 : dpCekStep ⟨H_1.nodes, .val r₁_c, ρ_c,
                            .apPair1 fd F₁ F₂ c₂_u :: k_a, m_1 :: ms⟩ =
                          some ⟨H_1.nodes, .applyP fd F₂ c₂_u, ρ_c,
                            .apPair2 F₁ F₂ fd.γ r₁_c :: k_a, m_1 :: ms⟩ := rfl
                      have hk_a2 : ∀ fr ∈ (DpCekFrame.apPair2 F₁ F₂ fd.γ r₁_c :: k_a),
                          fr.InTable tbl H_1.len := fun fr hfr ↦ by
                        rcases List.mem_cons.mp hfr with rfl | hfr'
                        · exact ⟨hpoly_pr, hr1_lt_c⟩
                        · exact (hk_a fr hfr').mono hp_a_1.len_le
                      obtain ⟨n₂_p, H_2, r₂_c, φ₂_p, m_2, Done_2, hp_1_2c, hsub_D2, hlt_D2,
                        hw_not_2, hMI_2, hφ2_ag, hnew_2, hfr_2, hrun_p2, hinv_p2,
                        hr2_lt_c, hφ2_rc, hn2_p⟩ :=
                        ih₂_F hF₂_sub hc₂_lt (ht2_eq ▸ hc₂_ty)
                          (fun q hq ↦ hch_F q (by rw [hch_eq]; exact Finset.mem_union_right _ hq))
                          (Heap.prefix_trans hp_Fs hp_s_1) hp_1_2 (Heap.prefix_trans hp_2_e hp_Fa)
                          ha2
                          (fun q hq ↦ by
                            have ⟨h1, h2⟩ := hmb_F q
                              (by rw [hch_eq]; exact Finset.mem_union_right _ hq)
                            exact ⟨h1, h2.mono hp_s_1⟩)
                          hMI_1 hw_not_1 hfr_1 hk_a2
                      have hr1_lt2 : r₁_c < H_2.len := Nat.lt_of_lt_of_le hr1_lt_c hp_1_2c.len_le
                      have hφ2_r1 : φ₂_p r₁_c = r₁_d := by rw [hφ2_ag r₁_c hr1_lt_c, hφ1_rc]
                      set nd_pr := VNode.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_c r₂_c
                      set H_b := H_2.push nd_pr (children_pair_lt hr1_lt2 hr2_lt_c)
                      set φ_b := Function.update φ₂_p H_2.len H_F_2.len
                      have hp_Fe_amb : (H_F_2.push
                          (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁_d r₂_d)
                          (children_pair_lt hr₁_lt hr₂_lt)).Prefix H_amb :=
                        Heap.prefix_trans (Heap.prefix_trans hp_Fa hp_next_w)
                          (Heap.prefix_trans hp_fin_w hp_amb)
                      have hidx : H_F_2.len < H_amb.len :=
                        Nat.lt_of_lt_of_le (H_F_2.lt_len_push _ _) hp_Fe_amb.len_le
                      have hnd_eq : nd_pr.mapChildren φ₂_p = H_amb.nodes[H_F_2.len]'hidx := by
                        rw [hp_Fe_amb.getElem_eq (H_F_2.lt_len_push _ _), Heap.getElem_push_self]
                        simp [nd_pr, hφ2_r1, hφ2_rc]
                      have hfresh_idx : ∀ v < H_2.len, φ₂_p v ≠ H_F_2.len := fun v hv heq ↦
                        hfr_2 v hv ⟨by omega, by
                          have h1 := (Heap.prefix_trans hp_Fa hp_next_w).len_le
                          rw [Heap.len_push] at h1; omega⟩
                      have hemb_b : HeapEmbed H_b H_amb φ_b :=
                        hMI_2.2.1.push nd_pr (children_pair_lt hr1_lt2 hr2_lt_c) hidx
                          hfresh_idx hnd_eq
                      have hp_2_b := H_2.prefix_push nd_pr (children_pair_lt hr1_lt2 hr2_lt_c)
                      have hMI_b : MemoInv H_b φ_b m_2 Done_2 (w - 1) :=
                        hMI_extend_hi hMI_2 hp_2_b hemb_b
                          (fun v hv ↦ Function.update_of_ne (Nat.ne_of_lt hv) _ _)
                          hw_rec (by omega)
                          (fun v hv1 hv2 ↦ by
                            rw [Heap.len_push] at hv2
                            have hveq : v = H_2.len := by omega
                            subst hveq; simp only [φ_b, Function.update_self]
                            have h1 := (Heap.prefix_trans hp_Fs
                              (Heap.prefix_trans hp_s_1 hp_1_2)).len_le
                            have h2 := (Heap.prefix_trans hp_Fa hp_next_w).len_le
                            rw [Heap.len_push] at h2; omega)
                      have hp_a_2 := Heap.prefix_trans hp_a_1 hp_1_2c
                      have hp_a_b := Heap.prefix_trans hp_a_2 hp_2_b
                      have hstep_p2 : dpCekStep ⟨H_2.nodes, .val r₂_c, ρ_c,
                            .apPair2 F₁ F₂ fd.γ r₁_c :: k_a, m_2 :: ms⟩ =
                          some ⟨H_b.nodes, .val H_2.len, ρ_c, k_a, m_2 :: ms⟩ := rfl
                      have hfin_ap := mk_dpInTable hemb_b hamb_U (ctrl := .val H_2.len)
                        (H_2.lt_len_push _ _)
                        (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
                          (Heap.prefix_trans hp_c1 hMI_b.1).len_le⟩)
                        (fun fr hfr ↦ (hk_a fr hfr).mono hp_a_b.len_le) (hms_of_MI hMI_b)
                      obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_ap hstep_p0 hrun_p1 hinv_p1
                      obtain ⟨hrunB, hinvB⟩ :=
                        dpCekRun_step_cons (hrun_p1 ▸ hinv_p1 n₁_p (le_refl _))
                          hstep_p1 hrun_p2 hinv_p2
                      obtain ⟨hrunC, hinvC⟩ := dpCekRun_trans_inTable hrunA hinvA hrunB hinvB
                      obtain ⟨hrunD, hinvD⟩ := dpCekRun_step_snoc hrunC hinvC hstep_p2 hfin_ap
                      have hsum_D := finset_sum_sdiff_add hsub_D1 hsub_D2 C
                      refine ⟨1 + n₁_p + (1 + n₂_p) + 1, H_b, H_2.len, φ_b, m_2, Done_2,
                        hp_a_b, Finset.Subset.trans hsub_D1 hsub_D2,
                        fun q hq ↦ by
                          by_cases hq1 : q ∈ Done_1
                          · exact hlt_D1 q (Finset.mem_sdiff.mpr ⟨hq1, (Finset.mem_sdiff.mp hq).2⟩)
                          · exact hlt_D2 q (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, hq1⟩),
                        hw_not_2, hMI_b,
                        fun v hv ↦ by
                          have hv1 := Nat.lt_of_lt_of_le hv hp_a_1.len_le
                          have hv2 := Nat.lt_of_lt_of_le hv1 hp_1_2c.len_le
                          dsimp only [φ_b]
                          rw [Function.update_of_ne (Nat.ne_of_lt hv2), hφ2_ag v hv1, hφ1_ag v hv],
                        fun v hv1 hv2 ↦ ?_, fun v hv ⟨hge, hlt⟩ ↦ ?_,
                        hrunD, hinvD, H_2.lt_len_push _ _, by simp [φ_b],
                        by simp only [
                             polyStepOverhead_prod]; omega⟩
                      · rw [Heap.len_push] at hv2
                        by_cases hv2' : v < H_2.len
                        · dsimp only [φ_b]; rw [Function.update_of_ne (Nat.ne_of_lt hv2')]
                          by_cases hv1' : v < H_1.len
                          · rw [hφ2_ag v hv1']
                            rcases hnew_1 v hv1 hv1' with ⟨q, hq, h1, h2⟩ | ⟨h1, h2⟩
                            · exact Or.inl ⟨q, Finset.mem_sdiff.mpr
                                ⟨hsub_D2 (Finset.mem_sdiff.mp hq).1, (Finset.mem_sdiff.mp hq).2⟩,
                                h1, h2⟩
                            · exact Or.inr ⟨h1, Nat.lt_of_lt_of_le h2
                                (Heap.prefix_trans hp_1_2 hp_2_e).len_le⟩
                          · rcases hnew_2 v (Nat.le_of_not_lt hv1') hv2' with
                              ⟨q, hq, h1, h2⟩ | ⟨h1, h2⟩
                            · exact Or.inl ⟨q, Finset.mem_sdiff.mpr
                                ⟨(Finset.mem_sdiff.mp hq).1,
                                  fun hDa ↦ (Finset.mem_sdiff.mp hq).2 (hsub_D1 hDa)⟩, h1, h2⟩
                            · exact Or.inr ⟨le_trans hp_s_1.len_le h1,
                                Nat.lt_of_lt_of_le h2 hp_2_e.len_le⟩
                        · have hveq : v = H_2.len := by omega
                          subst hveq; right; simp only [φ_b, Function.update_self, Heap.len_push]
                          exact ⟨(Heap.prefix_trans hp_s_1 hp_1_2).len_le, by omega⟩
                      · rw [Heap.len_push] at hv hge
                        by_cases hv2' : v < H_2.len
                        · dsimp only [φ_b] at hge hlt
                          rw [Function.update_of_ne (Nat.ne_of_lt hv2')] at hge hlt
                          exact hfr_2 v hv2' ⟨by omega, hlt⟩
                        · have hveq : v = H_2.len := by omega
                          subst hveq; simp only [φ_b, Function.update_self] at hge; omega
                | _ =>
                  rw [hnd_uF] at hnd_uF_eq
                  rw [← hnd_uF_eq] at hwt_uF
                  simp at hwt_uF
            -- Execute `applyP P' c_u`, then `foldFinish` (`e₀`), then `foldStore`!
            have hk_f1 : ∀ fr ∈ (DpCekFrame.foldFinish fd u :: k_f),
                fr.InTable tbl H_cur.len := fun fr hfr ↦ by
              rcases List.mem_cons.mp hfr with rfl | hfr'
              · exact ⟨hfd_in, hu_cur⟩
              · exact hk_f fr hfr'
            obtain ⟨n_ap, H_b, r_b, φ_b, m_b, Done_b, hp_c_b, hsub_Db, hlt_w_Db, hw_not_b,
              hMI_b, hφb_ag, hnew_b, hfr_b, hrun_ap, hinv_ap, hrb_lt, hφb_r, hn_ap⟩ :=
              happlyP_sim P' (mem_polySub_self P') hcu_lt
                (by rw [hcu_eq]; exact hcw_ty) (by rw [hcu_eq]; exact hch_spec)
                (Heap.prefix_refl _) hp_arg_w (Heap.prefix_refl _)
                (by rw [hcu_eq]; exact happ_w) (by rw [hcu_eq]; exact hmb_w)
                (hMI_mono_B (by omega) hMI) hw_done
                (hMI.2.2.2.2.2.2 w hw_rec (le_refl w) hw_done) hk_f1
            have hstep_fin : dpCekStep ⟨H_b.nodes, .val r_b, ρ_c,
                  .foldFinish fd u :: k_f, m_b :: ms⟩ =
                some ⟨H_b.nodes, .expr e₀, (z, r_b) :: ρ_c, .foldStore u :: k_f, m_b :: ms⟩ := rfl
            have hwt_arg : Env.WellTyped (H_arg w) (Γ₀.extend z (P'.applyNorm γ))
                (θ_DP.extend z (r_arg w)) :=
              (hwt.mono (Heap.prefix_trans h₁.prefix_le
                (Heap.prefix_trans hp_bef_w hp_arg_w))).extend z ht_arg_w
            have henv_e0 : ∀ y ∈ e₀.fv, ∃ rc rd,
                Env.lookup ((z, r_b) :: ρ_c) y = some rc ∧
                Env.lookup (θ_DP.extend z (r_arg w)) y = some rd ∧
                rc < H_b.len ∧ φ_b rc = rd := by
              intro y hy
              by_cases hyz : y = z
              · subst hyz
                exact ⟨r_b, r_arg w, by simp, by simp [Env.extend_eq_cons],
                  hrb_lt, hφb_r⟩
              · obtain ⟨rc, rd, hlc, hld, hrlt, hφr⟩ := henv y (by simp [hy, hyz])
                have hrc_c1 : rc < H_c1.len := Nat.lt_of_lt_of_le hrlt hp_c1.len_le
                exact ⟨rc, rd, by simp [hyz, hlc],
                  by simp [Env.extend_eq_cons, hyz, hld],
                  Nat.lt_of_lt_of_le hrc_c1 hMI_b.1.len_le,
                  by rw [hMI_b.2.2.1 rc hrc_c1, hφ₁_ag rc hrlt, hφr]⟩
            have hρ_e0 : ∀ p ∈ ((z, r_b) :: ρ_c), p.1 ∈ tbl.vars ∧ p.2 < H_b.len := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨hz_in, hrb_lt⟩
              · exact ⟨(hρ p hp').1, Nat.lt_of_lt_of_le (hρ p hp').2
                  (Heap.prefix_trans hp_c1 hMI_b.1).len_le⟩
            have hk_e0 : ∀ fr ∈ (DpCekFrame.foldStore u :: k_f), fr.InTable tbl H_b.len :=
              fun fr hfr ↦ by
                rcases List.mem_cons.mp hfr with rfl | hfr'
                · exact Nat.lt_of_lt_of_le hu_lt hMI_b.1.len_le
                · exact (hk_f fr hfr').mono hp_c_b.len_le
            obtain ⟨n_e0, H_e, r_e, φ_e, hp_b_e, hrun_e0, hinv_e0, hemb_e, hφe_ag, hnew_e,
              hre_lt, hφe_r, hn_e0⟩ :=
              hfn he₀_in hwt_arg hst_w (Heap.prefix_trans hp_fin_w hp_amb) hamb_U
                hMI_b.2.1 hfr_b henv_e0 hρ_e0 hk_e0 (hms_of_MI hMI_b)
            have hstep_st : dpCekStep ⟨H_e.nodes, .val r_e, (z, r_b) :: ρ_c,
                  .foldStore u :: k_f, m_b :: ms⟩ =
                some ⟨H_e.nodes, .val r_e, ρ_c, k_f, ((u, r_e) :: m_b) :: ms⟩ := rfl
            have hMI_e_pre : MemoInv H_e φ_e m_b Done_b (w - 1) :=
              hMI_extend_hi hMI_b hp_b_e hemb_e hφe_ag hw_rec (by omega)
                (fun v hv1 hv2 ↦ by
                  have ⟨h1, h2⟩ := hnew_e v hv1 hv2
                  exact ⟨le_trans hp_arg_w.len_le h1, h2⟩)
            set Done_out := insert w Done_b
            have hMI_out : MemoInv H_e φ_e ((u, r_e) :: m_b) Done_out w := by
              refine ⟨hMI_e_pre.1, hemb_e, hMI_e_pre.2.2.1,
                Finset.insert_subset hw_rec hMI_e_pre.2.2.2.1, ?_, ?_, ?_⟩
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hpm
                · exact ⟨hu_lt, hre_lt, by rw [hφu]; exact Finset.mem_insert_self _ _,
                    by rw [hφu, hφe_r, hmw_eq]⟩
                · obtain ⟨h1, h2, h3, h4⟩ := hMI_e_pre.2.2.2.2.1 p hpm
                  exact ⟨h1, h2, Finset.mem_insert_of_mem h3, h4⟩
              · intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hqb
                · exact ⟨u, hu_lt, hφu, r_e, hre_lt, by simp,
                    by rw [hφe_r, hmw_eq]⟩
                · obtain ⟨uq, huq, hφuq, rq, hrq, hlu, hφrq⟩ := hMI_e_pre.2.2.2.2.2.1 q hqb
                  have huq_ne : uq ≠ u := fun heq ↦ by
                    rw [heq, hφu] at hφuq; exact hw_not_b (hφuq ▸ hqb)
                  exact ⟨uq, huq, hφuq, rq, hrq, by simp [huq_ne.symm, hlu], hφrq⟩
              · intro q hq hqle hqnot v hv hbd
                have hqne : q ≠ w := fun heq ↦ hqnot (heq ▸ Finset.mem_insert_self _ _)
                have hqnot_b : q ∉ Done_b := fun hb ↦ hqnot (Finset.mem_insert_of_mem hb)
                exact hMI_e_pre.2.2.2.2.2.2 q hq (by omega) hqnot_b v hv hbd
            have hp_c_e := Heap.prefix_trans hp_c_b hp_b_e
            have hfin_fc := mk_dpInTable hemb_e hamb_U (ctrl := .val r_e) hre_lt
              (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
                (Heap.prefix_trans hp_c1 hMI_out.1).len_le⟩)
              (fun fr hfr ↦ (hk_f fr hfr).mono hp_c_e.len_le) (hms_of_MI hMI_out)
            obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_fc hstep_miss hrun_ap hinv_ap
            obtain ⟨hrunB, hinvB⟩ :=
              dpCekRun_step_cons (hrun_ap ▸ hinv_ap n_ap (le_refl _)) hstep_fin hrun_e0 hinv_e0
            obtain ⟨hrunC, hinvC⟩ := dpCekRun_trans_inTable hrunA hinvA hrunB hinvB
            obtain ⟨hrunD, hinvD⟩ := dpCekRun_step_snoc hrunC hinvC hstep_st hfin_fc
            have hsdiff_eq : Done_out \ Done = insert w (Done_b \ Done) := by
              ext x; simp only [Done_out, Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hb, hnot⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hb, hnot⟩
              · rintro (rfl | ⟨hb, hnot⟩)
                · exact ⟨Or.inl rfl, hw_done⟩
                · exact ⟨Or.inr hb, hnot⟩
            have hw_not_sdiff : w ∉ Done_b \ Done := fun h ↦ hw_not_b (Finset.mem_sdiff.mp h).1
            have hsum_out : (Done_out \ Done).sum C = C w + (Done_b \ Done).sum C := by
              rw [hsdiff_eq, Finset.sum_insert hw_not_sdiff]
            refine ⟨1 + n_ap + (1 + n_e0) + 1, H_e, r_e, φ_e, (u, r_e) :: m_b, Done_out,
              hp_c_e, Finset.Subset.trans hsub_Db (Finset.subset_insert _ _),
              fun q hq ↦ by
                rw [hsdiff_eq, Finset.mem_insert] at hq
                rcases hq with rfl | hqb
                · exact le_refl _
                · exact le_of_lt (hlt_w_Db q hqb),
              Finset.mem_insert_self _ _, hMI_out,
              fun v hv ↦ by rw [hφe_ag v (Nat.lt_of_lt_of_le hv hp_c_b.len_le), hφb_ag v hv],
              fun v hv1 hv2 ↦ ?_, hrunD, hinvD, hre_lt, by rw [hφe_r, hmw_eq], ?_⟩
            · by_cases hvb : v < H_b.len
              · rw [hφe_ag v hvb]
                rcases hnew_b v hv1 hvb with ⟨q, hq, h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨q, by rw [hsdiff_eq]; exact Finset.mem_insert_of_mem hq, h1, h2⟩
                · exact ⟨w, by rw [hsdiff_eq]; exact Finset.mem_insert_self _ _, h1,
                    Nat.lt_of_lt_of_le h2 hp_next_w.len_le⟩
              · have ⟨h1, h2⟩ := hnew_e v (Nat.le_of_not_lt hvb) hv2
                exact ⟨w, by rw [hsdiff_eq]; exact Finset.mem_insert_self _ _,
                  le_trans hp_arg_w.len_le h1, h2⟩
            · simp only [hw_done, ↓reduceIte, Nat.zero_add, hsum_out]
              dsimp only [C] at hn_ap ⊢; omega
          | _ =>
            rw [hnd_u] at hnd_u_eq; simp [hφu, hnd_w] at hnd_u_eq
    -- Glue `e₁`, `enter fold`, `hfoldCall_sim`, and `foldExit`!
    have hstep_enter : dpCekStep ⟨H_c1.nodes, .val r_c1, ρ_c,
          .exprFrame (.fold P γ (.lam z e₀) e₁) :: k, ms⟩ =
        some ⟨H_c1.nodes, .foldCall fd r_c1, ρ_c, .foldExit :: k, [] :: ms⟩ := rfl
    have hMI_init : MemoInv H_c1 φ₁ [] ∅ r₂ := by
      refine ⟨Heap.prefix_refl _, hemb₁, fun _ _ ↦ rfl, Finset.empty_subset _,
        fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun q hq _ _ v hv ⟨hge, hlt⟩ ↦ ?_⟩
      obtain ⟨hq_bef, _, _, hq_fin, _, _, _, _⟩ := hall_dp q ((Finset.mem_sort _).mpr hq)
      exact hfresh_fold v hv ⟨le_trans hq_bef.len_le hge, Nat.lt_of_lt_of_le hlt hq_fin.len_le⟩
    have hk_exit : ∀ fr ∈ (DpCekFrame.foldExit :: k), fr.InTable tbl H_c1.len := fun fr hfr ↦ by
      rcases List.mem_cons.mp hfr with rfl | hfr'
      · trivial
      · exact (hk fr hfr').mono hp_c1.len_le
    obtain ⟨n_fc, H_out, r_out, φ_out, m_out, Done_out, hp_1_out, _, _, _, hMI_out,
      hφ_out_ag, hnew_out, hrun_fc, hinv_fc, hro_lt, hφo_r, hn_fc⟩ :=
      hfoldCall_sim r₂ r_c1 hrc1_lt hφ1_r hr₂ hMI_init hk_exit
    have hstep_exit : dpCekStep ⟨H_out.nodes, .val r_out, ρ_c, .foldExit :: k, m_out :: ms⟩ =
        some ⟨H_out.nodes, .val r_out, ρ_c, k, ms⟩ := rfl
    have hp_tot := Heap.prefix_trans hp_c1 hp_1_out
    have hfin_in := mk_dpInTable hMI_out.2.1 hamb_U (ctrl := .val r_out) hro_lt
      (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_tot.len_le⟩)
      (fun fr hfr ↦ (hk fr hfr).mono hp_tot.len_le)
      (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_tot.len_le,
        Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_tot.len_le⟩)
    obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₁ hinv₁
    obtain ⟨hrunB, hinvB⟩ :=
      dpCekRun_step_cons (hrun₁ ▸ hinv₁ n₁ (le_refl _)) hstep_enter hrun_fc hinv_fc
    obtain ⟨hrunC, hinvC⟩ := dpCekRun_trans_inTable hrunA hinvA hrunB hinvB
    obtain ⟨hrunD, hinvD⟩ := dpCekRun_step_snoc hrunC hinvC hstep_exit hfin_in
    have hsum_le : (Done_out \ ∅).sum C ≤ (3 + polyStepOverhead P + K₀) * c₂_fold := by
      rw [Finset.sdiff_empty, hfold_sum]
      have h1 : Done_out.sum C ≤ (H₂_1.recNodes P r₂).sum C :=
        Finset.sum_le_sum_of_subset hMI_out.2.2.2.1
      have h2 : (H₂_1.recNodes P r₂).sum C ≤
          (H₂_1.recNodes P r₂).sum (fun q ↦ (3 + polyStepOverhead P + K₀) * (1 + stepCost q)) :=
        Finset.sum_le_sum fun q _ ↦ by nlinarith
      rw [← Finset.mul_sum] at h2
      exact le_trans h1 h2
    refine ⟨1 + n₁ + (1 + n_fc) + 1, H_out, r_out, φ_out, hp_tot, hrunD, hinvD, hMI_out.2.1,
      fun v hv ↦ by rw [hφ_out_ag v (Nat.lt_of_lt_of_le hv hp_c1.len_le), hφ₁_ag v hv],
      fun v hv1 hv2 ↦ ?_, hro_lt, hφo_r, ?_⟩
    · by_cases hv_1 : v < H_c1.len
      · rw [hφ_out_ag v hv_1]
        have ⟨ha', hb'⟩ := hφ₁_new v hv1 hv_1
        exact ⟨ha', Nat.lt_of_lt_of_le hb' hp_fold.len_le⟩
      · obtain ⟨q, hq, h1', h2'⟩ := hnew_out v (Nat.le_of_not_lt hv_1) hv2
        have hq_rec : q ∈ H₂_1.recNodes P r₂ :=
          hMI_out.2.2.2.1 (Finset.mem_sdiff.mp hq).1
        obtain ⟨hq_bef, _, _, hq_fin, _, _, _, _⟩ := hall_dp q ((Finset.mem_sort _).mpr hq_rec)
        exact ⟨le_trans h₁.prefix_le.len_le (le_trans hq_bef.len_le h1'),
          Nat.lt_of_lt_of_le h2' hq_fin.len_le⟩
    · simp only [Finset.notMem_empty, ↓reduceIte, Nat.zero_add] at hn_fc
      dsimp only [K_tot]
      nlinarith

end Papers.arxiv_2205_10348
