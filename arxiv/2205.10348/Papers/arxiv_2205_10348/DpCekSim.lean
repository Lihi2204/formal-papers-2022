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

public import Papers.arxiv_2205_10348.DpCekFoldSim
import Mathlib.Tactic.Linarith

/-!
# Linear-Overhead `HeapEmbed` Simulation of `EvalDP` by the DP-CEK Machine

This module proves that the memoized top-down DP-CEK machine (`DpCekMachine.lean`) simulates
every well-typed `EvalDP` derivation of cost `c` in `n ≤ K · c` steps while preserving injective
heap embeddings `HeapEmbed` (hence exact tree unfolding), allocating new heap vertices inside the
disjoint allocation intervals of `EvalDPFold`, and maintaining `DpCekState.InTable` at every
intermediate step.

## Main results

- `evalDP_to_dpCekRun_gen`: structural induction on `HasTypeS1` establishing linear-step `HeapEmbed`
  simulation for all `S₁⁻` expressions including arbitrary branching `fold_{μP}`.
- `evalDP_to_dpCekRun`: closed-function specialization for `f = λ x₁. body : γ₁ → γ₀` starting from
  any acyclic input heap `H_init` representing an input value of type `γ₁`.
-/

public section

namespace Papers.arxiv_2205_10348

/-- **DP-CEK Simulation of `EvalDP`**: for every well-typed `S₁⁻` term `Γ ⊢ e : γ`, there is a
constant `K ≥ 1` such that every `EvalDP` derivation of `e` (cost `c_DP`) is simulated by
`dpCekRun` in `n ≤ K · c_DP` steps, preserving `HeapEmbed` into any ambient heap `H_amb` extending
`H_DP'`, allocating new heap nodes strictly inside `[H_DP.len, H_DP'.len)`, and keeping every
intermediate state in `DpCekState.InTable`. -/
theorem evalDP_to_dpCekRun_gen {tbl : DpTables} {U_all : Finset NormTy}
    (hsub_expr : ∀ e ∈ tbl.exprs, ∀ e' ∈ exprSub e, e' ∈ tbl.exprs)
    (hvars_sub : ∀ e ∈ tbl.exprs, ∀ x ∈ exprVars e, x ∈ tbl.vars)
    (hfolds_sub : ∀ P γ z b e₁, Expr.fold P γ (.lam z b) e₁ ∈ tbl.exprs →
      ⟨P, γ, z, b⟩ ∈ tbl.folds)
    (hpolys_sub : ∀ fd ∈ tbl.folds, ∀ F ∈ polySub fd.P, (F, fd.γ) ∈ tbl.polys)
    {Γ : Ctx NormTy} {e : Expr} {γ : NormTy} (ht : HasTypeS1 Γ e (.ground γ)) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {H_DP H_DP' H_amb H_c : Heap} {θ_DP ρ_c : Env} {r_DP c_DP : ℕ}
        {φ : ℕ → ℕ} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))},
        e ∈ tbl.exprs →
        Env.WellTyped H_DP Γ θ_DP →
        EvalDP e θ_DP H_DP r_DP H_DP' c_DP →
        H_DP'.Prefix H_amb →
        (∀ nd ∈ H_amb.nodes, nd.ty ∈ U_all) →
        HeapEmbed H_c H_amb φ →
        (∀ v < H_c.len, ¬(H_DP.len ≤ φ v ∧ φ v < H_DP'.len)) →
        (∀ x ∈ e.fv, ∃ r_c r_d, Env.lookup ρ_c x = some r_c ∧ Env.lookup θ_DP x = some r_d ∧
          r_c < H_c.len ∧ φ r_c = r_d) →
        (∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_c.len) →
        (∀ fr ∈ k, fr.InTable tbl H_c.len) →
        (∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c.len ∧ p.2 < H_c.len) →
        ∃ (n : ℕ) (H_c' : Heap) (r_c : ℕ) (φ' : ℕ → ℕ),
          H_c.Prefix H_c' ∧
          dpCekRun n ⟨H_c.nodes, .expr e, ρ_c, k, ms⟩ = ⟨H_c'.nodes, .val r_c, ρ_c, k, ms⟩ ∧
          (∀ t ≤ n, (dpCekRun t ⟨H_c.nodes, .expr e, ρ_c, k, ms⟩).InTable tbl U_all) ∧
          HeapEmbed H_c' H_amb φ' ∧
          (∀ v < H_c.len, φ' v = φ v) ∧
          (∀ v, H_c.len ≤ v → v < H_c'.len → H_DP.len ≤ φ' v ∧ φ' v < H_DP'.len) ∧
          r_c < H_c'.len ∧ φ' r_c = r_DP ∧ n ≤ K * c_DP := by
  suffices hgen : ∀ {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}, HasTypeS1 Γ e τ →
      match τ with
      | .ground γ =>
        ∃ K : ℕ, 1 ≤ K ∧
          ∀ {H_DP H_DP' H_amb H_c : Heap} {θ_DP ρ_c : Env} {r_DP c_DP : ℕ}
            {φ : ℕ → ℕ} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))},
            e ∈ tbl.exprs →
            Env.WellTyped H_DP Γ θ_DP →
            EvalDP e θ_DP H_DP r_DP H_DP' c_DP →
            H_DP'.Prefix H_amb →
            (∀ nd ∈ H_amb.nodes, nd.ty ∈ U_all) →
            HeapEmbed H_c H_amb φ →
            (∀ v < H_c.len, ¬(H_DP.len ≤ φ v ∧ φ v < H_DP'.len)) →
            (∀ x ∈ e.fv, ∃ r_c r_d, Env.lookup ρ_c x = some r_c ∧ Env.lookup θ_DP x = some r_d ∧
              r_c < H_c.len ∧ φ r_c = r_d) →
            (∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_c.len) →
            (∀ fr ∈ k, fr.InTable tbl H_c.len) →
            (∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c.len ∧ p.2 < H_c.len) →
            ∃ (n : ℕ) (H_c' : Heap) (r_c : ℕ) (φ' : ℕ → ℕ),
              H_c.Prefix H_c' ∧
              dpCekRun n ⟨H_c.nodes, .expr e, ρ_c, k, ms⟩ = ⟨H_c'.nodes, .val r_c, ρ_c, k, ms⟩ ∧
              (∀ t ≤ n, (dpCekRun t ⟨H_c.nodes, .expr e, ρ_c, k, ms⟩).InTable tbl U_all) ∧
              HeapEmbed H_c' H_amb φ' ∧
              (∀ v < H_c.len, φ' v = φ v) ∧
              (∀ v, H_c.len ≤ v → v < H_c'.len → H_DP.len ≤ φ' v ∧ φ' v < H_DP'.len) ∧
              r_c < H_c'.len ∧ φ' r_c = r_DP ∧ n ≤ K * c_DP
      | .arrow γ₁ γ₀ =>
        ∃ x body K, e = .lam x body ∧ 1 ≤ K ∧
          ∀ {H_DP H_DP' H_amb H_c : Heap} {θ_DP ρ_c : Env} {r_DP c_DP : ℕ}
            {φ : ℕ → ℕ} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))},
            body ∈ tbl.exprs →
            Env.WellTyped H_DP (Γ.extend x γ₁) θ_DP →
            EvalDP body θ_DP H_DP r_DP H_DP' c_DP →
            H_DP'.Prefix H_amb →
            (∀ nd ∈ H_amb.nodes, nd.ty ∈ U_all) →
            HeapEmbed H_c H_amb φ →
            (∀ v < H_c.len, ¬(H_DP.len ≤ φ v ∧ φ v < H_DP'.len)) →
            (∀ y ∈ body.fv, ∃ r_c r_d, Env.lookup ρ_c y = some r_c ∧
              Env.lookup θ_DP y = some r_d ∧ r_c < H_c.len ∧ φ r_c = r_d) →
            (∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_c.len) →
            (∀ fr ∈ k, fr.InTable tbl H_c.len) →
            (∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c.len ∧ p.2 < H_c.len) →
            ∃ (n : ℕ) (H_c' : Heap) (r_c : ℕ) (φ' : ℕ → ℕ),
              H_c.Prefix H_c' ∧
              dpCekRun n ⟨H_c.nodes, .expr body, ρ_c, k, ms⟩ =
                ⟨H_c'.nodes, .val r_c, ρ_c, k, ms⟩ ∧
              (∀ t ≤ n, (dpCekRun t ⟨H_c.nodes, .expr body, ρ_c, k, ms⟩).InTable tbl U_all) ∧
              HeapEmbed H_c' H_amb φ' ∧
              (∀ v < H_c.len, φ' v = φ v) ∧
              (∀ v, H_c.len ≤ v → v < H_c'.len → H_DP.len ≤ φ' v ∧ φ' v < H_DP'.len) ∧
              r_c < H_c'.len ∧ φ' r_c = r_DP ∧ n ≤ K * c_DP by
    exact hgen ht
  intro Γ e τ hder
  induction hder with
  | @var _ x _ _ _ =>
    refine ⟨1, le_refl 1, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in _ he _ hamb_U hemb _ henv hρ hk hms ↦ ?_⟩
    cases he with
    | var hlu_d _ =>
      obtain ⟨r_c, r_d, hlu_c, hlu_d', hrc_lt, hφr⟩ := henv x (by simp)
      rw [hlu_d] at hlu_d'; injection hlu_d' with heq; subst heq
      have hstep : dpCekStep ⟨H_c.nodes, .expr (.var x), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .val r_c, ρ_c, k, ms⟩ := by
        simp [dpLookup_eq_env_lookup, hlu_c]
      have h0 := mk_dpInTable hemb hamb_U (ctrl := .expr (.var x)) he_in hρ hk hms
      have h1 := mk_dpInTable hemb hamb_U (ctrl := .val r_c) hrc_lt hρ hk hms
      obtain ⟨hrun, hinv⟩ := dpCekRun_step_cons (n := 0) h0 hstep rfl (fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0; exact h1)
      exact ⟨1, H_c, r_c, φ, Heap.prefix_refl _, hrun, hinv, hemb, fun _ _ ↦ rfl,
        fun _ h1 h2 ↦ by omega, hrc_lt, hφr, by omega⟩
  | @lam _ x γ₁ γ₀ body _ _ ih =>
    obtain ⟨K, hK, hbody⟩ := ih
    exact ⟨x, body, K, rfl, hK, hbody⟩
  | @app _ e₀ e₁ γ₁ γ₀ _ ha ihf iha =>
    obtain ⟨z, body, K₀, rfl, hK₀, hfn⟩ := ihf
    obtain ⟨K₁, hK₁, ha_ih⟩ := iha
    refine ⟨max 3 (max K₀ K₁), by omega, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
    cases he with
    | @app _ _ _ _ _ r₁ H₁ c₁ _ _ c₂ h₁ h₂ =>
      have he₁_in : e₁ ∈ tbl.exprs :=
        hsub_expr _ he_in e₁ (by simp [mem_exprSub_self])
      have hbody_in : body ∈ tbl.exprs :=
        hsub_expr _ he_in body (by simp [mem_exprSub_self])
      have hz_in : z ∈ tbl.vars := hvars_sub _ he_in z (by simp)
      have hp_1 : H₁.Prefix H_amb := Heap.prefix_trans h₂.prefix_le hp_amb
      have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.app (.lam z body) e₁), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .expr e₁, ρ_c, .exprFrame (.app (.lam z body) e₁) :: k, ms⟩ := rfl
      have h0_in := mk_dpInTable hemb hamb_U (ctrl := .expr (.app (.lam z body) e₁)) he_in hρ hk hms
      have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.app (.lam z body) e₁) :: k),
          fr.InTable tbl H_c.len := fun fr hfr ↦ by
        rcases List.mem_cons.mp hfr with rfl | hfr'
        · exact he_in
        · exact hk fr hfr'
      obtain ⟨n₁, H_c1, r_c1, φ₁, hp_c1, hrun₁, hinv₁, hemb₁, hφ₁_ag, hφ₁_new,
        hrc1_lt, hφ1_r, hn₁⟩ :=
        ha_ih he₁_in hwt h₁ hp_1 hamb_U hemb
          (fun v hv ⟨hge, hlt⟩ ↦ hfresh v hv ⟨hge, Nat.lt_of_lt_of_le hlt h₂.prefix_le.len_le⟩)
          (fun y hy ↦ henv y (by simp [hy])) hρ hk1 hms
      have hfresh₂ : ∀ v < H_c1.len, ¬(H₁.len ≤ φ₁ v ∧ φ₁ v < H_DP'.len) := by
        intro v hv ⟨hge, hlt⟩
        by_cases hv0 : v < H_c.len
        · rw [hφ₁_ag v hv0] at hge hlt
          exact hfresh v hv0 ⟨le_trans h₁.prefix_le.len_le hge, hlt⟩
        · have ⟨_, hlt1⟩ := hφ₁_new v (Nat.le_of_not_lt hv0) hv
          omega
      have henv₂ : ∀ y ∈ body.fv, ∃ r_c r_d,
          Env.lookup ((z, r_c1) :: ρ_c) y = some r_c ∧
          Env.lookup (θ_DP.extend z r₁) y = some r_d ∧
          r_c < H_c1.len ∧ φ₁ r_c = r_d := by
        intro y hy
        by_cases hyz : y = z
        · subst hyz
          exact ⟨r_c1, r₁, by simp, by simp [Env.extend_eq_cons], hrc1_lt, hφ1_r⟩
        · obtain ⟨rc, rd, hlc, hld, hrlt, hφr⟩ := henv y (by simp [hy, hyz])
          exact ⟨rc, rd, by simp [hyz, hlc],
            by simp [Env.extend_eq_cons, hyz, hld],
            Nat.lt_of_lt_of_le hrlt hp_c1.len_le, by rw [hφ₁_ag rc hrlt, hφr]⟩
      have hρ₂ : ∀ p ∈ ((z, r_c1) :: ρ_c), p.1 ∈ tbl.vars ∧ p.2 < H_c1.len := fun p hp ↦ by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hz_in, hrc1_lt⟩
        · exact ⟨(hρ p hp').1, Nat.lt_of_lt_of_le (hρ p hp').2 hp_c1.len_le⟩
      have hk2 : ∀ fr ∈ (DpCekFrame.popEnv :: k), fr.InTable tbl H_c1.len := fun fr hfr ↦ by
        rcases List.mem_cons.mp hfr with rfl | hfr'
        · trivial
        · exact (hk fr hfr').mono hp_c1.len_le
      have hms1 : ∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c1.len ∧ p.2 < H_c1.len := fun m hm p hp ↦
        ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_c1.len_le,
         Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_c1.len_le⟩
      have ht₁ := EvalDP.hasType_S1 ha hwt h₁
      obtain ⟨n₂, H_c2, r_c2, φ₂, hp_c2, hrun₂, hinv₂, hemb₂, hφ₂_ag, hφ₂_new,
        hrc2_lt, hφ2_r, hn₂⟩ :=
        hfn hbody_in ((hwt.mono h₁.prefix_le).extend z ht₁) h₂ hp_amb hamb_U hemb₁
          hfresh₂ henv₂ hρ₂ hk2 hms1
      have hstep1 : dpCekStep ⟨H_c1.nodes, .val r_c1, ρ_c,
            .exprFrame (.app (.lam z body) e₁) :: k, ms⟩ =
          some ⟨H_c1.nodes, .expr body, (z, r_c1) :: ρ_c, .popEnv :: k, ms⟩ := rfl
      have hstep2 : dpCekStep ⟨H_c2.nodes, .val r_c2, (z, r_c1) :: ρ_c, .popEnv :: k, ms⟩ =
          some ⟨H_c2.nodes, .val r_c2, ρ_c, k, ms⟩ := rfl
      have hfin_in := mk_dpInTable hemb₂ hamb_U (ctrl := .val r_c2) hrc2_lt
        (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2
          (Heap.prefix_trans hp_c1 hp_c2).len_le⟩)
        (fun fr hfr ↦ (hk fr hfr).mono (Heap.prefix_trans hp_c1 hp_c2).len_le)
        (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1
            (Heap.prefix_trans hp_c1 hp_c2).len_le,
          Nat.lt_of_lt_of_le (hms m hm p hp).2 (Heap.prefix_trans hp_c1 hp_c2).len_le⟩)
      obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₁ hinv₁
      obtain ⟨hrunB, hinvB⟩ :=
        dpCekRun_step_cons (hrun₁ ▸ hinv₁ n₁ (le_refl _)) hstep1 hrun₂ hinv₂
      obtain ⟨hrunC, hinvC⟩ := dpCekRun_trans_inTable hrunA hinvA hrunB hinvB
      obtain ⟨hrunD, hinvD⟩ := dpCekRun_step_snoc hrunC hinvC hstep2 hfin_in
      refine ⟨1 + n₁ + (1 + n₂) + 1, H_c2, r_c2, φ₂, Heap.prefix_trans hp_c1 hp_c2,
        hrunD, hinvD, hemb₂,
        fun v hv ↦ by rw [hφ₂_ag v (Nat.lt_of_lt_of_le hv hp_c1.len_le), hφ₁_ag v hv],
        fun v hv1 hv2 ↦ ?_, hrc2_lt, hφ2_r, ?_⟩
      · by_cases hv_mid : v < H_c1.len
        · rw [hφ₂_ag v hv_mid]
          have ⟨ha', hb'⟩ := hφ₁_new v hv1 hv_mid
          exact ⟨ha', Nat.lt_of_lt_of_le hb' h₂.prefix_le.len_le⟩
        · have ⟨ha', hb'⟩ := hφ₂_new v (Nat.le_of_not_lt hv_mid) hv2
          exact ⟨le_trans h₁.prefix_le.len_le ha', hb'⟩
      · have hM0 : K₀ ≤ max 3 (max K₀ K₁) := le_trans (le_max_left _ _) (le_max_right _ _)
        have hM1 : K₁ ≤ max 3 (max K₀ K₁) := le_trans (le_max_right _ _) (le_max_right _ _)
        have hM3 : 3 ≤ max 3 (max K₀ K₁) := le_max_left _ _
        nlinarith
  | unit =>
    refine ⟨1, le_refl 1, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in _ he hp_amb hamb_U hemb hfresh _ hρ hk hms ↦ ?_⟩
    cases he with
    | unit =>
      set H_c' := H_c.push .unit (children_unit_lt' H_c)
      set φ' := Function.update φ H_c.len H_DP.len
      have hidx : H_DP.len < H_amb.len :=
        Nat.lt_of_lt_of_le (H_DP.lt_len_push .unit (children_unit_lt' H_DP)) hp_amb.len_le
      have hnd_eq : VNode.unit.mapChildren φ = H_amb.nodes[H_DP.len]'hidx := by
        rw [hp_amb.getElem_eq (H_DP.lt_len_push .unit (children_unit_lt' H_DP)),
          Heap.getElem_push_self]; rfl
      have hemb' : HeapEmbed H_c' H_amb φ' :=
        hemb.push .unit (children_unit_lt' H_c) hidx
          (fun v hv heq ↦ hfresh v hv ⟨by omega, by rw [Heap.len_push]; omega⟩) hnd_eq
      have hp_c := H_c.prefix_push .unit (children_unit_lt' H_c)
      have h0 := mk_dpInTable hemb hamb_U (ctrl := .expr .unit) he_in hρ hk hms
      have h1 := mk_dpInTable hemb' hamb_U (ctrl := .val H_c.len) (H_c.lt_len_push _ _)
        (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_c.len_le⟩)
        (fun fr hfr ↦ (hk fr hfr).mono hp_c.len_le)
        (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_c.len_le,
          Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_c.len_le⟩)
      have hstep : dpCekStep ⟨H_c.nodes, .expr .unit, ρ_c, k, ms⟩ =
          some ⟨H_c'.nodes, .val H_c.len, ρ_c, k, ms⟩ := rfl
      obtain ⟨hrun, hinv⟩ := dpCekRun_step_cons (n := 0) h0 hstep rfl (fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0; exact h1)
      refine ⟨1, H_c', H_c.len, φ', hp_c, hrun, hinv, hemb',
        fun v hv ↦ Function.update_of_ne (Nat.ne_of_lt hv) _ _,
        fun v hv1 hv2 ↦ ?_, H_c.lt_len_push _ _, by simp [φ'], by omega⟩
      rw [Heap.len_push] at hv2
      have hveq : v = H_c.len := by omega
      subst hveq; simp [φ', Heap.len_push]
  | @pair _ e₁ e₂ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨K₁, hK₁, ih₁'⟩ := ih₁
    obtain ⟨K₂, hK₂, ih₂'⟩ := ih₂
    refine ⟨max 3 (max K₁ K₂), by omega, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
    cases he with
    | @pair _ _ _ _ r₁ H₁ c₁ r₂ H₂ c₂ h₁ h₂ hr₁ hr₂ =>
      have he₁_in : e₁ ∈ tbl.exprs := hsub_expr _ he_in e₁ (by simp [mem_exprSub_self])
      have he₂_in : e₂ ∈ tbl.exprs := hsub_expr _ he_in e₂ (by simp [mem_exprSub_self])
      have hp_push := H₂.prefix_push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
        (children_pair_lt hr₁ hr₂)
      have hp_H2 : H₂.Prefix H_amb := Heap.prefix_trans hp_push hp_amb
      have hp_H1 : H₁.Prefix H_amb := Heap.prefix_trans h₂.prefix_le hp_H2
      have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.pair e₁ e₂), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .expr e₁, ρ_c, .exprFrame (.pair e₁ e₂) :: k, ms⟩ := rfl
      have h0_in := mk_dpInTable hemb hamb_U (ctrl := .expr (.pair e₁ e₂)) he_in hρ hk hms
      have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.pair e₁ e₂) :: k), fr.InTable tbl H_c.len :=
        fun fr hfr ↦ by
          rcases List.mem_cons.mp hfr with rfl | hfr'
          · exact he_in
          · exact hk fr hfr'
      obtain ⟨n₁, H_c1, r_c1, φ₁, hp_c1, hrun₁, hinv₁, hemb₁, hφ₁_ag, hφ₁_new,
        hrc1_lt, hφ1_r, hn₁⟩ :=
        ih₁' he₁_in hwt h₁ hp_H1 hamb_U hemb
          (fun v hv ⟨hge, hlt⟩ ↦ hfresh v hv ⟨hge,
            Nat.lt_of_lt_of_le hlt (Heap.prefix_trans h₂.prefix_le hp_push).len_le⟩)
          (fun y hy ↦ henv y (by simp [hy])) hρ hk1 hms
      have hfresh₂ : ∀ v < H_c1.len, ¬(H₁.len ≤ φ₁ v ∧ φ₁ v < H₂.len) := by
        intro v hv ⟨hge, hlt⟩
        by_cases hv0 : v < H_c.len
        · rw [hφ₁_ag v hv0] at hge hlt
          exact hfresh v hv0 ⟨le_trans h₁.prefix_le.len_le hge,
            Nat.lt_of_lt_of_le hlt hp_push.len_le⟩
        · have ⟨_, hlt1⟩ := hφ₁_new v (Nat.le_of_not_lt hv0) hv; omega
      have henv₂ : ∀ y ∈ e₂.fv, ∃ r_c r_d,
          Env.lookup ρ_c y = some r_c ∧ Env.lookup θ_DP y = some r_d ∧
          r_c < H_c1.len ∧ φ₁ r_c = r_d := by
        intro y hy
        obtain ⟨rc, rd, hlc, hld, hrlt, hφr⟩ := henv y (by simp [hy])
        exact ⟨rc, rd, hlc, hld, Nat.lt_of_lt_of_le hrlt hp_c1.len_le, by rw [hφ₁_ag rc hrlt, hφr]⟩
      have hρ₁ : ∀ p ∈ ρ_c, p.1 ∈ tbl.vars ∧ p.2 < H_c1.len := fun p hp ↦
        ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_c1.len_le⟩
      have hk2 : ∀ fr ∈ (DpCekFrame.pair₂ r_c1 :: k), fr.InTable tbl H_c1.len := fun fr hfr ↦ by
        rcases List.mem_cons.mp hfr with rfl | hfr'
        · exact hrc1_lt
        · exact (hk fr hfr').mono hp_c1.len_le
      have hms1 : ∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c1.len ∧ p.2 < H_c1.len := fun m hm p hp ↦
        ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_c1.len_le,
         Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_c1.len_le⟩
      obtain ⟨n₂, H_c2, r_c2, φ₂, hp_c2, hrun₂, hinv₂, hemb₂, hφ₂_ag, hφ₂_new,
        hrc2_lt, hφ2_r, hn₂⟩ :=
        ih₂' he₂_in (hwt.mono h₁.prefix_le) h₂ hp_H2 hamb_U hemb₁ hfresh₂ henv₂ hρ₁ hk2 hms1
      have hrc1_lt2 : r_c1 < H_c2.len := Nat.lt_of_lt_of_le hrc1_lt hp_c2.len_le
      have hφ2_r1 : φ₂ r_c1 = r₁ := by rw [hφ₂_ag r_c1 hrc1_lt, hφ1_r]
      have hty1 : (H_c2.nodes[r_c1]'hrc1_lt2).ty = H₂.nodeTy r₁ := by
        rw [hemb₂.ty_eq hrc1_lt2]
        simp only [Heap.nodeTy_eq_getElem?, List.getElem?_eq_getElem hr₁]
        have heq := hp_H2.getElem_eq hr₁
        simpa [hφ2_r1] using congrArg VNode.ty heq
      have hty2 : (H_c2.nodes[r_c2]'hrc2_lt).ty = H₂.nodeTy r₂ := by
        rw [hemb₂.ty_eq hrc2_lt]
        simp only [Heap.nodeTy_eq_getElem?, List.getElem?_eq_getElem hr₂]
        have heq := hp_H2.getElem_eq hr₂
        simpa [hφ2_r] using congrArg VNode.ty heq
      set nd_p := VNode.pair (H_c2.nodes[r_c1]'hrc1_lt2).ty (H_c2.nodes[r_c2]'hrc2_lt).ty r_c1 r_c2
      set H_c3 := H_c2.push nd_p (children_pair_lt hrc1_lt2 hrc2_lt)
      set φ₃ := Function.update φ₂ H_c2.len H₂.len
      have hidx : H₂.len < H_amb.len :=
        Nat.lt_of_lt_of_le (H₂.lt_len_push _ (children_pair_lt hr₁ hr₂)) hp_amb.len_le
      have hnd_eq : nd_p.mapChildren φ₂ = H_amb.nodes[H₂.len]'hidx := by
        rw [hp_amb.getElem_eq (H₂.lt_len_push _ (children_pair_lt hr₁ hr₂)), Heap.getElem_push_self]
        simp [nd_p, hty1, hty2, hφ2_r1, hφ2_r]
      have hfresh3 : ∀ v < H_c2.len, φ₂ v ≠ H₂.len := by
        intro v hv heq
        by_cases hv1 : v < H_c1.len
        · rw [hφ₂_ag v hv1] at heq
          by_cases hv0 : v < H_c.len
          · rw [hφ₁_ag v hv0] at heq
            exact hfresh v hv0
              ⟨by rw [heq]; exact (Heap.prefix_trans h₁.prefix_le h₂.prefix_le).len_le,
               by rw [heq, Heap.len_push]; omega⟩
          · have ⟨_, hlt1⟩ := hφ₁_new v (Nat.le_of_not_lt hv0) hv1
            have := h₂.prefix_le.len_le; omega
        · have ⟨_, hlt2⟩ := hφ₂_new v (Nat.le_of_not_lt hv1) hv; omega
      have hemb₃ : HeapEmbed H_c3 H_amb φ₃ :=
        hemb₂.push nd_p (children_pair_lt hrc1_lt2 hrc2_lt) hidx hfresh3 hnd_eq
      have hp_c3 := H_c2.prefix_push nd_p (children_pair_lt hrc1_lt2 hrc2_lt)
      have hp_tot := Heap.prefix_trans (Heap.prefix_trans hp_c1 hp_c2) hp_c3
      have hstep1 : dpCekStep ⟨H_c1.nodes, .val r_c1, ρ_c, .exprFrame (.pair e₁ e₂) :: k, ms⟩ =
          some ⟨H_c1.nodes, .expr e₂, ρ_c, .pair₂ r_c1 :: k, ms⟩ := rfl
      have hstep2 : dpCekStep ⟨H_c2.nodes, .val r_c2, ρ_c, .pair₂ r_c1 :: k, ms⟩ =
          some ⟨H_c3.nodes, .val H_c2.len, ρ_c, k, ms⟩ := by
        simp [List.getElem?_eq_getElem hrc1_lt2, List.getElem?_eq_getElem hrc2_lt, H_c3,
          Heap.nodes_push,
          nd_p, Heap.len_eq_length]
      have hfin_in := mk_dpInTable hemb₃ hamb_U (ctrl := .val H_c2.len) (H_c2.lt_len_push _ _)
        (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_tot.len_le⟩)
        (fun fr hfr ↦ (hk fr hfr).mono hp_tot.len_le)
        (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_tot.len_le,
          Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_tot.len_le⟩)
      obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₁ hinv₁
      obtain ⟨hrunB, hinvB⟩ :=
        dpCekRun_step_cons (hrun₁ ▸ hinv₁ n₁ (le_refl _)) hstep1 hrun₂ hinv₂
      obtain ⟨hrunC, hinvC⟩ := dpCekRun_trans_inTable hrunA hinvA hrunB hinvB
      obtain ⟨hrunD, hinvD⟩ := dpCekRun_step_snoc hrunC hinvC hstep2 hfin_in
      refine ⟨1 + n₁ + (1 + n₂) + 1, H_c3, H_c2.len, φ₃, hp_tot, hrunD, hinvD, hemb₃,
        fun v hv ↦ by
          have hv1 := Nat.lt_of_lt_of_le hv hp_c1.len_le
          have hv2 := Nat.lt_of_lt_of_le hv1 hp_c2.len_le
          dsimp only [φ₃]
          rw [Function.update_of_ne (Nat.ne_of_lt hv2), hφ₂_ag v hv1, hφ₁_ag v hv],
        fun v hv1 hv2 ↦ ?_, H_c2.lt_len_push _ _, by simp [φ₃], ?_⟩
      · rw [Heap.len_push] at hv2
        by_cases hlt2 : v < H_c2.len
        · dsimp only [φ₃]; rw [Function.update_of_ne (Nat.ne_of_lt hlt2)]
          by_cases hlt1 : v < H_c1.len
          · rw [hφ₂_ag v hlt1]
            have ⟨ha', hb'⟩ := hφ₁_new v hv1 hlt1
            exact ⟨ha', Nat.lt_of_lt_of_le hb' (Heap.prefix_trans h₂.prefix_le hp_push).len_le⟩
          · have ⟨ha', hb'⟩ := hφ₂_new v (Nat.le_of_not_lt hlt1) hlt2
            exact ⟨le_trans h₁.prefix_le.len_le ha', Nat.lt_of_lt_of_le hb' hp_push.len_le⟩
        · have hveq : v = H_c2.len := by omega
          subst hveq; simp only [φ₃, Function.update_self, Heap.len_push]
          exact ⟨(Heap.prefix_trans h₁.prefix_le h₂.prefix_le).len_le, by omega⟩
      · have hM1 : K₁ ≤ max 3 (max K₁ K₂) := le_trans (le_max_left _ _) (le_max_right _ _)
        have hM2 : K₂ ≤ max 3 (max K₁ K₂) := le_trans (le_max_right _ _) (le_max_right _ _)
        have hM3 : 3 ≤ max 3 (max K₁ K₂) := le_max_left _ _
        nlinarith
  | @proj _ fst e₀ _ _ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨max 2 K, by omega, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
    cases he with
    | @proj _ _ _ _ r₁ _ _ t₁ t₂ a b h₁ hnd =>
      have he₀_in : e₀ ∈ tbl.exprs := hsub_expr _ he_in e₀ (by simp [mem_exprSub_self])
      have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.proj fst e₀), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .expr e₀, ρ_c, .exprFrame (.proj fst e₀) :: k, ms⟩ := rfl
      have h0_in := mk_dpInTable hemb hamb_U (ctrl := .expr (.proj fst e₀)) he_in hρ hk hms
      have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.proj fst e₀) :: k), fr.InTable tbl H_c.len :=
        fun fr hfr ↦ by
          rcases List.mem_cons.mp hfr with rfl | hfr'
          · exact he_in
          · exact hk fr hfr'
      obtain ⟨n₁, H_c1, r_c1, φ₁, hp_c1, hrun₁, hinv₁, hemb₁, hφ₁_ag, hφ₁_new,
        hrc1_lt, hφ1_r, hn₁⟩ :=
        ih' he₀_in hwt h₁ hp_amb hamb_U hemb hfresh (by simpa using henv) hρ hk1 hms
      have hnd_eq := hemb₁.node_eq hrc1_lt
      have hr₁_lt : r₁ < H_DP'.len := h₁.root_lt
      rw [hp_amb.getElem_eq (hφ1_r ▸ hr₁_lt)] at hnd_eq
      rw [List.getElem?_eq_getElem hr₁_lt, Option.some.injEq] at hnd
      cases hnd_c : H_c1.nodes[r_c1]'hrc1_lt with
      | pair t₁' t₂' a_c b_c =>
        rw [hnd_c] at hnd_eq
        have heq_nd : VNode.pair t₁' t₂' (φ₁ a_c) (φ₁ b_c) = VNode.pair t₁ t₂ a b := by
          simpa [hφ1_r, hnd] using hnd_eq
        injection heq_nd with _ _ ha_eq hb_eq
        have ha_lt : a_c < H_c1.len :=
          Nat.lt_trans (H_c1.acyclic r_c1 hrc1_lt a_c (by simp [hnd_c])) hrc1_lt
        have hb_lt : b_c < H_c1.len :=
          Nat.lt_trans (H_c1.acyclic r_c1 hrc1_lt b_c (by simp [hnd_c])) hrc1_lt
        have hstep1 : dpCekStep ⟨H_c1.nodes, .val r_c1, ρ_c, .exprFrame (.proj fst e₀) :: k, ms⟩ =
            some ⟨H_c1.nodes, .val (if fst then a_c else b_c), ρ_c, k, ms⟩ := by
          simp [List.getElem?_eq_getElem hrc1_lt, hnd_c]
        have hres_lt : (if fst then a_c else b_c) < H_c1.len := by cases fst <;> assumption
        have hfin_in := mk_dpInTable hemb₁ hamb_U (ctrl := .val (if fst then a_c else b_c)) hres_lt
          (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_c1.len_le⟩)
          (fun fr hfr ↦ (hk fr hfr).mono hp_c1.len_le)
          (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_c1.len_le,
            Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_c1.len_le⟩)
        obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₁ hinv₁
        obtain ⟨hrunB, hinvB⟩ := dpCekRun_step_snoc hrunA hinvA hstep1 hfin_in
        refine ⟨1 + n₁ + 1, H_c1, if fst then a_c else b_c, φ₁, hp_c1, hrunB, hinvB, hemb₁,
          hφ₁_ag, hφ₁_new, hres_lt, by cases fst <;> assumption, ?_⟩
        have hMK : K ≤ max 2 K := le_max_right _ _
        have hM2 : 2 ≤ max 2 K := le_max_left _ _
        nlinarith
      | _ => rw [hnd_c] at hnd_eq; simp [hφ1_r, hnd] at hnd_eq
  | @inj _ left e₀ t₁ t₂ _ _ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨max 2 K, by omega, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
    cases he with
    | @inj _ _ _ _ _ _ r₁ H₁ c₁ h₁ hr₁ =>
      have he₀_in : e₀ ∈ tbl.exprs := hsub_expr _ he_in e₀ (by simp [mem_exprSub_self])
      have hp_push := H₁.prefix_push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)
      have hp_H1 := Heap.prefix_trans hp_push hp_amb
      have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.inj left t₁ t₂ e₀), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .expr e₀, ρ_c, .exprFrame (.inj left t₁ t₂ e₀) :: k, ms⟩ := rfl
      have h0_in := mk_dpInTable hemb hamb_U (ctrl := .expr (.inj left t₁ t₂ e₀)) he_in hρ hk hms
      have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.inj left t₁ t₂ e₀) :: k),
          fr.InTable tbl H_c.len := fun fr hfr ↦ by
        rcases List.mem_cons.mp hfr with rfl | hfr'
        · exact he_in
        · exact hk fr hfr'
      obtain ⟨n₁, H_c1, r_c1, φ₁, hp_c1, hrun₁, hinv₁, hemb₁, hφ₁_ag, hφ₁_new,
        hrc1_lt, hφ1_r, hn₁⟩ :=
        ih' he₀_in hwt h₁ hp_H1 hamb_U hemb
          (fun v hv ⟨hge, hlt⟩ ↦ hfresh v hv ⟨hge, Nat.lt_of_lt_of_le hlt hp_push.len_le⟩)
          (by simpa using henv) hρ hk1 hms
      set H_c2 := H_c1.push (.inj left t₁ t₂ r_c1) (children_inj_lt hrc1_lt)
      set φ₂ := Function.update φ₁ H_c1.len H₁.len
      have hidx : H₁.len < H_amb.len :=
        Nat.lt_of_lt_of_le (H₁.lt_len_push _ (children_inj_lt hr₁)) hp_amb.len_le
      have hnd_eq : (VNode.inj left t₁ t₂ r_c1).mapChildren φ₁ = H_amb.nodes[H₁.len]'hidx := by
        rw [hp_amb.getElem_eq (H₁.lt_len_push _ (children_inj_lt hr₁)), Heap.getElem_push_self]
        simp [hφ1_r]
      have hfresh2 : ∀ v < H_c1.len, φ₁ v ≠ H₁.len := by
        intro v hv heq
        by_cases hv0 : v < H_c.len
        · rw [hφ₁_ag v hv0] at heq
          exact hfresh v hv0 ⟨by rw [heq]; exact h₁.prefix_le.len_le,
            by rw [heq, Heap.len_push]; omega⟩
        · have ⟨_, hlt1⟩ := hφ₁_new v (Nat.le_of_not_lt hv0) hv; omega
      have hemb₂ : HeapEmbed H_c2 H_amb φ₂ :=
        hemb₁.push (.inj left t₁ t₂ r_c1) (children_inj_lt hrc1_lt) hidx hfresh2 hnd_eq
      have hp_c2 := H_c1.prefix_push (.inj left t₁ t₂ r_c1) (children_inj_lt hrc1_lt)
      have hp_tot := Heap.prefix_trans hp_c1 hp_c2
      have hstep1 : dpCekStep ⟨H_c1.nodes, .val r_c1, ρ_c,
            .exprFrame (.inj left t₁ t₂ e₀) :: k, ms⟩ =
          some ⟨H_c2.nodes, .val H_c1.len, ρ_c, k, ms⟩ := rfl
      have hfin_in := mk_dpInTable hemb₂ hamb_U (ctrl := .val H_c1.len) (H_c1.lt_len_push _ _)
        (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_tot.len_le⟩)
        (fun fr hfr ↦ (hk fr hfr).mono hp_tot.len_le)
        (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_tot.len_le,
          Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_tot.len_le⟩)
      obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₁ hinv₁
      obtain ⟨hrunB, hinvB⟩ := dpCekRun_step_snoc hrunA hinvA hstep1 hfin_in
      refine ⟨1 + n₁ + 1, H_c2, H_c1.len, φ₂, hp_tot, hrunB, hinvB, hemb₂,
        fun v hv ↦ by
          dsimp only [φ₂]
          rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hp_c1.len_le)),
            hφ₁_ag v hv],
        fun v hv1 hv2 ↦ ?_, H_c1.lt_len_push _ _, by simp [φ₂], ?_⟩
      · rw [Heap.len_push] at hv2
        by_cases hlt1 : v < H_c1.len
        · dsimp only [φ₂]; rw [Function.update_of_ne (Nat.ne_of_lt hlt1)]
          have ⟨ha', hb'⟩ := hφ₁_new v hv1 hlt1
          exact ⟨ha', Nat.lt_of_lt_of_le hb' hp_push.len_le⟩
        · have hveq : v = H_c1.len := by omega
          subst hveq; simp only [φ₂, Function.update_self, Heap.len_push]
          exact ⟨h₁.prefix_le.len_le, by omega⟩
      · have hMK : K ≤ max 2 K := le_max_right _ _
        have hM2 : 2 ≤ max 2 K := le_max_left _ _
        nlinarith
  | @case _ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ h₀ _ _ ih₀ ih₁ ih₂ =>
    obtain ⟨K₀, hK₀, ih₀'⟩ := ih₀
    obtain ⟨K₁, hK₁, ih₁'⟩ := ih₁
    obtain ⟨K₂, hK₂, ih₂'⟩ := ih₂
    refine ⟨max 3 (max K₀ (max K₁ K₂)), by omega,
      fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
    cases he with
    | @case _ _ _ _ _ _ _ r₀ H₀ c₀ b t₁ t₂ a _ _ c₁ he₀ hnd he_b =>
      have he₀_in : e₀ ∈ tbl.exprs := hsub_expr _ he_in e₀ (by simp [mem_exprSub_self])
      have he₁_in : e₁ ∈ tbl.exprs := hsub_expr _ he_in e₁ (by simp [mem_exprSub_self])
      have he₂_in : e₂ ∈ tbl.exprs := hsub_expr _ he_in e₂ (by simp [mem_exprSub_self])
      have hx₁_in : x₁ ∈ tbl.vars := hvars_sub _ he_in x₁ (by simp)
      have hx₂_in : x₂ ∈ tbl.vars := hvars_sub _ he_in x₂ (by simp)
      have hp_H0 := Heap.prefix_trans he_b.prefix_le hp_amb
      have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.case e₀ x₁ e₁ x₂ e₂), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .expr e₀, ρ_c, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k, ms⟩ := rfl
      have h0_in := mk_dpInTable hemb hamb_U (ctrl := .expr (.case e₀ x₁ e₁ x₂ e₂)) he_in hρ hk hms
      have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k),
          fr.InTable tbl H_c.len := fun fr hfr ↦ by
        rcases List.mem_cons.mp hfr with rfl | hfr'
        · exact he_in
        · exact hk fr hfr'
      obtain ⟨n₀, H_c0, r_c0, φ₀, hp_c0, hrun₀, hinv₀, hemb₀, hφ₀_ag, hφ₀_new,
        hrc0_lt, hφ0_r, hn₀⟩ :=
        ih₀' he₀_in hwt he₀ hp_H0 hamb_U hemb
          (fun v hv ⟨hge, hlt⟩ ↦ hfresh v hv ⟨hge, Nat.lt_of_lt_of_le hlt he_b.prefix_le.len_le⟩)
          (fun y hy ↦ henv y (by simp [hy])) hρ hk1 hms
      have ht₀ := EvalDP.hasType_S1 h₀ hwt he₀
      have hr₀ := ht₀.lt_len
      rw [H₀.hasType_eq hr₀] at ht₀
      have hnd_eq := hemb₀.node_eq hrc0_lt
      rw [hp_H0.getElem_eq (hφ0_r ▸ hr₀)] at hnd_eq
      rw [List.getElem?_eq_getElem hr₀, Option.some.injEq] at hnd
      rw [hnd] at ht₀
      cases hnd_c : H_c0.nodes[r_c0]'hrc0_lt with
      | inj b_c t₁' t₂' a_c =>
        rw [hnd_c] at hnd_eq
        have heq_nd : VNode.inj b_c t₁' t₂' (φ₀ a_c) = VNode.inj b t₁ t₂ a := by
          simpa [hφ0_r, hnd] using hnd_eq
        injection heq_nd with hb_eq _ _ ha_eq
        subst hb_eq
        have ha_lt : a_c < H_c0.len :=
          Nat.lt_trans (H_c0.acyclic r_c0 hrc0_lt a_c (by simp [hnd_c])) hrc0_lt
        have hfresh_b : ∀ v < H_c0.len, ¬(H₀.len ≤ φ₀ v ∧ φ₀ v < H_DP'.len) := by
          intro v hv ⟨hge, hlt⟩
          by_cases hv0 : v < H_c.len
          · rw [hφ₀_ag v hv0] at hge hlt
            exact hfresh v hv0 ⟨le_trans he₀.prefix_le.len_le hge, hlt⟩
          · have ⟨_, hlt0⟩ := hφ₀_new v (Nat.le_of_not_lt hv0) hv; omega
        have hk2 : ∀ fr ∈ (DpCekFrame.popEnv :: k), fr.InTable tbl H_c0.len := fun fr hfr ↦ by
          rcases List.mem_cons.mp hfr with rfl | hfr'
          · trivial
          · exact (hk fr hfr').mono hp_c0.len_le
        have hms0 : ∀ m ∈ ms, ∀ p ∈ m, p.1 < H_c0.len ∧ p.2 < H_c0.len := fun m hm p hp ↦
          ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_c0.len_le,
           Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_c0.len_le⟩
        have hstep1 : dpCekStep ⟨H_c0.nodes, .val r_c0, ρ_c,
              .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k, ms⟩ =
            some ⟨H_c0.nodes, .expr (if b_c then e₁ else e₂),
              (if b_c then x₁ else x₂, a_c) :: ρ_c, .popEnv :: k, ms⟩ := by
          simp [List.getElem?_eq_getElem hrc0_lt, hnd_c]
        have hbranch : ∃ (n_b : ℕ) (H_c1 : Heap) (r_c1 : ℕ) (φ₁ : ℕ → ℕ),
            H_c0.Prefix H_c1 ∧
            dpCekRun n_b ⟨H_c0.nodes, .expr (if b_c then e₁ else e₂),
              (if b_c then x₁ else x₂, a_c) :: ρ_c, .popEnv :: k, ms⟩ =
              ⟨H_c1.nodes, .val r_c1, (if b_c then x₁ else x₂, a_c) :: ρ_c, .popEnv :: k, ms⟩ ∧
            (∀ t ≤ n_b, (dpCekRun t ⟨H_c0.nodes, .expr (if b_c then e₁ else e₂),
              (if b_c then x₁ else x₂, a_c) :: ρ_c, .popEnv :: k, ms⟩).InTable tbl U_all) ∧
            HeapEmbed H_c1 H_amb φ₁ ∧
            (∀ v < H_c0.len, φ₁ v = φ₀ v) ∧
            (∀ v, H_c0.len ≤ v → v < H_c1.len → H₀.len ≤ φ₁ v ∧ φ₁ v < H_DP'.len) ∧
            r_c1 < H_c1.len ∧ φ₁ r_c1 = r_DP ∧ n_b ≤ max K₁ K₂ * c₁ := by
          cases b_c with
          | true =>
            simp only [↓reduceIte, NormTy.sum.injEq] at ht₀ he_b ⊢
            have henv₁ : ∀ y ∈ e₁.fv, ∃ rc rd,
                Env.lookup ((x₁, a_c) :: ρ_c) y = some rc ∧
                Env.lookup (θ_DP.extend x₁ a) y = some rd ∧
                rc < H_c0.len ∧ φ₀ rc = rd := by
              intro y hy
              by_cases hyx : y = x₁
              · subst hyx
                exact ⟨a_c, a, by simp, by simp [Env.extend_eq_cons], ha_lt, ha_eq⟩
              · obtain ⟨rc, rd, hlc, hld, hrlt, hφr⟩ := henv y (by simp [hy, hyx])
                exact ⟨rc, rd, by simp [hyx, hlc],
                  by simp [Env.extend_eq_cons, hyx, hld],
                  Nat.lt_of_lt_of_le hrlt hp_c0.len_le, by rw [hφ₀_ag rc hrlt, hφr]⟩
            have hρ₁ : ∀ p ∈ ((x₁, a_c) :: ρ_c), p.1 ∈ tbl.vars ∧ p.2 < H_c0.len := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨hx₁_in, ha_lt⟩
              · exact ⟨(hρ p hp').1, Nat.lt_of_lt_of_le (hρ p hp').2 hp_c0.len_le⟩
            obtain ⟨n_b, H_c1, r_c1, φ₁, hp1, hr1, hi1, he1, hfa, hfn, hrl, hfr, hnb⟩ :=
              ih₁' he₁_in ((hwt.mono he₀.prefix_le).extend x₁ (ht₀.1.1 ▸ ht₀.2)) he_b
                hp_amb hamb_U hemb₀ hfresh_b henv₁ hρ₁ hk2 hms0
            exact ⟨n_b, H_c1, r_c1, φ₁, hp1, hr1, hi1, he1, hfa, hfn, hrl, hfr,
              le_trans hnb (Nat.mul_le_mul_right c₁ (le_max_left _ _))⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, NormTy.sum.injEq] at ht₀ he_b ⊢
            have henv₂ : ∀ y ∈ e₂.fv, ∃ rc rd,
                Env.lookup ((x₂, a_c) :: ρ_c) y = some rc ∧
                Env.lookup (θ_DP.extend x₂ a) y = some rd ∧
                rc < H_c0.len ∧ φ₀ rc = rd := by
              intro y hy
              by_cases hyx : y = x₂
              · subst hyx
                exact ⟨a_c, a, by simp, by simp [Env.extend_eq_cons], ha_lt, ha_eq⟩
              · obtain ⟨rc, rd, hlc, hld, hrlt, hφr⟩ := henv y (by simp [hy, hyx])
                exact ⟨rc, rd, by simp [hyx, hlc],
                  by simp [Env.extend_eq_cons, hyx, hld],
                  Nat.lt_of_lt_of_le hrlt hp_c0.len_le, by rw [hφ₀_ag rc hrlt, hφr]⟩
            have hρ₂ : ∀ p ∈ ((x₂, a_c) :: ρ_c), p.1 ∈ tbl.vars ∧ p.2 < H_c0.len := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨hx₂_in, ha_lt⟩
              · exact ⟨(hρ p hp').1, Nat.lt_of_lt_of_le (hρ p hp').2 hp_c0.len_le⟩
            obtain ⟨n_b, H_c1, r_c1, φ₁, hp1, hr1, hi1, he1, hfa, hfn, hrl, hfr, hnb⟩ :=
              ih₂' he₂_in ((hwt.mono he₀.prefix_le).extend x₂ (ht₀.1.2 ▸ ht₀.2)) he_b
                hp_amb hamb_U hemb₀ hfresh_b henv₂ hρ₂ hk2 hms0
            exact ⟨n_b, H_c1, r_c1, φ₁, hp1, hr1, hi1, he1, hfa, hfn, hrl, hfr,
              le_trans hnb (Nat.mul_le_mul_right c₁ (le_max_right _ _))⟩
        obtain ⟨n_b, H_c1, r_c1, φ₁, hp_c1, hrun_b, hinv_b, hemb₁, hφ₁_ag, hφ₁_new,
          hrc1_lt, hφ1_r, hnb⟩ := hbranch
        have hp_tot := Heap.prefix_trans hp_c0 hp_c1
        have hstep2 : dpCekStep ⟨H_c1.nodes, .val r_c1,
              (if b_c then x₁ else x₂, a_c) :: ρ_c, .popEnv :: k, ms⟩ =
            some ⟨H_c1.nodes, .val r_c1, ρ_c, k, ms⟩ := rfl
        have hfin_in := mk_dpInTable hemb₁ hamb_U (ctrl := .val r_c1) hrc1_lt
          (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_tot.len_le⟩)
          (fun fr hfr ↦ (hk fr hfr).mono hp_tot.len_le)
          (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_tot.len_le,
            Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_tot.len_le⟩)
        obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₀ hinv₀
        obtain ⟨hrunB, hinvB⟩ :=
          dpCekRun_step_cons (hrun₀ ▸ hinv₀ n₀ (le_refl _)) hstep1 hrun_b hinv_b
        obtain ⟨hrunC, hinvC⟩ := dpCekRun_trans_inTable hrunA hinvA hrunB hinvB
        obtain ⟨hrunD, hinvD⟩ := dpCekRun_step_snoc hrunC hinvC hstep2 hfin_in
        refine ⟨1 + n₀ + (1 + n_b) + 1, H_c1, r_c1, φ₁, hp_tot, hrunD, hinvD, hemb₁,
          fun v hv ↦ by rw [hφ₁_ag v (Nat.lt_of_lt_of_le hv hp_c0.len_le), hφ₀_ag v hv],
          fun v hv1 hv2 ↦ ?_, hrc1_lt, hφ1_r, ?_⟩
        · by_cases hlt0 : v < H_c0.len
          · rw [hφ₁_ag v hlt0]
            have ⟨ha', hb'⟩ := hφ₀_new v hv1 hlt0
            exact ⟨ha', Nat.lt_of_lt_of_le hb' he_b.prefix_le.len_le⟩
          · have ⟨ha', hb'⟩ := hφ₁_new v (Nat.le_of_not_lt hlt0) hv2
            exact ⟨le_trans he₀.prefix_le.len_le ha', hb'⟩
        · have hM0 : K₀ ≤ max 3 (max K₀ (max K₁ K₂)) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hM12 : max K₁ K₂ ≤ max 3 (max K₀ (max K₁ K₂)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hM3 : 3 ≤ max 3 (max K₀ (max K₁ K₂)) := le_max_left _ _
          nlinarith
      | _ => rw [hnd_c] at hnd_eq; simp [hφ0_r, hnd] at hnd_eq
  | @constr _ P e₀ _ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨max 2 K, by omega, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
    cases he with
    | @constr _ _ _ _ r₁ H₁ c₁ h₁ hr₁ =>
      have he₀_in : e₀ ∈ tbl.exprs := hsub_expr _ he_in e₀ (by simp [mem_exprSub_self])
      have hp_push := H₁.prefix_push (.constr P r₁) (children_constr_lt hr₁)
      have hp_H1 := Heap.prefix_trans hp_push hp_amb
      have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.constr P e₀), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .expr e₀, ρ_c, .exprFrame (.constr P e₀) :: k, ms⟩ := rfl
      have h0_in := mk_dpInTable hemb hamb_U (ctrl := .expr (.constr P e₀)) he_in hρ hk hms
      have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.constr P e₀) :: k), fr.InTable tbl H_c.len :=
        fun fr hfr ↦ by
          rcases List.mem_cons.mp hfr with rfl | hfr'
          · exact he_in
          · exact hk fr hfr'
      obtain ⟨n₁, H_c1, r_c1, φ₁, hp_c1, hrun₁, hinv₁, hemb₁, hφ₁_ag, hφ₁_new,
        hrc1_lt, hφ1_r, hn₁⟩ :=
        ih' he₀_in hwt h₁ hp_H1 hamb_U hemb
          (fun v hv ⟨hge, hlt⟩ ↦ hfresh v hv ⟨hge, Nat.lt_of_lt_of_le hlt hp_push.len_le⟩)
          (by simpa using henv) hρ hk1 hms
      set H_c2 := H_c1.push (.constr P r_c1) (children_constr_lt hrc1_lt)
      set φ₂ := Function.update φ₁ H_c1.len H₁.len
      have hidx : H₁.len < H_amb.len :=
        Nat.lt_of_lt_of_le (H₁.lt_len_push _ (children_constr_lt hr₁)) hp_amb.len_le
      have hnd_eq : (VNode.constr P r_c1).mapChildren φ₁ = H_amb.nodes[H₁.len]'hidx := by
        rw [hp_amb.getElem_eq (H₁.lt_len_push _ (children_constr_lt hr₁)), Heap.getElem_push_self]
        simp [hφ1_r]
      have hfresh2 : ∀ v < H_c1.len, φ₁ v ≠ H₁.len := by
        intro v hv heq
        by_cases hv0 : v < H_c.len
        · rw [hφ₁_ag v hv0] at heq
          exact hfresh v hv0 ⟨by rw [heq]; exact h₁.prefix_le.len_le,
            by rw [heq, Heap.len_push]; omega⟩
        · have ⟨_, hlt1⟩ := hφ₁_new v (Nat.le_of_not_lt hv0) hv; omega
      have hemb₂ : HeapEmbed H_c2 H_amb φ₂ :=
        hemb₁.push (.constr P r_c1) (children_constr_lt hrc1_lt) hidx hfresh2 hnd_eq
      have hp_c2 := H_c1.prefix_push (.constr P r_c1) (children_constr_lt hrc1_lt)
      have hp_tot := Heap.prefix_trans hp_c1 hp_c2
      have hstep1 : dpCekStep ⟨H_c1.nodes, .val r_c1, ρ_c, .exprFrame (.constr P e₀) :: k, ms⟩ =
          some ⟨H_c2.nodes, .val H_c1.len, ρ_c, k, ms⟩ := rfl
      have hfin_in := mk_dpInTable hemb₂ hamb_U (ctrl := .val H_c1.len) (H_c1.lt_len_push _ _)
        (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_tot.len_le⟩)
        (fun fr hfr ↦ (hk fr hfr).mono hp_tot.len_le)
        (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_tot.len_le,
          Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_tot.len_le⟩)
      obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₁ hinv₁
      obtain ⟨hrunB, hinvB⟩ := dpCekRun_step_snoc hrunA hinvA hstep1 hfin_in
      refine ⟨1 + n₁ + 1, H_c2, H_c1.len, φ₂, hp_tot, hrunB, hinvB, hemb₂,
        fun v hv ↦ by
          dsimp only [φ₂]
          rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hp_c1.len_le)),
            hφ₁_ag v hv],
        fun v hv1 hv2 ↦ ?_, H_c1.lt_len_push _ _, by simp [φ₂], ?_⟩
      · rw [Heap.len_push] at hv2
        by_cases hlt1 : v < H_c1.len
        · dsimp only [φ₂]; rw [Function.update_of_ne (Nat.ne_of_lt hlt1)]
          have ⟨ha', hb'⟩ := hφ₁_new v hv1 hlt1
          exact ⟨ha', Nat.lt_of_lt_of_le hb' hp_push.len_le⟩
        · have hveq : v = H_c1.len := by omega
          subst hveq; simp only [φ₂, Function.update_self, Heap.len_push]
          exact ⟨h₁.prefix_le.len_le, by omega⟩
      · have hMK : K ≤ max 2 K := le_max_right _ _
        have hM2 : 2 ≤ max 2 K := le_max_left _ _
        nlinarith
  | @destr _ P e₀ _ ih =>
    obtain ⟨K, hK, ih'⟩ := ih
    refine ⟨max 2 K, by omega, fun {H_DP H_DP' H_amb H_c} {θ_DP ρ_c r_DP c_DP φ k ms}
        he_in hwt he hp_amb hamb_U hemb hfresh henv hρ hk hms ↦ ?_⟩
    cases he with
    | @destr _ _ _ _ r₁ _ _ a h₁ hnd =>
      have he₀_in : e₀ ∈ tbl.exprs := hsub_expr _ he_in e₀ (by simp [mem_exprSub_self])
      have hstep0 : dpCekStep ⟨H_c.nodes, .expr (.destr P e₀), ρ_c, k, ms⟩ =
          some ⟨H_c.nodes, .expr e₀, ρ_c, .exprFrame (.destr P e₀) :: k, ms⟩ := rfl
      have h0_in := mk_dpInTable hemb hamb_U (ctrl := .expr (.destr P e₀)) he_in hρ hk hms
      have hk1 : ∀ fr ∈ (DpCekFrame.exprFrame (.destr P e₀) :: k), fr.InTable tbl H_c.len :=
        fun fr hfr ↦ by
          rcases List.mem_cons.mp hfr with rfl | hfr'
          · exact he_in
          · exact hk fr hfr'
      obtain ⟨n₁, H_c1, r_c1, φ₁, hp_c1, hrun₁, hinv₁, hemb₁, hφ₁_ag, hφ₁_new,
        hrc1_lt, hφ1_r, hn₁⟩ :=
        ih' he₀_in hwt h₁ hp_amb hamb_U hemb hfresh (by simpa using henv) hρ hk1 hms
      have hnd_eq := hemb₁.node_eq hrc1_lt
      have hr₁_lt : r₁ < H_DP'.len := h₁.root_lt
      rw [hp_amb.getElem_eq (hφ1_r ▸ hr₁_lt)] at hnd_eq
      rw [List.getElem?_eq_getElem hr₁_lt, Option.some.injEq] at hnd
      cases hnd_c : H_c1.nodes[r_c1]'hrc1_lt with
      | constr P' a_c =>
        rw [hnd_c] at hnd_eq
        have heq_nd : VNode.constr P' (φ₁ a_c) = VNode.constr P r_DP := by
          simpa [hφ1_r, hnd] using hnd_eq
        injection heq_nd with _ ha_eq
        have ha_lt : a_c < H_c1.len :=
          Nat.lt_trans (H_c1.acyclic r_c1 hrc1_lt a_c (by simp [hnd_c])) hrc1_lt
        have hstep1 : dpCekStep ⟨H_c1.nodes, .val r_c1, ρ_c, .exprFrame (.destr P e₀) :: k, ms⟩ =
            some ⟨H_c1.nodes, .val a_c, ρ_c, k, ms⟩ := by
          simp [List.getElem?_eq_getElem hrc1_lt, hnd_c]
        have hfin_in := mk_dpInTable hemb₁ hamb_U (ctrl := .val a_c) ha_lt
          (fun p hp ↦ ⟨(hρ p hp).1, Nat.lt_of_lt_of_le (hρ p hp).2 hp_c1.len_le⟩)
          (fun fr hfr ↦ (hk fr hfr).mono hp_c1.len_le)
          (fun m hm p hp ↦ ⟨Nat.lt_of_lt_of_le (hms m hm p hp).1 hp_c1.len_le,
            Nat.lt_of_lt_of_le (hms m hm p hp).2 hp_c1.len_le⟩)
        obtain ⟨hrunA, hinvA⟩ := dpCekRun_step_cons h0_in hstep0 hrun₁ hinv₁
        obtain ⟨hrunB, hinvB⟩ := dpCekRun_step_snoc hrunA hinvA hstep1 hfin_in
        refine ⟨1 + n₁ + 1, H_c1, a_c, φ₁, hp_c1, hrunB, hinvB, hemb₁,
          hφ₁_ag, hφ₁_new, ha_lt, ha_eq, ?_⟩
        have hMK : K ≤ max 2 K := le_max_right _ _
        have hM2 : 2 ≤ max 2 K := le_max_left _ _
        nlinarith
      | _ => rw [hnd_c] at hnd_eq; simp [hφ1_r, hnd] at hnd_eq
  | @fold Γ₀ P z e₀ e₁ γ _ hstep_ty he₁ ih₀ ih₁ =>
    obtain ⟨z', e₀', K₀, heq, hK₀, hfn⟩ := ih₀
    injection heq with hz he₀'; subst hz; subst he₀'
    obtain ⟨K₁, hK₁, ih₁'⟩ := ih₁
    have hstep_b : HasTypeS1 (Γ₀.extend z (P.applyNorm γ)) e₀ (.ground γ) := by
      cases hstep_ty with | lam _ hb => exact hb
    exact evalDP_fold_to_dpCekRun hsub_expr hvars_sub hfolds_sub hpolys_sub
      hstep_b he₁ hK₀ hK₁ hfn ih₁'

/-- Closed-function specialization of `evalDP_to_dpCekRun_gen`: for any closed `S₁⁻` function
`λ x₁. body : γ₁ → γ₀`, there exist a finite type universe `U_all` and a constant `K ≥ 1` such
that for every acyclic input heap `H_init` with `H_init.HasType (H_init.len - 1) γ₁` and all
vertices reachable from `H_init.len - 1`, `dpCekRun` simulates `EvalDP body [(x₁, H_init.len - 1)]
H_init r_DP H_DP' c_DP` in `n ≤ K · c_DP` steps, yielding a final acyclic heap `H_fin` and root
`r_fin < H_fin.len` with `H_fin.unfold r_fin = H_DP'.unfold r_DP` and all intermediate states
satisfying `DpCekState.InTable (mkDpTables x₁ body) U_all`. -/
theorem evalDP_to_dpCekRun {x₁ : ℕ} {body : Expr} {γ₁ γ₀ : NormTy}
    (hf : HasTypeS1 [] (.lam x₁ body) (.arrow γ₁ γ₀)) :
    ∃ (U_all : Finset NormTy) (K : ℕ), 1 ≤ K ∧
      ∀ {H_init H_DP' : Heap} {r_DP c_DP : ℕ},
        1 ≤ H_init.len →
        H_init.HasType (H_init.len - 1) γ₁ →
        (∀ j < H_init.len, j ∈ H_init.reach (H_init.len - 1)) →
        EvalDP body [(x₁, H_init.len - 1)] H_init r_DP H_DP' c_DP →
        ∃ (n : ℕ) (H_fin : Heap) (r_fin : ℕ),
          H_init.Prefix H_fin ∧
          dpCekRun n ⟨H_init.nodes, .expr body, [(x₁, H_init.len - 1)], [], []⟩ =
            ⟨H_fin.nodes, .val r_fin, [(x₁, H_init.len - 1)], [], []⟩ ∧
          (∀ t ≤ n,
            (dpCekRun t ⟨H_init.nodes, .expr body, [(x₁, H_init.len - 1)], [], []⟩).InTable
              (mkDpTables x₁ body) U_all) ∧
          r_fin < H_fin.len ∧
          H_fin.unfold r_fin = H_DP'.unfold r_DP ∧
          H_fin.HasType r_fin γ₀ ∧
          n ≤ K * c_DP := by
  obtain ⟨U, _, hderU⟩ := hf.exists_type_universe
  cases hderU with
  | @lam _ _ _ _ _ _ hγ₁_U hbodyU =>
    let U_all : Finset NormTy := U.biUnion tyFinset
    have hU_sub : ∀ t ∈ U, tyFinset t ⊆ U_all := fun t ht ↦ Finset.subset_biUnion_of_mem tyFinset ht
    let tbl := mkDpTables x₁ body
    have hsub_e : ∀ e ∈ tbl.exprs, ∀ e' ∈ exprSub e, e' ∈ tbl.exprs :=
      fun _ he _ he' ↦ exprSub_subset_of_mem he _ he'
    have hsub_v : ∀ e ∈ tbl.exprs, ∀ x ∈ exprVars e, x ∈ tbl.vars := fun e he x hx ↦
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, hx⟩)
    have hsub_f : ∀ P γ z b e₁, Expr.fold P γ (.lam z b) e₁ ∈ tbl.exprs →
        ⟨P, γ, z, b⟩ ∈ tbl.folds := fun _ _ _ _ _ h ↦ mem_foldsOfExprs h
    have hsub_p : ∀ fd ∈ tbl.folds, ∀ F ∈ polySub fd.P, (F, fd.γ) ∈ tbl.polys :=
      fun fd hfd F hF ↦ List.mem_flatMap.mpr ⟨fd, hfd, List.mem_map.mpr ⟨F, hF, rfl⟩⟩
    obtain ⟨K, hK, hsim⟩ := evalDP_to_dpCekRun_gen (tbl := tbl) (U_all := U_all)
      hsub_e hsub_v hsub_f hsub_p hbodyU.toS1
    refine ⟨U_all, K, hK, fun {H_init H_DP'} {r_DP c_DP} hpos hr_ty hall he ↦ ?_⟩
    have hH_init_U : ∀ nd ∈ H_init.nodes, nd.ty ∈ U_all := by
      intro nd hnd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnd
      obtain ⟨σ, hσ, hj_ty⟩ := H_init.reach_hasType_tyFinset hr_ty j (hall j hj)
      rw [hj_ty.node_ty]
      exact hU_sub γ₁ hγ₁_U hσ
    have hwt : Env.WellTyped H_init (Ctx.extend [] x₁ γ₁) [(x₁, H_init.len - 1)] := by
      intro y τ hlu
      simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hlu
      split_ifs at hlu with hy
      subst hy; injection hlu with hτ; subst hτ
      exact ⟨H_init.len - 1, by simp, hr_ty⟩
    have hH_DP'_U : ∀ nd ∈ H_DP'.nodes, nd.ty ∈ U_all :=
      EvalDP.all_node_ty_mem_U hU_sub hbodyU hwt hH_init_U he
    have henv : ∀ x ∈ body.fv, ∃ r_c r_d,
        Env.lookup [(x₁, H_init.len - 1)] x = some r_c ∧
        Env.lookup [(x₁, H_init.len - 1)] x = some r_d ∧
        r_c < H_init.len ∧ _root_.id r_c = r_d := by
      intro x hx
      obtain ⟨σ, hσ⟩ := hasTypeS1_fv_mem hbodyU.toS1 x hx
      simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hσ
      split_ifs at hσ with hxx
      subst hxx
      exact ⟨H_init.len - 1, H_init.len - 1, by simp, by simp,
        by omega, rfl⟩
    have hemb0 : HeapEmbed H_init H_DP' _root_.id := by
      refine ⟨fun v hv ↦ ⟨Nat.lt_of_lt_of_le hv he.prefix_le.len_le, ?_⟩, fun _ _ _ _ h ↦ h⟩
      simp only [id_eq]
      rw [he.prefix_le.getElem_eq hv]
      cases hnd : H_init.nodes[v]'hv <;> simp
    obtain ⟨n, H_fin, r_fin, φ', hp_fin, hrun, hinv, hemb_f, _, _, hrf_lt, hφf_r, hn⟩ :=
      hsim (mem_exprSub_self body) hwt he (Heap.prefix_refl _) hH_DP'_U hemb0
        (fun v hv ⟨hge, _⟩ ↦ by simp only [id_eq] at hge; omega) henv
        (fun p hp ↦ by
          simp only [List.mem_singleton] at hp; subst hp
          exact ⟨List.mem_cons_self, by omega⟩)
        (fun _ h ↦ False.elim (List.not_mem_nil h))
        (fun _ h ↦ False.elim (List.not_mem_nil h))
    have hunf_eq : H_fin.unfold r_fin = H_DP'.unfold r_DP := by
      rw [hemb_f.unfold_eq hrf_lt, hφf_r]
    have hty_dp := EvalDP.hasType_S1 hbodyU.toS1 hwt he
    have hty_fin : H_fin.HasType r_fin γ₀ :=
      (hemb_f.isHomAt hrf_lt).hasType_iff γ₀ |>.mpr (hφf_r.symm ▸ hty_dp)
    exact ⟨n, H_fin, r_fin, hp_fin, hrun, hinv, hrf_lt, hunf_eq, hty_fin, hn⟩

end Papers.arxiv_2205_10348
