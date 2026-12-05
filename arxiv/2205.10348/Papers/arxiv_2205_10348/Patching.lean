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

public import Papers.arxiv_2205_10348.PatchingFold

/-!
# Full-Span `EvalDP` Simulation (Appendix A.4)

This module proves `evalDP_fullSpan_iso`, showing that evaluating any well-typed `RS₁⁻ + I`
expression whose free variables have full-span isomorphic bindings yields a full-span
`PatchWitness` on `RTy.ofNorm γ.toNorm` (needed for the `toNorm` case of **Lemma `l:patch`** in
Appendix A.4 of Danner and Royer, `arXiv:2205.10348`).

## Main results

- `evalDP_fullSpan_iso`: full-span simulation for all `RS₁⁻ + I` expressions (delegating `fold`
  to `evalDP_fullSpan_iso_fold`).
-/

public section

namespace Papers.arxiv_2205_10348

/-- Full-span `EvalDP` simulation: whenever every free variable of `e` has full-span isomorphic
bindings in `items`, evaluating `e` in `H₁` and `H₂` produces a `PatchWitness` at the full normal
type `RTy.ofNorm γ.toNorm`. -/
theorem evalDP_fullSpan_iso {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    (ht : HasTypeRSExt I Γ e (.ground γ)) :
    ∀ {H₁ H₂ H₁' H₂' : Heap} {θ₁ θ₂ : Env} {r₁ r₂ c₁ c₂ : ℕ}
      {items : List (RTy × ℕ × ℕ)} (φ : MultiSpanIso H₁ H₂ items),
      Env.WellTypedR H₁ Γ θ₁ → Env.WellTypedR H₂ Γ θ₂ →
      (∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len) →
      (∀ x ∈ e.fv, ∀ σ u₁ u₂, Γ.lookup x = some σ → θ₁.lookup x = some u₁ →
        θ₂.lookup x = some u₂ → (RTy.ofNorm σ.toNorm, u₁, u₂) ∈ items) →
      EvalDP e θ₁ H₁ r₁ H₁' c₁ → EvalDP e θ₂ H₂ r₂ H₂' c₂ →
      PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm γ.toNorm) r₁ r₂ φ := by
  suffices hgen : ∀ {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty},
      HasTypeRSExt I Γ e τ →
      match τ with
      | .ground γ =>
        ∀ {H₁ H₂ H₁' H₂' : Heap} {θ₁ θ₂ : Env} {r₁ r₂ c₁ c₂ : ℕ}
          {items : List (RTy × ℕ × ℕ)} (φ : MultiSpanIso H₁ H₂ items),
          Env.WellTypedR H₁ Γ θ₁ → Env.WellTypedR H₂ Γ θ₂ →
          (∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len) →
          (∀ x ∈ e.fv, ∀ σ u₁ u₂, Γ.lookup x = some σ → θ₁.lookup x = some u₁ →
            θ₂.lookup x = some u₂ → (RTy.ofNorm σ.toNorm, u₁, u₂) ∈ items) →
          EvalDP e θ₁ H₁ r₁ H₁' c₁ → EvalDP e θ₂ H₂ r₂ H₂' c₂ →
          PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm γ.toNorm) r₁ r₂ φ
      | .arrow γ₁ γ₀ =>
        ∃ z body, e = .lam z body ∧
          HasTypeRSExt I (Γ.extend z γ₁) body (.ground γ₀) ∧
          ∀ {H₁ H₂ H₁' H₂' : Heap} {θ₁ θ₂ : Env} {a₁ a₂ r₁ r₂ c₁ c₂ : ℕ}
            {items : List (RTy × ℕ × ℕ)} (φ : MultiSpanIso H₁ H₂ items),
            Env.WellTypedR H₁ Γ θ₁ → Env.WellTypedR H₂ Γ θ₂ →
            H₁.HasType a₁ γ₁.toNorm → H₂.HasType a₂ γ₁.toNorm →
            (∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len) →
            (RTy.ofNorm γ₁.toNorm, a₁, a₂) ∈ items →
            (∀ x ∈ (Expr.lam z body).fv, ∀ σ u₁ u₂, Γ.lookup x = some σ →
              θ₁.lookup x = some u₁ → θ₂.lookup x = some u₂ →
              (RTy.ofNorm σ.toNorm, u₁, u₂) ∈ items) →
            EvalDP body (θ₁.extend z a₁) H₁ r₁ H₁' c₁ →
            EvalDP body (θ₂.extend z a₂) H₂ r₂ H₂' c₂ →
            PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm γ₀.toNorm) r₁ r₂ φ by
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ
    exact hgen ht φ
  intro Γ e τ hder
  induction hder with
  | var hlu _ =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ _ _ _ hfv he₁ he₂
    cases he₁ with
    | var hl₁ _ =>
      cases he₂ with
      | var hl₂ _ =>
        have hmem := hfv _ (by simp) _ _ _ hlu hl₁ hl₂
        refine ⟨⟨φ.sublist (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hmem) id),
          fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
          fun u hu _ ↦ mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, hu⟩,
          fun v hv _ ↦ mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, hv⟩⟩
  | @lam Γ z γ₁ γ₀ body _ hbody ih =>
    refine ⟨z, body, rfl, hbody, ?_⟩
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ a₁ a₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ ha₁ ha₂ hlt ha_in hfv he₁ he₂
    refine ih φ (hwt₁.extend z ha₁) (hwt₂.extend z ha₂) hlt ?_ he₁ he₂
    intro x hx σ u₁ u₂ hΓ h1 h2
    by_cases hxz : x = z
    · subst hxz
      simp only [Ctx.lookup_extend_self, Env.lookup_extend_self, Option.some.injEq] at hΓ h1 h2
      subst hΓ; subst h1; subst h2; exact ha_in
    · simp only [Ctx.lookup_extend_ne _ hxz, Env.lookup_extend_ne _ hxz] at hΓ h1 h2
      exact hfv x (by simp [hxz, hx]) σ u₁ u₂ hΓ h1 h2
  | @app Γ e₀ e₁ γ₁ γ₀ h₀ h₁ ih₀ ih₁ =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    obtain ⟨z, body, rfl, _, hfn⟩ := ih₀
    cases he₁ with
    | app he₁a he₁b =>
      cases he₂ with
      | app he₂a he₂b =>
        rename_i a₁ H₁a c₁a c₁b a₂ H₂a c₂a c₂b
        have hw₁ := ih₁ φ hwt₁ hwt₂ hlt
          (fun x hx ↦ hfv x (by simp [hx])) he₁a he₂a
        obtain ⟨ψ₁, h1_to, h1_inv⟩ := hw₁.iso_exists
        have ha₁_ty : H₁a.HasType a₁ γ₁.toNorm := evalDP_hasType_RS h₁ hwt₁ he₁a
        have ha₂_ty : H₂a.HasType a₂ γ₁.toNorm := evalDP_hasType_RS h₁ hwt₂ he₂a
        have hlt₁ : ∀ p ∈ (RTy.ofNorm γ₁.toNorm, a₁, a₂) :: items,
            p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨ha₁_ty.lt_len, ha₂_ty.lt_len⟩
          · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁a.prefix_le.len_le,
              Nat.lt_of_lt_of_le (hlt p hp).2 he₂a.prefix_le.len_le⟩
        have hw₂ := hfn ψ₁ (hwt₁.mono he₁a.prefix_le) (hwt₂.mono he₂a.prefix_le)
          ha₁_ty ha₂_ty hlt₁ List.mem_cons_self
          (fun x hx σ u₁ u₂ hΓ hu1 hu2 ↦
            List.mem_cons_of_mem _ (hfv x (Finset.mem_union_left _ hx) σ u₁ u₂ hΓ hu1 hu2))
          he₁b he₂b
        obtain ⟨ψ₂, h2_to, h2_inv⟩ := hw₂.iso_exists
        refine ⟨⟨ψ₂.sublist (fun p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
          fun u hu ↦ by
            have hu1 : u < H₁a.len := Nat.lt_of_lt_of_le hu he₁a.prefix_le.len_le
            simpa using (h2_to u hu1).trans (h1_to u hu),
          fun v hv ↦ by
            have hv1 : v < H₂a.len := Nat.lt_of_lt_of_le hv he₂a.prefix_le.len_le
            simpa using (h2_inv v hv1).trans (h1_inv v hv)⟩, ?_, ?_⟩
        · intro u hu hu₀
          have hm := hw₂.fresh₁ u hu (Nat.lt_of_lt_of_le hu₀ he₁a.prefix_le.len_le)
          rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqu⟩ := hm
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hw₁.fresh₁ u hqu hu₀
          · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₁.normSpanGraph_prefix_eq he₁a.prefix_le p.1 (hlt p hp).1).1] at hqu
            exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩
        · intro v hv hv₀
          have hm := hw₂.fresh₂ v hv (Nat.lt_of_lt_of_le hv₀ he₂a.prefix_le.len_le)
          rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqv⟩ := hm
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hw₁.fresh₂ v hqv hv₀
          · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₂.normSpanGraph_prefix_eq he₂a.prefix_le p.1 (hlt p hp).2).1] at hqv
            exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩
  | unit =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ _ _ hlt _ he₁ he₂
    cases he₁ with
    | unit =>
      cases he₂ with
      | unit =>
        refine ⟨⟨φ.push_unit hlt, fun u hu ↦ φ.push_unit_toFun_of_lt hlt hu,
          fun v hv ↦ φ.push_unit_invFun_of_lt hlt hv⟩, ?_, ?_⟩
        · intro u hu hu1
          rw [Heap.normSpanGraph_of_isNormal _ rfl] at hu
          simp only [Heap.fullSpanGraph_verts] at hu
          rw [Heap.reach_eq (H₁.lt_len_push _ _), Heap.getElem_push_self] at hu
          simp only [Finset.mem_singleton] at hu; omega
        · intro v hv hv2
          rw [Heap.normSpanGraph_of_isNormal _ rfl] at hv
          simp only [Heap.fullSpanGraph_verts] at hv
          rw [Heap.reach_eq (H₂.lt_len_push _ _), Heap.getElem_push_self] at hv
          simp only [Finset.mem_singleton] at hv; omega
  | @pair Γ e₁ e₂ γ₁ γ₂ h₁ h₂ ih₁ ih₂ =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | pair he₁a he₁b hlt₁a hlt₁b =>
      cases he₂ with
      | pair he₂a he₂b hlt₂a hlt₂b =>
        rename_i a₁ H₁a c₁a b₁ H₁b c₁b a₂ H₂a c₂a b₂ H₂b c₂b
        have hw₁ := ih₁ φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simp [hx])) he₁a he₂a
        obtain ⟨ψ₁, h1_to, h1_inv⟩ := hw₁.iso_exists
        have ha₁_ty : H₁a.HasType a₁ γ₁.toNorm := evalDP_hasType_RS h₁ hwt₁ he₁a
        have ha₂_ty : H₂a.HasType a₂ γ₁.toNorm := evalDP_hasType_RS h₁ hwt₂ he₂a
        have hlta : ∀ p ∈ (RTy.ofNorm γ₁.toNorm, a₁, a₂) :: items,
            p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨ha₁_ty.lt_len, ha₂_ty.lt_len⟩
          · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁a.prefix_le.len_le,
              Nat.lt_of_lt_of_le (hlt p hp).2 he₂a.prefix_le.len_le⟩
        have hw₂ := ih₂ ψ₁ (hwt₁.mono he₁a.prefix_le) (hwt₂.mono he₂a.prefix_le) hlta
          (fun x hx σ u₁ u₂ hΓ hu1 hu2 ↦
            List.mem_cons_of_mem _ (hfv x (by simp [hx]) σ u₁ u₂ hΓ hu1 hu2))
          he₁b he₂b
        obtain ⟨ψ₂, h2_to, h2_inv⟩ := hw₂.iso_exists
        have hb₁_ty : H₁b.HasType b₁ γ₂.toNorm :=
          evalDP_hasType_RS h₂ (hwt₁.mono he₁a.prefix_le) he₁b
        have hb₂_ty : H₂b.HasType b₂ γ₂.toNorm :=
          evalDP_hasType_RS h₂ (hwt₂.mono he₂a.prefix_le) he₂b
        have ha₁_ty' : H₁b.HasType a₁ (RTy.ofNorm γ₁.toNorm).toNorm := by
          rw [RTy.toNorm_ofNorm]; exact ha₁_ty.mono he₁b.prefix_le
        have ha₂_ty' : H₂b.HasType a₂ (RTy.ofNorm γ₁.toNorm).toNorm := by
          rw [RTy.toNorm_ofNorm]; exact ha₂_ty.mono he₂b.prefix_le
        have hb₁_ty' : H₁b.HasType b₁ (RTy.ofNorm γ₂.toNorm).toNorm := by
          rw [RTy.toNorm_ofNorm]; exact hb₁_ty
        have hb₂_ty' : H₂b.HasType b₂ (RTy.ofNorm γ₂.toNorm).toNorm := by
          rw [RTy.toNorm_ofNorm]; exact hb₂_ty
        have hnt₁a : H₁b.nodeTy a₁ = γ₁.toNorm :=
          H₁b.nodeTy_eq_of_hasType (ha₁_ty.mono he₁b.prefix_le)
        have hnt₁b : H₁b.nodeTy b₁ = γ₂.toNorm := H₁b.nodeTy_eq_of_hasType hb₁_ty
        have hnt₂a : H₂b.nodeTy a₂ = γ₁.toNorm :=
          H₂b.nodeTy_eq_of_hasType (ha₂_ty.mono he₂b.prefix_le)
        have hnt₂b : H₂b.nodeTy b₂ = γ₂.toNorm := H₂b.nodeTy_eq_of_hasType hb₂_ty
        have hltb : ∀ p ∈ (RTy.ofNorm γ₂.toNorm, b₁, b₂) ::
            (RTy.ofNorm γ₁.toNorm, a₁, a₂) :: items, p.2.1 < H₁b.len ∧ p.2.2 < H₂b.len := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hb₁_ty.lt_len, hb₂_ty.lt_len⟩
          · exact ⟨Nat.lt_of_lt_of_le (hlta p hp).1 he₁b.prefix_le.len_le,
              Nat.lt_of_lt_of_le (hlta p hp).2 he₂b.prefix_le.len_le⟩
        let ψ₃ := ψ₂.push_pair ha₁_ty' hb₁_ty' ha₂_ty' hb₂_ty' hltb
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        let ψ₃_sub : MultiSpanIso
            (H₁b.push (.pair (H₁b.nodeTy a₁) (H₁b.nodeTy b₁) a₁ b₁) (children_pair_lt hlt₁a hlt₁b))
            (H₂b.push (.pair (H₂b.nodeTy a₂) (H₂b.nodeTy b₂) a₂ b₂) (children_pair_lt hlt₂a hlt₂b))
            ((RTy.ofNorm (RTy.prod γ₁ γ₂).toNorm, H₁b.len, H₂b.len) :: items) :=
          (ψ₃.sublist (items₁ := (.prod (RTy.ofNorm γ₁.toNorm) (RTy.ofNorm γ₂.toNorm),
              H₁b.len, H₂b.len) :: items) (fun p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hp)))).retype
            (by simp [RTy.toNorm_ofNorm, hnt₁a, hnt₁b])
            (by simp [RTy.toNorm_ofNorm, hnt₂a, hnt₂b])
            (by simp)
        refine ⟨⟨ψ₃_sub, ?_, ?_⟩, ?_, ?_⟩
        · intro u hu
          have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu he₁a.prefix_le.len_le
          have hub : u < H₁b.len := Nat.lt_of_lt_of_le hua he₁b.prefix_le.len_le
          have hstep := ψ₂.push_pair_toFun_of_lt ha₁_ty' hb₁_ty' ha₂_ty' hb₂_ty' hltb
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hub
          simpa [ψ₃_sub, ψ₃, hstep, h2_to u hua] using h1_to u hu
        · intro v hv
          have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv he₂a.prefix_le.len_le
          have hvb : v < H₂b.len := Nat.lt_of_lt_of_le hva he₂b.prefix_le.len_le
          have hstep := ψ₂.push_pair_invFun_of_lt ha₁_ty' hb₁_ty' ha₂_ty' hb₂_ty' hltb
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hvb
          simpa [ψ₃_sub, ψ₃, hstep, h2_inv v hva] using h1_inv v hv
        · intro u hu hu₀
          rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hu
          simp only [Heap.fullSpanGraph_verts] at hu
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hu
          simp only [Finset.mem_insert, Finset.mem_union] at hu
          have hne : u ≠ H₁b.len := by
            have := he₁a.prefix_le.len_le; have := he₁b.prefix_le.len_le; omega
          rcases hu with rfl | h1 | h2
          · exact absurd rfl hne
          · rw [H₁b.reach_prefix_eq (H₁b.prefix_push _ _) hlt₁a,
              H₁a.reach_prefix_eq he₁b.prefix_le ha₁_ty.lt_len] at h1
            have h1' : u ∈ (H₁a.normSpanGraph (RTy.ofNorm γ₁.toNorm) a₁).verts := by
              rw [H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw₁.fresh₁ u h1' hu₀
          · rw [H₁b.reach_prefix_eq (H₁b.prefix_push _ _) hlt₁b] at h2
            have h2' : u ∈ (H₁b.normSpanGraph (RTy.ofNorm γ₂.toNorm) b₁).verts := by
              rw [H₁b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h2
            have hm := hw₂.fresh₁ u h2' (Nat.lt_of_lt_of_le hu₀ he₁a.prefix_le.len_le)
            rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqu⟩ := hm
            simp only [List.map_cons, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact hw₁.fresh₁ u hqu hu₀
            · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
              rw [(H₁.normSpanGraph_prefix_eq he₁a.prefix_le p.1 (hlt p hp).1).1] at hqu
              exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩
        · intro v hv hv₀
          rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hv
          simp only [Heap.fullSpanGraph_verts] at hv
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hv
          simp only [Finset.mem_insert, Finset.mem_union] at hv
          have hne : v ≠ H₂b.len := by
            have := he₂a.prefix_le.len_le; have := he₂b.prefix_le.len_le; omega
          rcases hv with rfl | h1 | h2
          · exact absurd rfl hne
          · rw [H₂b.reach_prefix_eq (H₂b.prefix_push _ _) hlt₂a,
              H₂a.reach_prefix_eq he₂b.prefix_le ha₂_ty.lt_len] at h1
            have h1' : v ∈ (H₂a.normSpanGraph (RTy.ofNorm γ₁.toNorm) a₂).verts := by
              rw [H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw₁.fresh₂ v h1' hv₀
          · rw [H₂b.reach_prefix_eq (H₂b.prefix_push _ _) hlt₂b] at h2
            have h2' : v ∈ (H₂b.normSpanGraph (RTy.ofNorm γ₂.toNorm) b₂).verts := by
              rw [H₂b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h2
            have hm := hw₂.fresh₂ v h2' (Nat.lt_of_lt_of_le hv₀ he₂a.prefix_le.len_le)
            rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqv⟩ := hm
            simp only [List.map_cons, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact hw₁.fresh₂ v hqv hv₀
            · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
              rw [(H₂.normSpanGraph_prefix_eq he₂a.prefix_le p.1 (hlt p hp).2).1] at hqv
              exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩
  | @proj Γ b e γ₁ γ₂ he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | proj he₁' hnd₁ =>
      cases he₂ with
      | proj he₂' hnd₂ =>
        rename_i p₁ c₁' t₁ t₂ a₁ b₁ p₂ c₂' t₁' t₂' a₂ b₂
        have hw := ih φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
        obtain ⟨ψ, h_to, h_inv⟩ := hw.iso_exists
        have hp₁_ty : H₁'.HasType p₁ (RTy.prod (RTy.ofNorm γ₁.toNorm)
            (RTy.ofNorm γ₂.toNorm)).toNorm := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₁ he₁'
        have hp₂_ty : H₂'.HasType p₂ (RTy.prod (RTy.ofNorm γ₁.toNorm)
            (RTy.ofNorm γ₂.toNorm)).toNorm := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₂ he₂'
        have hmem_p : (.prod (RTy.ofNorm γ₁.toNorm) (RTy.ofNorm γ₂.toNorm), p₁, p₂) ∈
            (RTy.ofNorm (RTy.prod γ₁ γ₂).toNorm, p₁, p₂) :: items := by
          simp
        let ψ' := ψ.proj b hp₁_ty hp₂_ty hnd₁ hnd₂ hmem_p
        have hite : (if b then RTy.ofNorm γ₁.toNorm else RTy.ofNorm γ₂.toNorm) =
            RTy.ofNorm (if b then γ₁ else γ₂).toNorm := by cases b <;> rfl
        let ψ'_sub : MultiSpanIso H₁' H₂'
            ((RTy.ofNorm (if b then γ₁ else γ₂).toNorm,
              if b then a₁ else b₁, if b then a₂ else b₂) :: items) :=
          (ψ'.sublist (items₁ := ((if b then RTy.ofNorm γ₁.toNorm
              else RTy.ofNorm γ₂.toNorm),
              if b then a₁ else b₁, if b then a₂ else b₂) :: items) (fun p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).retype
            rfl rfl (by rw [hite])
        have hsub₁ : (H₁'.normSpanGraph (RTy.ofNorm (if b then γ₁ else γ₂).toNorm)
            (if b then a₁ else b₁)).verts ⊆
            (H₁'.normSpanGraph (RTy.ofNorm (RTy.prod γ₁ γ₂).toNorm) p₁).verts := by
          have hl1 := hp₁_ty.lt_len
          rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
          cases b
          · exact (H₁'.normSpanGraph_prod_subgraph_right
              (γ₁ := RTy.ofNorm γ₁.toNorm) (γ₂ := RTy.ofNorm γ₂.toNorm) hl1 hnd₁).1
          · exact (H₁'.normSpanGraph_prod_subgraph_left
              (γ₁ := RTy.ofNorm γ₁.toNorm) (γ₂ := RTy.ofNorm γ₂.toNorm) hl1 hnd₁).1
        have hsub₂ : (H₂'.normSpanGraph (RTy.ofNorm (if b then γ₁ else γ₂).toNorm)
            (if b then a₂ else b₂)).verts ⊆
            (H₂'.normSpanGraph (RTy.ofNorm (RTy.prod γ₁ γ₂).toNorm) p₂).verts := by
          have hl2 := hp₂_ty.lt_len
          rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
          cases b
          · exact (H₂'.normSpanGraph_prod_subgraph_right
              (γ₁ := RTy.ofNorm γ₁.toNorm) (γ₂ := RTy.ofNorm γ₂.toNorm) hl2 hnd₂).1
          · exact (H₂'.normSpanGraph_prod_subgraph_left
              (γ₁ := RTy.ofNorm γ₁.toNorm) (γ₂ := RTy.ofNorm γ₂.toNorm) hl2 hnd₂).1
        refine ⟨⟨ψ'_sub,
          fun u hu ↦ (congrFun (MultiSpanIso.retype_toFun _ _ _ _) u).trans
            ((congrFun (MultiSpanIso.sublist_toFun _ _) u).trans
              ((congrFun (MultiSpanIso.proj_toFun _ _ _ _ _ _ _) u).trans (h_to u hu))),
          fun v hv ↦ (congrFun (MultiSpanIso.retype_invFun _ _ _ _) v).trans
            ((congrFun (MultiSpanIso.sublist_invFun _ _) v).trans
              ((congrFun (MultiSpanIso.proj_invFun _ _ _ _ _ _ _) v).trans (h_inv v hv)))⟩,
          fun u hu hu0 ↦ hw.fresh₁ u (hsub₁ hu) hu0,
          fun v hv hv0 ↦ hw.fresh₂ v (hsub₂ hv) hv0⟩
  | @inj Γ b e γ₁ γ₂ _ _ he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | inj he₁' hlt₁ =>
      cases he₂ with
      | inj he₂' hlt₂ =>
        rename_i a₁ H₁a c₁a a₂ H₂a c₂a
        have hw := ih φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
        obtain ⟨ψ, h_to, h_inv⟩ := hw.iso_exists
        have ha₁_ty : H₁a.HasType a₁ (if b then RTy.ofNorm γ₁.toNorm
            else RTy.ofNorm γ₂.toNorm).toNorm := by
          cases b <;> simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₁ he₁'
        have ha₂_ty : H₂a.HasType a₂ (if b then RTy.ofNorm γ₁.toNorm
            else RTy.ofNorm γ₂.toNorm).toNorm := by
          cases b <;> simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₂ he₂'
        have hite : RTy.ofNorm (if b then γ₁ else γ₂).toNorm =
            if b then RTy.ofNorm γ₁.toNorm else RTy.ofNorm γ₂.toNorm := by cases b <;> rfl
        let ψ' : MultiSpanIso H₁a H₂a
            (((if b then RTy.ofNorm γ₁.toNorm else RTy.ofNorm γ₂.toNorm), a₁, a₂) :: items) :=
          ψ.retype rfl rfl (by rw [hite])
        have hlta' : ∀ p ∈ ((if b then RTy.ofNorm γ₁.toNorm else RTy.ofNorm γ₂.toNorm),
            a₁, a₂) :: items, p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hlt₁, hlt₂⟩
          · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁'.prefix_le.len_le,
              Nat.lt_of_lt_of_le (hlt p hp).2 he₂'.prefix_le.len_le⟩
        let ψ₂ := ψ'.push_inj ha₁_ty ha₂_ty hlta' List.mem_cons_self
        let ψ₂_sub : MultiSpanIso
            (H₁a.push (.inj b γ₁.toNorm γ₂.toNorm a₁) (children_inj_lt hlt₁))
            (H₂a.push (.inj b γ₁.toNorm γ₂.toNorm a₂) (children_inj_lt hlt₂))
            ((RTy.ofNorm (RTy.sum γ₁ γ₂).toNorm, H₁a.len, H₂a.len) :: items) :=
          (ψ₂.sublist (items₁ := (.sum (RTy.ofNorm γ₁.toNorm) (RTy.ofNorm γ₂.toNorm),
              H₁a.len, H₂a.len) :: items) (fun p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).retype
            (by simp [RTy.toNorm_ofNorm])
            (by simp [RTy.toNorm_ofNorm])
            (by simp)
        refine ⟨⟨ψ₂_sub, ?_, ?_⟩, ?_, ?_⟩
        · intro u hu
          have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu he₁'.prefix_le.len_le
          have hstep := ψ'.push_inj_toFun_of_lt ha₁_ty ha₂_ty hlta' List.mem_cons_self hua
          simpa [ψ₂_sub, ψ₂, ψ', hstep] using h_to u hu
        · intro v hv
          have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv he₂'.prefix_le.len_le
          have hstep := ψ'.push_inj_invFun_of_lt ha₁_ty ha₂_ty hlta' List.mem_cons_self hva
          simpa [ψ₂_sub, ψ₂, ψ', hstep] using h_inv v hv
        · intro u hu hu₀
          rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hu
          simp only [Heap.fullSpanGraph_verts] at hu
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hu
          simp only [Finset.mem_insert] at hu
          have hne : u ≠ H₁a.len := by have := he₁'.prefix_le.len_le; omega
          rcases hu with rfl | h1
          · exact absurd rfl hne
          · rw [H₁a.reach_prefix_eq (H₁a.prefix_push _ _) hlt₁] at h1
            have h1' : u ∈ (H₁a.normSpanGraph
                (RTy.ofNorm (if b then γ₁ else γ₂).toNorm) a₁).verts := by
              rw [H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw.fresh₁ u h1' hu₀
        · intro v hv hv₀
          rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hv
          simp only [Heap.fullSpanGraph_verts] at hv
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hv
          simp only [Finset.mem_insert] at hv
          have hne : v ≠ H₂a.len := by have := he₂'.prefix_le.len_le; omega
          rcases hv with rfl | h1
          · exact absurd rfl hne
          · rw [H₂a.reach_prefix_eq (H₂a.prefix_push _ _) hlt₂] at h1
            have h1' : v ∈ (H₂a.normSpanGraph
                (RTy.ofNorm (if b then γ₁ else γ₂).toNorm) a₂).verts := by
              rw [H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw.fresh₂ v h1' hv₀
  | @case Γ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ _ h₀ h₁ h₂ ih₀ ih₁ ih₂ =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | case he₁₀ hnd₁ he₁b =>
      cases he₂ with
      | case he₂₀ hnd₂ he₂b =>
        rename_i s₁ H₁₀ c₁₀ b₁ t₁ t₂ a₁ c₁b s₂ H₂₀ c₂₀ b₂ t₁' t₂' a₂ c₂b
        have hw₀ := ih₀ φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simp [hx])) he₁₀ he₂₀
        obtain ⟨ψ₀, h0_to, h0_inv⟩ := hw₀.iso_exists
        have hs₁_ty : H₁₀.HasType s₁ (RTy.sum (RTy.ofNorm γ₁.toNorm)
            (RTy.ofNorm γ₂.toNorm)).toNorm := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS h₀ hwt₁ he₁₀
        have hs₂_ty : H₂₀.HasType s₂ (RTy.sum (RTy.ofNorm γ₁.toNorm)
            (RTy.ofNorm γ₂.toNorm)).toNorm := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS h₀ hwt₂ he₂₀
        have hns : (RTy.sum (RTy.ofNorm γ₁.toNorm) (RTy.ofNorm γ₂.toNorm)).isNormal = true := by
          simp [RTy.isNormal_ofNorm]
        have hmem_s : (.sum (RTy.ofNorm γ₁.toNorm) (RTy.ofNorm γ₂.toNorm), s₁, s₂) ∈
            (RTy.ofNorm (RTy.sum γ₁ γ₂).toNorm, s₁, s₂) :: items := by
          simp
        obtain ⟨hb_eq, ψ₁, h1_to, h1_inv⟩ :=
          ψ₀.case_branch hns hs₁_ty hs₂_ty hnd₁ hnd₂ hmem_s
        subst hb_eq
        have ha₁_ty : H₁₀.HasType a₁ (if b₁ then γ₁ else γ₂).toNorm := by
          have hl1 := hs₁_ty.lt_len; have hw1 := hs₁_ty; rw [H₁₀.hasType_eq hl1] at hw1
          rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
          rw [hnd₁] at hw1; simp only [
                              RTy.toNorm_sum,
                              RTy.toNorm_ofNorm, NormTy.sum.injEq] at hw1
          obtain ⟨⟨rfl, rfl⟩, ha⟩ := hw1; cases b₁ <;> exact ha
        have ha₂_ty : H₂₀.HasType a₂ (if b₁ then γ₁ else γ₂).toNorm := by
          have hl2 := hs₂_ty.lt_len; have hw2 := hs₂_ty; rw [H₂₀.hasType_eq hl2] at hw2
          rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
          rw [hnd₂] at hw2; simp only [
                              RTy.toNorm_sum,
                              RTy.toNorm_ofNorm, NormTy.sum.injEq] at hw2
          obtain ⟨⟨rfl, rfl⟩, ha⟩ := hw2; cases b₁ <;> exact ha
        have hlt₁ : ∀ p ∈ ((if b₁ then RTy.ofNorm γ₁.toNorm else RTy.ofNorm γ₂.toNorm),
            a₁, a₂) :: (RTy.ofNorm (RTy.sum γ₁ γ₂).toNorm, s₁, s₂) :: items,
            p.2.1 < H₁₀.len ∧ p.2.2 < H₂₀.len := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨ha₁_ty.lt_len, ha₂_ty.lt_len⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨hs₁_ty.lt_len, hs₂_ty.lt_len⟩
            · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁₀.prefix_le.len_le,
                Nat.lt_of_lt_of_le (hlt p hp).2 he₂₀.prefix_le.len_le⟩
        have hsub₁ : (H₁₀.normSpanGraph (if b₁ then RTy.ofNorm γ₁.toNorm
            else RTy.ofNorm γ₂.toNorm) a₁).verts ⊆
            (H₁₀.normSpanGraph (RTy.ofNorm (RTy.sum γ₁ γ₂).toNorm) s₁).verts := by
          have hl1 := hs₁_ty.lt_len
          rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
          exact (H₁₀.normSpanGraph_sum_subgraph
            (γ₁ := RTy.ofNorm γ₁.toNorm) (γ₂ := RTy.ofNorm γ₂.toNorm) hl1 hnd₁).1
        have hsub₂ : (H₂₀.normSpanGraph (if b₁ then RTy.ofNorm γ₁.toNorm
            else RTy.ofNorm γ₂.toNorm) a₂).verts ⊆
            (H₂₀.normSpanGraph (RTy.ofNorm (RTy.sum γ₁ γ₂).toNorm) s₂).verts := by
          have hl2 := hs₂_ty.lt_len
          rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
          exact (H₂₀.normSpanGraph_sum_subgraph
            (γ₁ := RTy.ofNorm γ₁.toNorm) (γ₂ := RTy.ofNorm γ₂.toNorm) hl2 hnd₂).1
        have hwb : PatchWitness H₁₀ H₁' H₂₀ H₂'
            (((if b₁ then RTy.ofNorm γ₁.toNorm else RTy.ofNorm γ₂.toNorm), a₁, a₂) ::
              (RTy.ofNorm (RTy.sum γ₁ γ₂).toNorm, s₁, s₂) :: items)
            (RTy.ofNorm γ.toNorm) r₁ r₂ ψ₁ := by
          cases b₁ with
          | true =>
            refine ih₁ ψ₁ ((hwt₁.mono he₁₀.prefix_le).extend x₁ ha₁_ty)
              ((hwt₂.mono he₂₀.prefix_le).extend x₁ ha₂_ty) hlt₁ ?_ he₁b he₂b
            intro x hx σ u₁ u₂ hΓ hu1 hu2
            by_cases hxx : x = x₁
            · subst hxx
              simp only [Ctx.lookup_extend_self, Env.lookup_extend_self,
                Option.some.injEq] at hΓ hu1 hu2
              subst hΓ; subst hu1; subst hu2; exact List.mem_cons_self
            · simp only [Ctx.lookup_extend_ne _ hxx, Env.lookup_extend_ne _ hxx] at hΓ hu1 hu2
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (hfv x (by simp [hxx, hx]) σ u₁ u₂ hΓ hu1 hu2))
          | false =>
            refine ih₂ ψ₁ ((hwt₁.mono he₁₀.prefix_le).extend x₂ ha₁_ty)
              ((hwt₂.mono he₂₀.prefix_le).extend x₂ ha₂_ty) hlt₁ ?_ he₁b he₂b
            intro x hx σ u₁ u₂ hΓ hu1 hu2
            by_cases hxx : x = x₂
            · subst hxx
              simp only [Ctx.lookup_extend_self, Env.lookup_extend_self,
                Option.some.injEq] at hΓ hu1 hu2
              subst hΓ; subst hu1; subst hu2; exact List.mem_cons_self
            · simp only [Ctx.lookup_extend_ne _ hxx, Env.lookup_extend_ne _ hxx] at hΓ hu1 hu2
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (hfv x (by simp [hxx, hx]) σ u₁ u₂ hΓ hu1 hu2))
        obtain ⟨ψ₂, h2_to, h2_inv⟩ := hwb.iso_exists
        refine ⟨⟨ψ₂.sublist (fun p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))),
          fun u hu ↦ by
            have hu0 : u < H₁₀.len := Nat.lt_of_lt_of_le hu he₁₀.prefix_le.len_le
            exact (congrFun (MultiSpanIso.sublist_toFun _ ψ₂) u).trans
              (((h2_to u hu0).trans (congrFun h1_to u)).trans (h0_to u hu)),
          fun v hv ↦ by
            have hv0 : v < H₂₀.len := Nat.lt_of_lt_of_le hv he₂₀.prefix_le.len_le
            exact (congrFun (MultiSpanIso.sublist_invFun _ ψ₂) v).trans
              (((h2_inv v hv0).trans (congrFun h1_inv v)).trans (h0_inv v hv))⟩, ?_, ?_⟩
        · intro u hu hu₀
          have hm := hwb.fresh₁ u hu (Nat.lt_of_lt_of_le hu₀ he₁₀.prefix_le.len_le)
          rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqu⟩ := hm
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · exact hw₀.fresh₁ u (hsub₁ hqu) hu₀
          · exact hw₀.fresh₁ u hqu hu₀
          · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₁.normSpanGraph_prefix_eq he₁₀.prefix_le p.1 (hlt p hp).1).1] at hqu
            exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩
        · intro v hv hv₀
          have hm := hwb.fresh₂ v hv (Nat.lt_of_lt_of_le hv₀ he₂₀.prefix_le.len_le)
          rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqv⟩ := hm
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · exact hw₀.fresh₂ v (hsub₂ hqv) hv₀
          · exact hw₀.fresh₂ v hqv hv₀
          · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₂.normSpanGraph_prefix_eq he₂₀.prefix_le p.1 (hlt p hp).2).1] at hqv
            exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩
  | @constr Γ P e _ he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | constr he₁' hlt₁ =>
      cases he₂ with
      | constr he₂' hlt₂ =>
        rename_i a₁ H₁a c₁a a₂ H₂a c₂a
        have hw := ih φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
        obtain ⟨ψ, h_to, h_inv⟩ := hw.iso_exists
        have ha₁_ty : H₁a.HasType a₁ (P.applyNorm (.mu P)) := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₁ he₁'
        have ha₂_ty : H₂a.HasType a₂ (P.applyNorm (.mu P)) := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₂ he₂'
        let ψ' : MultiSpanIso H₁a H₂a ((RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items) :=
          ψ.retype rfl rfl (by simp)
        have hlta : ∀ p ∈ (RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items,
            p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hlt₁, hlt₂⟩
          · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁'.prefix_le.len_le,
              Nat.lt_of_lt_of_le (hlt p hp).2 he₂'.prefix_le.len_le⟩
        let ψ₂ := ψ'.push_constr ha₁_ty ha₂_ty hlta List.mem_cons_self
        let ψ₃ := ψ₂.sublist (items₁ := (.normMu P, H₁a.len, H₂a.len) :: items) (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
        refine ⟨⟨ψ₃, ?_, ?_⟩, ?_, ?_⟩
        · intro u hu
          have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu he₁'.prefix_le.len_le
          have hstep := ψ'.push_constr_toFun_of_lt ha₁_ty ha₂_ty hlta List.mem_cons_self hua
          simpa [ψ₃, ψ₂, ψ', hstep] using h_to u hu
        · intro v hv
          have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv he₂'.prefix_le.len_le
          have hstep := ψ'.push_constr_invFun_of_lt ha₁_ty ha₂_ty hlta List.mem_cons_self hva
          simpa [ψ₃, ψ₂, ψ', hstep] using h_inv v hv
        · intro u hu hu₀
          rw [Heap.normSpanGraph_of_isNormal _ rfl] at hu
          simp only [Heap.fullSpanGraph_verts] at hu
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hu
          simp only [Finset.mem_insert] at hu
          have hne : u ≠ H₁a.len := by have := he₁'.prefix_le.len_le; omega
          rcases hu with rfl | h1
          · exact absurd rfl hne
          · rw [H₁a.reach_prefix_eq (H₁a.prefix_push _ _) hlt₁] at h1
            have h1' : u ∈ (H₁a.normSpanGraph
                (RTy.ofNorm (RTy.ofNorm (P.applyNorm (.mu P))).toNorm) a₁).verts := by
              rw [H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw.fresh₁ u h1' hu₀
        · intro v hv hv₀
          rw [Heap.normSpanGraph_of_isNormal _ rfl] at hv
          simp only [Heap.fullSpanGraph_verts] at hv
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hv
          simp only [Finset.mem_insert] at hv
          have hne : v ≠ H₂a.len := by have := he₂'.prefix_le.len_le; omega
          rcases hv with rfl | h1
          · exact absurd rfl hne
          · rw [H₂a.reach_prefix_eq (H₂a.prefix_push _ _) hlt₂] at h1
            have h1' : v ∈ (H₂a.normSpanGraph
                (RTy.ofNorm (RTy.ofNorm (P.applyNorm (.mu P))).toNorm) a₂).verts := by
              rw [H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw.fresh₂ v h1' hv₀
  | @constrS Γ P e _ he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | constrS he₁' hlt₁ =>
      cases he₂ with
      | constrS he₂' hlt₂ =>
        rename_i a₁ H₁a c₁a a₂ H₂a c₂a
        have hw := ih φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
        obtain ⟨ψ, h_to, h_inv⟩ := hw.iso_exists
        have ha₁_ty : H₁a.HasType a₁ (P.applyNorm (.mu P)) := by
          simpa [RTy.toNorm_toSafe, RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₁ he₁'
        have ha₂_ty : H₂a.HasType a₂ (P.applyNorm (.mu P)) := by
          simpa [RTy.toNorm_toSafe, RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₂ he₂'
        let ψ' : MultiSpanIso H₁a H₂a ((RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items) :=
          ψ.retype rfl rfl (by simp [RTy.toNorm_toSafe])
        have hlta : ∀ p ∈ (RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items,
            p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hlt₁, hlt₂⟩
          · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁'.prefix_le.len_le,
              Nat.lt_of_lt_of_le (hlt p hp).2 he₂'.prefix_le.len_le⟩
        let ψ₂ := ψ'.push_constr ha₁_ty ha₂_ty hlta List.mem_cons_self
        let ψ₃ := ψ₂.sublist (items₁ := (.normMu P, H₁a.len, H₂a.len) :: items) (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
        refine ⟨⟨ψ₃, ?_, ?_⟩, ?_, ?_⟩
        · intro u hu
          have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu he₁'.prefix_le.len_le
          have hstep := ψ'.push_constr_toFun_of_lt ha₁_ty ha₂_ty hlta List.mem_cons_self hua
          simpa [ψ₃, ψ₂, ψ', hstep] using h_to u hu
        · intro v hv
          have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv he₂'.prefix_le.len_le
          have hstep := ψ'.push_constr_invFun_of_lt ha₁_ty ha₂_ty hlta List.mem_cons_self hva
          simpa [ψ₃, ψ₂, ψ', hstep] using h_inv v hv
        · intro u hu hu₀
          rw [Heap.normSpanGraph_of_isNormal _ rfl] at hu
          simp only [Heap.fullSpanGraph_verts] at hu
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hu
          simp only [Finset.mem_insert] at hu
          have hne : u ≠ H₁a.len := by have := he₁'.prefix_le.len_le; omega
          rcases hu with rfl | h1
          · exact absurd rfl hne
          · rw [H₁a.reach_prefix_eq (H₁a.prefix_push _ _) hlt₁] at h1
            have h1' : u ∈ (H₁a.normSpanGraph
                (RTy.ofNorm (RTy.ofNorm (P.applyNorm (.mu P))).toNorm) a₁).verts := by
              rw [H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw.fresh₁ u (by simpa [RTy.toNorm_toSafe] using h1') hu₀
        · intro v hv hv₀
          rw [Heap.normSpanGraph_of_isNormal _ rfl] at hv
          simp only [Heap.fullSpanGraph_verts] at hv
          rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hv
          simp only [Finset.mem_insert] at hv
          have hne : v ≠ H₂a.len := by have := he₂'.prefix_le.len_le; omega
          rcases hv with rfl | h1
          · exact absurd rfl hne
          · rw [H₂a.reach_prefix_eq (H₂a.prefix_push _ _) hlt₂] at h1
            have h1' : v ∈ (H₂a.normSpanGraph
                (RTy.ofNorm (RTy.ofNorm (P.applyNorm (.mu P))).toNorm) a₂).verts := by
              rw [H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
            exact hw.fresh₂ v (by simpa [RTy.toNorm_toSafe] using h1') hv₀
  | @destr Γ P e he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | destr he₁' hnd₁ =>
      cases he₂ with
      | destr he₂' hnd₂ =>
        rename_i p₁ c₁' p₂ c₂'
        have hw := ih φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
        obtain ⟨ψ, h_to, h_inv⟩ := hw.iso_exists
        have hp₁_ty : H₁'.HasType p₁ (.mu P) := evalDP_hasType_RS he hwt₁ he₁'
        have hp₂_ty : H₂'.HasType p₂ (.mu P) := evalDP_hasType_RS he hwt₂ he₂'
        let ψ0 : MultiSpanIso H₁' H₂' ((.normMu P, p₁, p₂) :: items) :=
          ψ.retype rfl rfl (by simp)
        let ψ' := ψ0.destr hp₁_ty hp₂_ty hnd₁ hnd₂ List.mem_cons_self
        let ψ'_sub : MultiSpanIso H₁' H₂'
            ((RTy.ofNorm (RTy.ofNorm (P.applyNorm (.mu P))).toNorm, r₁, r₂) :: items) :=
          (ψ'.sublist (items₁ := (RTy.ofNorm (P.applyNorm (.mu P)), r₁, r₂) :: items)
            (fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).retype
            rfl rfl (by simp)
        have hsub₁ : (H₁'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) r₁).verts ⊆
            (H₁'.normSpanGraph (.normMu P) p₁).verts := by
          rw [H₁'.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _),
            H₁'.normSpanGraph_of_isNormal rfl]
          have hl1 := hp₁_ty.lt_len
          rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
          exact (H₁'.fullSpanGraph_subgraph_child hl1 (by simp [hnd₁])).1
        have hsub₂ : (H₂'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) r₂).verts ⊆
            (H₂'.normSpanGraph (.normMu P) p₂).verts := by
          rw [H₂'.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _),
            H₂'.normSpanGraph_of_isNormal rfl]
          have hl2 := hp₂_ty.lt_len
          rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
          exact (H₂'.fullSpanGraph_subgraph_child hl2 (by simp [hnd₂])).1
        exact ⟨⟨ψ'_sub,
          fun u hu ↦ (congrFun (MultiSpanIso.retype_toFun _ _ _ _) u).trans
            ((congrFun (MultiSpanIso.sublist_toFun _ _) u).trans
              ((congrFun (MultiSpanIso.destr_toFun _ _ _ _ _ _) u).trans
                ((congrFun (MultiSpanIso.retype_toFun _ _ _ ψ) u).trans (h_to u hu)))),
          fun v hv ↦ (congrFun (MultiSpanIso.retype_invFun _ _ _ _) v).trans
            ((congrFun (MultiSpanIso.sublist_invFun _ _) v).trans
              ((congrFun (MultiSpanIso.destr_invFun _ _ _ _ _ _) v).trans
                ((congrFun (MultiSpanIso.retype_invFun _ _ _ ψ) v).trans (h_inv v hv))))⟩,
          fun u hu hu0 ↦ hw.fresh₁ u (hsub₁ (by simpa [RTy.toNorm_ofNorm] using hu)) hu0,
          fun v hv hv0 ↦ hw.fresh₂ v (hsub₂ (by simpa [RTy.toNorm_ofNorm] using hv)) hv0⟩
  | @destrS Γ P e he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | destrS he₁' hnd₁ =>
      cases he₂ with
      | destrS he₂' hnd₂ =>
        rename_i p₁ c₁' p₂ c₂'
        have hw := ih φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
        obtain ⟨ψ, h_to, h_inv⟩ := hw.iso_exists
        have hp₁_ty : H₁'.HasType p₁ (.mu P) := evalDP_hasType_RS he hwt₁ he₁'
        have hp₂_ty : H₂'.HasType p₂ (.mu P) := evalDP_hasType_RS he hwt₂ he₂'
        let ψ0 : MultiSpanIso H₁' H₂' ((.normMu P, p₁, p₂) :: items) :=
          ψ.retype rfl rfl (by simp)
        let ψ' := ψ0.destr hp₁_ty hp₂_ty hnd₁ hnd₂ List.mem_cons_self
        let ψ'_sub : MultiSpanIso H₁' H₂'
            ((RTy.ofNorm (RTy.ofNorm (P.applyNorm (.mu P))).toNorm, r₁, r₂) :: items) :=
          (ψ'.sublist (items₁ := (RTy.ofNorm (P.applyNorm (.mu P)), r₁, r₂) :: items)
            (fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).retype
            rfl rfl (by simp)
        have hsub₁ : (H₁'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) r₁).verts ⊆
            (H₁'.normSpanGraph (.normMu P) p₁).verts := by
          rw [H₁'.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _),
            H₁'.normSpanGraph_of_isNormal rfl]
          have hl1 := hp₁_ty.lt_len
          rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
          exact (H₁'.fullSpanGraph_subgraph_child hl1 (by simp [hnd₁])).1
        have hsub₂ : (H₂'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) r₂).verts ⊆
            (H₂'.normSpanGraph (.normMu P) p₂).verts := by
          rw [H₂'.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _),
            H₂'.normSpanGraph_of_isNormal rfl]
          have hl2 := hp₂_ty.lt_len
          rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
          exact (H₂'.fullSpanGraph_subgraph_child hl2 (by simp [hnd₂])).1
        have hres : PatchWitness H₁ H₁' H₂ H₂' items
            (RTy.ofNorm (RTy.ofNorm (P.applyNorm (.mu P))).toNorm) r₁ r₂ φ :=
          ⟨⟨ψ'_sub,
            fun u hu ↦ (congrFun (MultiSpanIso.retype_toFun _ _ _ _) u).trans
              ((congrFun (MultiSpanIso.sublist_toFun _ _) u).trans
                ((congrFun (MultiSpanIso.destr_toFun _ _ _ _ _ _) u).trans
                  ((congrFun (MultiSpanIso.retype_toFun _ _ _ ψ) u).trans (h_to u hu)))),
            fun v hv ↦ (congrFun (MultiSpanIso.retype_invFun _ _ _ _) v).trans
              ((congrFun (MultiSpanIso.sublist_invFun _ _) v).trans
                ((congrFun (MultiSpanIso.destr_invFun _ _ _ _ _ _) v).trans
                  ((congrFun (MultiSpanIso.retype_invFun _ _ _ ψ) v).trans (h_inv v hv))))⟩,
           fun u hu hu0 ↦ hw.fresh₁ u (hsub₁ (by simpa [RTy.toNorm_ofNorm] using hu)) hu0,
           fun v hv hv0 ↦ hw.fresh₂ v (hsub₂ (by simpa [RTy.toNorm_ofNorm] using hv)) hv0⟩
        simpa [RTy.toNorm_toSafe] using hres
  | @toSafe Γ e γ he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | toSafe he₁' =>
      cases he₂ with
      | toSafe he₂' =>
        simpa [RTy.toNorm_toSafe] using ih φ hwt₁ hwt₂ hlt
          (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
  | @toNorm Γ e γ _ he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | toNorm he₁' =>
      cases he₂ with
      | toNorm he₂' =>
        have htn : γ.toNormRTy.toNorm = γ.toNorm := by
          simp [RTy.toNormRTy_eq_ofNorm, RTy.toNorm_ofNorm]
        simpa [htn] using ih φ hwt₁ hwt₂ hlt
          (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
  | @prim Γ op e _ _ he ih =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    cases he₁ with
    | prim he₁' =>
      cases he₂ with
      | prim he₂' =>
        rename_i a₁ H₁a c₁a a₂ H₂a c₂a
        have hw := ih φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simpa using hx)) he₁' he₂'
        obtain ⟨ψ, h_to, h_inv⟩ := hw.iso_exists
        have ha₁_ty : H₁a.HasType a₁ op.domTy := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₁ he₁'
        have ha₂_ty : H₂a.HasType a₂ op.domTy := by
          simpa [RTy.toNorm_ofNorm] using evalDP_hasType_RS he hwt₂ he₂'
        have hunf : H₁a.unfold a₁ = H₂a.unfold a₂ := by
          let hsi := ψ.toSpanIso List.mem_cons_self
          have hG1 : H₁a.normSpanGraph (RTy.ofNorm (RTy.ofNorm op.domTy).toNorm) a₁ =
              H₁a.fullSpanGraph a₁ := H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _) a₁
          have hG2 : H₂a.normSpanGraph (RTy.ofNorm (RTy.ofNorm op.domTy).toNorm) a₂ =
              H₂a.fullSpanGraph a₂ := H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _) a₂
          have hmap : hsi.toFun a₁ = a₂ := by
            have hrt := (ψ.item_iso _ List.mem_cons_self).2.2.1
            dsimp only at hrt; rw [hG1, hG2] at hrt
            simp only [Heap.fullSpanGraph_root,
              ha₁_ty.lt_len, ha₂_ty.lt_len, ↓reduceIte,
              Option.map_some, Option.some.injEq] at hrt
            simpa [hsi] using hrt
          exact hsi.unfold_eq ha₁_ty.lt_len ha₂_ty.lt_len
            (by rw [hG1]; exact ⟨Finset.Subset.rfl, fun _ _ ↦ SpanNode.le_refl _⟩)
            (by rw [hG2]; exact ⟨Finset.Subset.rfl, fun _ _ ↦ SpanNode.le_refl _⟩) hmap
        set t := op.evalTree (H₁a.unfold a₁)
        have hlt_a : ∀ p ∈ items, p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := fun p hp ↦
          ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁'.prefix_le.len_le,
           Nat.lt_of_lt_of_le (hlt p hp).2 he₂'.prefix_le.len_le⟩
        let ψ_base := ψ.sublist (items₁ := items) (fun _ h ↦ List.mem_cons_of_mem _ h)
        obtain ⟨ψ₂, h2_to, h2_inv⟩ :=
          ψ_base.allocTree_same t (primOp_evalTree_hasType op _) hlt_a
        rw [← hunf]
        let ψ₂' : MultiSpanIso (H₁a.allocTree t).heap (H₂a.allocTree t).heap
            ((RTy.ofNorm (RTy.ofNorm op.codTy).toNorm, (H₁a.allocTree t).root,
              (H₂a.allocTree t).root) :: items) :=
          ψ₂.retype rfl rfl (by simp [RTy.toNorm_ofNorm])
        refine ⟨⟨ψ₂', fun u hu ↦ ?_, fun v hv ↦ ?_⟩, ?_, ?_⟩
        · have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu he₁'.prefix_le.len_le
          simpa [ψ₂', ψ_base, h2_to u hua] using h_to u hu
        · have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv he₂'.prefix_le.len_le
          simpa [ψ₂', ψ_base, h2_inv v hva] using h_inv v hv
        · intro u hu hu₀
          rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hu
          simp only [Heap.fullSpanGraph_verts] at hu
          have hge := (H₁a.allocTree_spec t).2.1 u hu
          have := he₁'.prefix_le.len_le; omega
        · intro v hv hv₀
          rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hv
          simp only [Heap.fullSpanGraph_verts] at hv
          have hge := (H₂a.allocTree_spec t).2.1 v hv
          have := he₂'.prefix_le.len_le; omega
  | @fold Γ P z e₀ e₁ γ _ _ h₁ ih₀ ih₁ =>
    intro H₁ H₂ H₁' H₂' θ₁ θ₂ r₁ r₂ c₁ c₂ items φ hwt₁ hwt₂ hlt hfv he₁ he₂
    obtain ⟨z', body, hlam_eq, hbody, hfn⟩ := ih₀
    injection hlam_eq with hz' hbody_eq; subst hz'; subst hbody_eq
    exact evalDP_fullSpan_iso_fold hbody h₁ hfn ih₁ φ hwt₁ hwt₂ hlt hfv he₁ he₂

end Papers.arxiv_2205_10348
