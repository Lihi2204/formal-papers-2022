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

public import Papers.arxiv_2205_10348.PatchingHelpers

/-!
# Full-Span `fold` Simulation (Appendix A.4)

This module proves `evalDP_fullSpan_iso_fold`, the `fold` inductive step of full-span `EvalDP`
simulation (used inside `toNorm` in **Lemma `l:patch`** of Danner and Royer, `arXiv:2205.10348`).
It handles arbitrary branching polynomial functors `P` and independent DAG vertex numberings across
two heaps `H₁` and `H₂` by gluing step-by-step `PatchWitness` isomorphisms over disjoint
allocation intervals.

## Main results

- `evalDP_fullSpan_iso_fold`: full-span simulation across general `EvalDP.fold` derivations.
-/

public section

namespace Papers.arxiv_2205_10348

/-- Distinct elements of a `Nodup` `EvalDPFold` execution allocate disjoint heap intervals. -/
theorem EvalDPFold.steps_disjoint {H_src H_fin : Heap} {P : PolyF} {γ : NormTy} {z : ℕ}
    {e₀ : Expr} {θ : Env} {ws : List ℕ} {memo₀ memo_fin : ℕ → ℕ}
    {w₁ w₂ : ℕ} (hw₁ : w₁ ∈ ws) (hw₂ : w₂ ∈ ws) (hne : w₁ ≠ w₂)
    {H_b1 H_a1 H_n1 H_b2 H_a2 H_n2 : Heap} {r_a1 r_w1 c_s1 r_a2 r_w2 c_s2 c1 c2 : ℕ}
    {m_b1 m_b2 : ℕ → ℕ}
    (hs1 : ∀ pre suf, ws = pre ++ w₁ :: suf →
      ∃ cp cs, EvalDPFold H_src P γ z e₀ θ pre H_src memo₀ m_b1 H_b1 cp ∧
        EvalDPFold H_src P γ z e₀ θ suf H_n1 (Function.update m_b1 w₁ r_w1) memo_fin H_fin cs)
    (hs2 : ∀ pre suf, ws = pre ++ w₂ :: suf →
      ∃ cp cs, EvalDPFold H_src P γ z e₀ θ pre H_src memo₀ m_b2 H_b2 cp ∧
        EvalDPFold H_src P γ z e₀ θ suf H_n2 (Function.update m_b2 w₂ r_w2) memo_fin H_fin cs)
    (hnd1 : H_src.nodes[w₁]? = some (.constr P c1))
    (happ1 : H_src.applyPHeap P γ m_b1 c1 H_b1 = some (H_a1, r_a1))
    (he1 : EvalDP e₀ (θ.extend z r_a1) H_a1 r_w1 H_n1 c_s1)
    (hnd2 : H_src.nodes[w₂]? = some (.constr P c2))
    (happ2 : H_src.applyPHeap P γ m_b2 c2 H_b2 = some (H_a2, r_a2))
    (he2 : EvalDP e₀ (θ.extend z r_a2) H_a2 r_w2 H_n2 c_s2) :
    H_n1.len ≤ H_b2.len ∨ H_n2.len ≤ H_b1.len := by
  obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem hw₁
  obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem hw₂
  have hjne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
  have hord : ∀ {a b : ℕ} (ha : a < ws.length) (hb : b < ws.length), a < b →
      ∀ {Hb1 Ha1 Hn1 Hb2 : Heap} {mb1 mb2 : ℕ → ℕ} {ra1 rw1 cs1 ca : ℕ},
      (∀ pre suf, ws = pre ++ ws[a] :: suf →
        ∃ cp cs, EvalDPFold H_src P γ z e₀ θ pre H_src memo₀ mb1 Hb1 cp ∧
          EvalDPFold H_src P γ z e₀ θ suf Hn1 (Function.update mb1 ws[a] rw1) memo_fin H_fin cs) →
      (∀ pre suf, ws = pre ++ ws[b] :: suf →
        ∃ cp cs, EvalDPFold H_src P γ z e₀ θ pre H_src memo₀ mb2 Hb2 cp ∧
          ∃ Hn2 rw2, EvalDPFold H_src P γ z e₀ θ suf Hn2
            (Function.update mb2 ws[b] rw2) memo_fin H_fin cs) →
      H_src.nodes[ws[a]]? = some (.constr P ca) →
      H_src.applyPHeap P γ mb1 ca Hb1 = some (Ha1, ra1) →
      EvalDP e₀ (θ.extend z ra1) Ha1 rw1 Hn1 cs1 →
      Hn1.len ≤ Hb2.len := by
    intro a b ha hb hab Hb1 Ha1 Hn1 Hb2 mb1 mb2 ra1 rw1 cs1 ca hsa hsb hnda happa hea
    have hsp_a : ws = ws.take a ++ ws[a] :: ws.drop (a + 1) := by
      conv_lhs => rw [← List.take_append_drop a ws]
      rw [List.drop_eq_getElem_cons ha]
    have hsp_b : ws = ws.take b ++ ws[b] :: ws.drop (b + 1) := by
      conv_lhs => rw [← List.take_append_drop b ws]
      rw [List.drop_eq_getElem_cons hb]
    obtain ⟨cpa, csa, hpre_a, _⟩ := hsa _ _ hsp_a
    obtain ⟨cpb, _, hpre_b, _⟩ := hsb _ _ hsp_b
    have htk : ws.take b = ws.take a ++ ws[a] :: (ws.drop (a + 1)).take (b - (a + 1)) := by
      have h1 : ws.take b = ws.take a ++ (ws.drop a).take (b - a) := by
        have := List.take_add (l := ws) (i := a) (j := b - a)
        rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at this; exact this
      rw [h1, List.drop_eq_getElem_cons ha]
      have : b - a = (b - (a + 1)) + 1 := by omega
      rw [this, List.take_succ_cons]
    rw [htk] at hpre_b
    obtain ⟨m', H', c1', c2', h1', h2', _⟩ := EvalDPFold.split_append hpre_b
    obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det_mutual.2 hpre_a h1'
    cases h2' with
    | cons hnd' happ' hst' hmid =>
      rw [hnda] at hnd'; injection hnd' with heq; injection heq with _ hceq; subst hceq
      rw [happa] at happ'; injection happ' with heq2; injection heq2 with hH' hr'
      subst hH'; subst hr'
      obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det hea hst'
      exact (EvalDP.prefix_and_root_mutual.2 hmid).1.len_le
  rcases Nat.lt_or_gt_of_ne hjne with hlt' | hgt'
  · exact Or.inl (hord hj₁ hj₂ hlt' hs1
      (fun pre suf h ↦ let ⟨cp, cs, hp, hs⟩ := hs2 pre suf h; ⟨cp, cs, hp, _, _, hs⟩)
      hnd1 happ1 he1)
  · exact Or.inr (hord hj₂ hj₁ hgt' hs2
      (fun pre suf h ↦ let ⟨cp, cs, hp, hs⟩ := hs1 pre suf h; ⟨cp, cs, hp, _, _, hs⟩)
      hnd2 happ2 he2)

/-- Every memo entry computed by a well-typed `EvalDPFold` over `recNodes P s` has type `γ.toNorm`
in the final heap. -/
theorem EvalDPFold.memo_hasType {I : PrimOp → Prop} {Γ : Ctx RTy} {P : PolyF} {z : ℕ}
    {e₀ : Expr} {γ : RTy} {H_src H_fin : Heap} {θ : Env} {s c : ℕ} {memo₀ memo_fin : ℕ → ℕ}
    (hbody : HasTypeRSExt I (Γ.extend z (P.applyRTy γ.toSafe)) e₀ (.ground γ.toSafe))
    (hwt : Env.WellTypedR H_src Γ θ) (hs_ty : H_src.HasType s (.mu P))
    (hfold : EvalDPFold H_src P γ.toNorm z e₀ θ ((H_src.recNodes P s).sort (· ≤ ·))
      H_src memo₀ memo_fin H_fin c) :
    ∀ w ∈ (H_src.recNodes P s).sort (· ≤ ·), H_fin.HasType (memo_fin w) γ.toNorm := by
  set ws := (H_src.recNodes P s).sort (· ≤ ·)
  have hnd : ws.Nodup := Finset.sort_nodup _ _
  have hst : ws.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hgen : ∀ k ≤ ws.length, ∀ w ∈ ws.take k, H_fin.HasType (memo_fin w) γ.toNorm := by
    intro k hk
    induction k with
    | zero => intro _ h; simp at h
    | succ k ihk =>
      intro w hw
      have hwk : k < ws.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hwk, List.mem_append, List.mem_singleton] at hw
      rcases hw with hprev | rfl
      · exact ihk (Nat.le_of_lt hwk) w hprev
      · set u := ws[k]'hwk
        have hu_mem : u ∈ ws := List.getElem_mem hwk
        obtain ⟨c_u, H_bef, H_arg, H_next, r_arg, r_u, c_st, memo_bef,
          hp_0b, hp_ba, hp_an, hp_nf, hnd_u, happ_u, he_u, hmu, hbef_m, _⟩ :=
          EvalDPFold.step_at_mem hfold hnd hst hu_mem
        have hu_rec : u ∈ H_src.recNodes P s := (Finset.mem_sort _).mp hu_mem
        obtain ⟨hu_ty, c_u', hnd_u', hch_u⟩ := H_src.recNodes_spec hs_ty u hu_rec
        rw [hnd_u, Option.some.injEq] at hnd_u'; injection hnd_u' with _ hce; subst hce
        have hcu_ty : H_src.HasType c_u (P.applyNorm (.mu P)) := by
          have hl := hu_ty.lt_len; have hw' := hu_ty; rw [H_src.hasType_eq hl] at hw'
          rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd_u
          rw [hnd_u] at hw'; exact hw'.2
        have hm_bef_ty : ∀ q ∈ H_src.polyIdChildren P c_u, H_bef.HasType (memo_bef q) γ.toNorm := by
          intro q hq
          obtain ⟨hqu, hq_rec⟩ := hch_u q hq
          have hq_ws : q ∈ ws := (Finset.mem_sort _).mpr hq_rec
          obtain ⟨hq_eq, hq_lt⟩ := hbef_m q hq_ws hqu
          have hq_take : q ∈ ws.take k := by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_ws
            have hjk : j < k := by
              by_contra hge
              rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt'
              · exact Nat.lt_irrefl _ hqu
              · have := List.pairwise_iff_getElem.mp hst k j hwk hj hlt'; omega
            exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
          have hq_fin := ihk (Nat.le_of_lt hwk) q hq_take
          rw [hq_eq]
          have hpre_bf : H_bef.Prefix H_fin :=
            Heap.prefix_trans (Heap.prefix_trans hp_ba hp_an) hp_nf
          exact hq_fin.of_prefix hpre_bf hq_lt
        have hr_arg_ty : H_arg.HasType r_arg (P.applyNorm γ.toNorm) := by
          obtain ⟨H', r', ha', _, hty', _, _⟩ := Heap.applyPHeap_spec hp_0b hcu_ty hm_bef_ty
          rw [happ_u, Option.some.injEq] at ha'
          injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
        have hru_ty : H_next.HasType r_u γ.toNorm := by
          have hwt_arg : Env.WellTypedR H_arg (Γ.extend z (P.applyRTy γ.toSafe))
              (θ.extend z r_arg) := by
            refine (hwt.mono (Heap.prefix_trans hp_0b hp_ba)).extend z ?_
            simpa [PolyF.toNorm_applyRTy, RTy.toNorm_toSafe] using hr_arg_ty
          simpa [RTy.toNorm_toSafe] using evalDP_hasType_RS hbody hwt_arg he_u
        rw [hmu]; exact hru_ty.mono hp_nf
  exact fun w hw ↦ hgen ws.length (le_refl _) w (by simpa using hw)

/-- Full-span `EvalDP` simulation for the `fold` construct, parameterized by inductive hypotheses
for the scrutinee `e₁` and the fold body `e₀`. -/
theorem evalDP_fullSpan_iso_fold {I : PrimOp → Prop} {Γ : Ctx RTy} {P : PolyF} {z : ℕ}
    {e₀ e₁ : Expr} {γ : RTy}
    (hbody : HasTypeRSExt I (Γ.extend z (P.applyRTy γ.toSafe)) e₀ (.ground γ.toSafe))
    (h₁ : HasTypeRSExt I Γ e₁ (.ground (.normMu P)))
    (hfn : ∀ {H₁ H₂ H₁' H₂' : Heap} {θ₁ θ₂ : Env} {a₁ a₂ r₁ r₂ c₁ c₂ : ℕ}
      {items : List (RTy × ℕ × ℕ)} (φ : MultiSpanIso H₁ H₂ items),
      Env.WellTypedR H₁ Γ θ₁ → Env.WellTypedR H₂ Γ θ₂ →
      H₁.HasType a₁ (P.applyRTy γ.toSafe).toNorm →
      H₂.HasType a₂ (P.applyRTy γ.toSafe).toNorm →
      (∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len) →
      (RTy.ofNorm (P.applyRTy γ.toSafe).toNorm, a₁, a₂) ∈ items →
      (∀ x ∈ (Expr.lam z e₀).fv, ∀ σ u₁ u₂, Γ.lookup x = some σ →
        θ₁.lookup x = some u₁ → θ₂.lookup x = some u₂ →
        (RTy.ofNorm σ.toNorm, u₁, u₂) ∈ items) →
      EvalDP e₀ (θ₁.extend z a₁) H₁ r₁ H₁' c₁ →
      EvalDP e₀ (θ₂.extend z a₂) H₂ r₂ H₂' c₂ →
      PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm γ.toSafe.toNorm) r₁ r₂ φ)
    (ih₁ : ∀ {H₁ H₂ H₁' H₂' : Heap} {θ₁ θ₂ : Env} {r₁ r₂ c₁ c₂ : ℕ}
      {items : List (RTy × ℕ × ℕ)} (φ : MultiSpanIso H₁ H₂ items),
      Env.WellTypedR H₁ Γ θ₁ → Env.WellTypedR H₂ Γ θ₂ →
      (∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len) →
      (∀ x ∈ e₁.fv, ∀ σ u₁ u₂, Γ.lookup x = some σ → θ₁.lookup x = some u₁ →
        θ₂.lookup x = some u₂ → (RTy.ofNorm σ.toNorm, u₁, u₂) ∈ items) →
      EvalDP e₁ θ₁ H₁ r₁ H₁' c₁ → EvalDP e₁ θ₂ H₂ r₂ H₂' c₂ →
      PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm (RTy.normMu P).toNorm) r₁ r₂ φ)
    {H₁ H₂ H₁' H₂' : Heap} {θ₁ θ₂ : Env} {r₁ r₂ c₁ c₂ : ℕ}
    {items : List (RTy × ℕ × ℕ)} (φ : MultiSpanIso H₁ H₂ items)
    (hwt₁ : Env.WellTypedR H₁ Γ θ₁) (hwt₂ : Env.WellTypedR H₂ Γ θ₂)
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (hfv : ∀ x ∈ (Expr.fold P γ.toNorm (.lam z e₀) e₁).fv, ∀ σ u₁ u₂, Γ.lookup x = some σ →
      θ₁.lookup x = some u₁ → θ₂.lookup x = some u₂ →
      (RTy.ofNorm σ.toNorm, u₁, u₂) ∈ items)
    (he₁ : EvalDP (.fold P γ.toNorm (.lam z e₀) e₁) θ₁ H₁ r₁ H₁' c₁)
    (he₂ : EvalDP (.fold P γ.toNorm (.lam z e₀) e₁) θ₂ H₂ r₂ H₂' c₂) :
    PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm γ.toSafe.toNorm) r₁ r₂ φ := by
  cases he₁ with
  | fold he₁a hfold₁ hr₁_rec =>
    cases he₂ with
    | fold he₂a hfold₂ hr₂_rec =>
      rename_i s₁ H₁a c₁a memo₁ c₁f s₂ H₂a c₂a memo₂ c₂f
      have hw₁ := ih₁ φ hwt₁ hwt₂ hlt (fun x hx ↦ hfv x (by simp [hx])) he₁a he₂a
      obtain ⟨ψ₁₀, h1_to0, h1_inv0⟩ := hw₁.iso_exists
      let ψ₁ : MultiSpanIso H₁a H₂a ((.normMu P, s₁, s₂) :: items) :=
        ψ₁₀.retype rfl rfl (by simp)
      have h1_to : ∀ u < H₁.len, ψ₁.toFun u = φ.toFun u := fun u hu ↦
        (congrFun (MultiSpanIso.retype_toFun _ _ _ ψ₁₀) u).trans (h1_to0 u hu)
      have h1_inv : ∀ v < H₂.len, ψ₁.invFun v = φ.invFun v := fun v hv ↦
        (congrFun (MultiSpanIso.retype_invFun _ _ _ ψ₁₀) v).trans (h1_inv0 v hv)
      have hs₁_ty : H₁a.HasType s₁ (.mu P) := evalDP_hasType_RS h₁ hwt₁ he₁a
      have hs₂_ty : H₂a.HasType s₂ (.mu P) := evalDP_hasType_RS h₁ hwt₂ he₂a
      obtain ⟨hpf₁, _, _⟩ := EvalDP.prefix_and_root_mutual.2 hfold₁
      obtain ⟨hpf₂, _, _⟩ := EvalDP.prefix_and_root_mutual.2 hfold₂
      set ws₁ := (H₁a.recNodes P s₁).sort (· ≤ ·)
      set ws₂ := (H₂a.recNodes P s₂).sort (· ≤ ·)
      have hnd₁ : ws₁.Nodup := Finset.sort_nodup _ _
      have hnd₂ : ws₂.Nodup := Finset.sort_nodup _ _
      have hst₁ : ws₁.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hst₂ : ws₂.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      let hsi := ψ₁.toSpanIso List.mem_cons_self
      have hG1 : H₁a.normSpanGraph (.normMu P) s₁ = H₁a.fullSpanGraph s₁ :=
        H₁a.normSpanGraph_of_isNormal rfl s₁
      have hG2 : H₂a.normSpanGraph (.normMu P) s₂ = H₂a.fullSpanGraph s₂ :=
        H₂a.normSpanGraph_of_isNormal rfl s₂
      have hmaps : ψ₁.toFun s₁ = s₂ := by
        have hrt := (ψ₁.item_iso _ List.mem_cons_self).2.2.1
        dsimp only at hrt; rw [hG1, hG2] at hrt
        simp only [Heap.fullSpanGraph_root,
          hs₁_ty.lt_len, hs₂_ty.lt_len, ↓reduceIte, Option.map_some, Option.some.injEq] at hrt
        exact hrt
      have hsub_s1 : (H₁a.fullSpanGraph s₁).SubgraphOf (H₁a.normSpanGraph (.normMu P) s₁) := by
        rw [hG1]; exact ⟨Finset.Subset.rfl, fun _ _ ↦ SpanNode.le_refl _⟩
      have hsub_s2 : (H₂a.fullSpanGraph s₂).SubgraphOf (H₂a.normSpanGraph (.normMu P) s₂) := by
        rw [hG2]; exact ⟨Finset.Subset.rfl, fun _ _ ↦ SpanNode.le_refl _⟩
      obtain ⟨hrec_to, hrec_inv⟩ := hsi.recNodes_map P hs₁_ty.lt_len hs₂_ty.lt_len
        hsub_s1 hsub_s2 (by simpa [hsi] using hmaps)
      simp only [hsi, MultiSpanIso.toSpanIso_toFun, MultiSpanIso.toSpanIso_invFun]
        at hrec_to hrec_inv
      have hlt₁ : ∀ p ∈ (.normMu P, s₁, s₂) :: items, p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hs₁_ty.lt_len, hs₂_ty.lt_len⟩
        · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 he₁a.prefix_le.len_le,
            Nat.lt_of_lt_of_le (hlt p hp).2 he₂a.prefix_le.len_le⟩
      have hm₁_ty : ∀ w ∈ ws₁, H₁'.HasType (memo₁ w) γ.toNorm :=
        EvalDPFold.memo_hasType hbody (hwt₁.mono he₁a.prefix_le) hs₁_ty hfold₁
      have hm₂_ty : ∀ w' ∈ ws₂, H₂'.HasType (memo₂ w') γ.toNorm :=
        EvalDPFold.memo_hasType hbody (hwt₂.mono he₂a.prefix_le) hs₂_ty hfold₂
      let doneItems (k : ℕ) : List (RTy × ℕ × ℕ) :=
        (ws₁.take k).map (fun w ↦ (RTy.ofNorm γ.toNorm, memo₁ w, memo₂ (ψ₁.toFun w))) ++
          (.normMu P, s₁, s₂) :: items
      have hloop : ∀ k ≤ ws₁.length,
          ∃ ψ : MultiSpanIso H₁' H₂' (doneItems k),
            (∀ u < H₁a.len, ψ.toFun u = ψ₁.toFun u) ∧
            (∀ v < H₂a.len, ψ.invFun v = ψ₁.invFun v) ∧
            (∀ u ∈ multiSpanVerts H₁' ((doneItems k).map fun p ↦ (p.1, p.2.1)),
              u < H₁a.len → u ∈ multiSpanVerts H₁a
                (((.normMu P, s₁, s₂) :: items).map fun p ↦ (p.1, p.2.1))) ∧
            (∀ v ∈ multiSpanVerts H₂' ((doneItems k).map fun p ↦ (p.1, p.2.2)),
              v < H₂a.len → v ∈ multiSpanVerts H₂a
                (((.normMu P, s₁, s₂) :: items).map fun p ↦ (p.1, p.2.2))) ∧
            (∀ j (hj : j < ws₁.length), k ≤ j →
              ∀ {H_b1 H_a1 H_n1 : Heap} {r_a1 r_w1 c_s1 c1 : ℕ} {m_b1 : ℕ → ℕ},
              (∀ pre suf, ws₁ = pre ++ ws₁[j] :: suf →
                ∃ cp cs, EvalDPFold H₁a P γ.toNorm z e₀ θ₁ pre H₁a (fun _ ↦ 0) m_b1 H_b1 cp ∧
                  EvalDPFold H₁a P γ.toNorm z e₀ θ₁ suf H_n1
                    (Function.update m_b1 ws₁[j] r_w1) memo₁ H₁' cs) →
              H₁a.nodes[ws₁[j]]? = some (.constr P c1) →
              H₁a.applyPHeap P γ.toNorm m_b1 c1 H_b1 = some (H_a1, r_a1) →
              EvalDP e₀ (θ₁.extend z r_a1) H_a1 r_w1 H_n1 c_s1 →
              ∀ u ∈ multiSpanVerts H₁' ((doneItems k).map fun p ↦ (p.1, p.2.1)),
                ¬ (H_b1.len ≤ u ∧ u < H_n1.len)) ∧
            (∀ j (hj : j < ws₁.length), k ≤ j →
              ∀ {H_b2 H_a2 H_n2 : Heap} {r_a2 r_w2 c_s2 c2 : ℕ} {m_b2 : ℕ → ℕ},
              (∀ pre suf, ws₂ = pre ++ ψ₁.toFun ws₁[j] :: suf →
                ∃ cp cs, EvalDPFold H₂a P γ.toNorm z e₀ θ₂ pre H₂a (fun _ ↦ 0) m_b2 H_b2 cp ∧
                  EvalDPFold H₂a P γ.toNorm z e₀ θ₂ suf H_n2
                    (Function.update m_b2 (ψ₁.toFun ws₁[j]) r_w2) memo₂ H₂' cs) →
              H₂a.nodes[ψ₁.toFun ws₁[j]]? = some (.constr P c2) →
              H₂a.applyPHeap P γ.toNorm m_b2 c2 H_b2 = some (H_a2, r_a2) →
              EvalDP e₀ (θ₂.extend z r_a2) H_a2 r_w2 H_n2 c_s2 →
              ∀ v ∈ multiSpanVerts H₂' ((doneItems k).map fun p ↦ (p.1, p.2.2)),
                ¬ (H_b2.len ≤ v ∧ v < H_n2.len)) := by
        intro k hk
        induction k with
        | zero =>
          let ψ₀ : MultiSpanIso H₁' H₂' (doneItems 0) :=
            (ψ₁.mono hpf₁ hpf₂ hlt₁).retype rfl rfl (by simp [doneItems])
          refine ⟨ψ₀, fun _ _ ↦ by simp [ψ₀], fun _ _ ↦ by simp [ψ₀], ?_, ?_, ?_, ?_⟩
          · intro u hu _
            rw [mem_multiSpanVerts_iff] at hu ⊢; obtain ⟨q, hq, hqu⟩ := hu
            simp only [doneItems, List.take_zero, List.map_nil, List.nil_append,
              List.mem_map] at hq
            obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₁a.normSpanGraph_prefix_eq hpf₁ p.1 (hlt₁ p hp).1).1] at hqu
            exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩
          · intro v hv _
            rw [mem_multiSpanVerts_iff] at hv ⊢; obtain ⟨q, hq, hqv⟩ := hv
            simp only [doneItems, List.take_zero, List.map_nil, List.nil_append,
              List.mem_map] at hq
            obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₂a.normSpanGraph_prefix_eq hpf₂ p.1 (hlt₁ p hp).2).1] at hqv
            exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩
          · intro j hj _ H_b1 _ _ _ _ _ _ _ hs1 _ _ _ u hu
            have hsp : ws₁ = ws₁.take j ++ ws₁[j] :: ws₁.drop (j + 1) := by
              conv_lhs => rw [← List.take_append_drop j ws₁]
              rw [List.drop_eq_getElem_cons hj]
            obtain ⟨_, _, hpre, _⟩ := hs1 _ _ hsp
            have hlen : H₁a.len ≤ H_b1.len := (EvalDP.prefix_and_root_mutual.2 hpre).1.len_le
            rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
            simp only [doneItems, List.take_zero, List.map_nil, List.nil_append,
              List.mem_map] at hq
            obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₁a.normSpanGraph_prefix_eq hpf₁ p.1 (hlt₁ p hp).1).1] at hqu
            have hult := H₁a.normSpanGraph_verts_lt_len p.1 (hlt₁ p hp).1 u hqu
            omega
          · intro j hj _ H_b2 _ _ _ _ _ _ _ hs2 _ _ _ v hv
            have hw'_mem : ψ₁.toFun ws₁[j] ∈ ws₂ :=
              (Finset.mem_sort _).mpr (hrec_to _ ((Finset.mem_sort _).mp (List.getElem_mem hj)))
            obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hw'_mem
            obtain ⟨_, _, hpre, _⟩ := hs2 pre suf hsp
            have hlen : H₂a.len ≤ H_b2.len := (EvalDP.prefix_and_root_mutual.2 hpre).1.len_le
            rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
            simp only [doneItems, List.take_zero, List.map_nil, List.nil_append,
              List.mem_map] at hq
            obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₂a.normSpanGraph_prefix_eq hpf₂ p.1 (hlt₁ p hp).2).1] at hqv
            have hvlt := H₂a.normSpanGraph_verts_lt_len p.1 (hlt₁ p hp).2 v hqv
            omega
        | succ k ihk =>
          have hwk : k < ws₁.length := Nat.lt_of_succ_le hk
          obtain ⟨ψ_k, hk_to, hk_inv, hk_f1, hk_f2, hk_d1, hk_d2⟩ := ihk (Nat.le_of_lt hwk)
          set w := ws₁[k]'hwk
          have hw_mem : w ∈ ws₁ := List.getElem_mem hwk
          have hw_rec : w ∈ H₁a.recNodes P s₁ := (Finset.mem_sort _).mp hw_mem
          set w' := ψ₁.toFun w
          have hw'_rec : w' ∈ H₂a.recNodes P s₂ := hrec_to w hw_rec
          have hw'_mem : w' ∈ ws₂ := (Finset.mem_sort _).mpr hw'_rec
          obtain ⟨c_w, H₁_b, H₁_a, H₁_n, r₁_a, r₁_w, c₁_s, m₁_b,
            hp₁_0b, hp₁_ba, hp₁_an, hp₁_nf, hnd₁_w, happ₁_w, he₁_w, hm₁_w, hbm₁, hsp₁_w⟩ :=
            EvalDPFold.step_at_mem hfold₁ hnd₁ hst₁ hw_mem
          obtain ⟨c_w', H₂_b, H₂_a, H₂_n, r₂_a, r₂_w, c₂_s, m₂_b,
            hp₂_0b, hp₂_ba, hp₂_an, hp₂_nf, hnd₂_w, happ₂_w, he₂_w, hm₂_w, hbm₂, hsp₂_w⟩ :=
            EvalDPFold.step_at_mem hfold₂ hnd₂ hst₂ hw'_mem
          obtain ⟨hw_ty, c_w1, hnd_w1, hch₁⟩ := H₁a.recNodes_spec hs₁_ty w hw_rec
          rw [hnd₁_w, Option.some.injEq] at hnd_w1; injection hnd_w1 with _ heqc; subst heqc
          obtain ⟨hw'_ty, c_w2, hnd_w2, hch₂⟩ := H₂a.recNodes_spec hs₂_ty w' hw'_rec
          rw [hnd₂_w, Option.some.injEq] at hnd_w2; injection hnd_w2 with _ heqc2; subst heqc2
          have hcw₁_ty : H₁a.HasType c_w (P.applyNorm (.mu P)) := by
            have hl := hw_ty.lt_len; have h' := hw_ty; rw [H₁a.hasType_eq hl] at h'
            rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd₁_w
            rw [hnd₁_w] at h'; exact h'.2
          have hcw₂_ty : H₂a.HasType c_w' (P.applyNorm (.mu P)) := by
            have hl := hw'_ty.lt_len; have h' := hw'_ty; rw [H₂a.hasType_eq hl] at h'
            rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd₂_w
            rw [hnd₂_w] at h'; exact h'.2
          have hkids_in_k : ∀ q ∈ H₁a.polyIdChildren P c_w, q ∈ ws₁.take k := by
            intro q hq
            obtain ⟨hqu, hq_rec⟩ := hch₁ q hq
            have hq_ws : q ∈ ws₁ := (Finset.mem_sort _).mpr hq_rec
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_ws
            have hjk : j < k := by
              by_contra hge
              rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt'
              · exact Nat.lt_irrefl _ hqu
              · have := List.pairwise_iff_getElem.mp hst₁ k j hwk hj hlt'; omega
            exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
          have hw_in_reach : w ∈ H₁a.reach s₁ :=
            (Finset.mem_filter.mp (H₁a.recNodes_subset_cVerts P s₁ hw_rec)).1
          have hw'_in_reach : w' ∈ H₂a.reach s₂ :=
            (Finset.mem_filter.mp (H₂a.recNodes_subset_cVerts P s₂ hw'_rec)).1
          have hcw_map : ψ₁.toFun c_w = c_w' := by
            have hml := (ψ₁.item_iso _ List.mem_cons_self).2.2.2 w (by rw [hG1]; exact hw_in_reach)
            dsimp only at hml; rw [hG1, hG2] at hml
            have hnd₂_w' : H₂a.nodes[ψ₁.toFun w]? = some (.constr P c_w') := hnd₂_w
            simp only [Heap.fullSpanGraph_label, hnd₁_w, hnd₂_w',
              VNode.toSpanNode_constr,
              SpanNode.map_constr] at hml
            injection hml
          have hq'_in_ch2 : ∀ q ∈ H₁a.polyIdChildren P c_w,
              ψ₁.toFun q ∈ H₂a.polyIdChildren P c_w' := by
            have hsub_cw1 : (H₁a.fullSpanGraph c_w).SubgraphOf
                (H₁a.normSpanGraph (.normMu P) s₁) := by
              rw [hG1]
              have hcr : c_w ∈ H₁a.reach s₁ :=
                H₁a.child_mem_reach hw_in_reach hw_ty.lt_len
                  (by rw [List.getElem?_eq_getElem hw_ty.lt_len, Option.some.injEq] at hnd₁_w
                      simp [hnd₁_w])
              exact ⟨fun u hu ↦ H₁a.reach_trans hcr hu, fun _ _ ↦ SpanNode.le_refl _⟩
            have hsub_cw2 : (H₂a.fullSpanGraph c_w').SubgraphOf
                (H₂a.normSpanGraph (.normMu P) s₂) := by
              rw [hG2]
              have hcr : c_w' ∈ H₂a.reach s₂ :=
                H₂a.child_mem_reach hw'_in_reach hw'_ty.lt_len
                  (by rw [List.getElem?_eq_getElem hw'_ty.lt_len, Option.some.injEq] at hnd₂_w
                      simp [hnd₂_w])
              exact ⟨fun v hv ↦ H₂a.reach_trans hcr hv, fun _ _ ↦ SpanNode.le_refl _⟩
            have := (hsi.polyIdChildren_map P hcw₁_ty.lt_len hcw₂_ty.lt_len
              hsub_cw1 hsub_cw2 (by simpa [hsi] using hcw_map)).1
            simpa [hsi] using this
          let kids_mem : List (RTy × ℕ × ℕ) :=
            (H₁a.polyIdChildren P c_w).toList.map
              (fun q ↦ (RTy.ofNorm γ.toNorm, memo₁ q, memo₂ (ψ₁.toFun q))) ++
            (.normMu P, s₁, s₂) :: items
          have hkids_sub : ∀ p ∈ kids_mem, p ∈ doneItems k := by
            intro p hp; simp only [kids_mem, doneItems, List.mem_append, List.mem_map] at hp ⊢
            rcases hp with ⟨q, hq, rfl⟩ | hp
            · exact Or.inl ⟨q, hkids_in_k q (Finset.mem_toList.mp hq), rfl⟩
            · exact Or.inr hp
          have hkids_lt : ∀ p ∈ kids_mem, p.2.1 < H₁_b.len ∧ p.2.2 < H₂_b.len := by
            intro p hp; simp only [kids_mem, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨q, hq, rfl⟩ | hp
            · have hq' := Finset.mem_toList.mp hq
              obtain ⟨hqw, hq_rec⟩ := hch₁ q hq'
              have hq2 := hq'_in_ch2 q hq'
              obtain ⟨hq2w, hq2_rec⟩ := hch₂ (ψ₁.toFun q) hq2
              exact ⟨(hbm₁ q ((Finset.mem_sort _).mpr hq_rec) hqw).2,
                (hbm₂ (ψ₁.toFun q) ((Finset.mem_sort _).mpr hq2_rec) hq2w).2⟩
            · exact ⟨Nat.lt_of_lt_of_le (hlt₁ p hp).1 hp₁_0b.len_le,
                Nat.lt_of_lt_of_le (hlt₁ p hp).2 hp₂_0b.len_le⟩
          have hp₁_bf : H₁_b.Prefix H₁' :=
            Heap.prefix_trans (Heap.prefix_trans hp₁_ba hp₁_an) hp₁_nf
          have hp₂_bf : H₂_b.Prefix H₂' :=
            Heap.prefix_trans (Heap.prefix_trans hp₂_ba hp₂_an) hp₂_nf
          let ψ_bef0 : MultiSpanIso H₁_b H₂_b kids_mem :=
            (ψ_k.sublist hkids_sub).restrict hp₁_bf hp₂_bf hkids_lt
          let ψ_cw : MultiSpanIso H₁_b H₂_b
              ((RTy.ofNorm (P.applyNorm (.mu P)), c_w, c_w') :: kids_mem) := by
            have hcw1_sub : (H₁_b.fullSpanGraph c_w).SubgraphOf
                (H₁_b.normSpanGraph (.normMu P) s₁) := by
              rw [H₁_b.normSpanGraph_of_isNormal rfl]
              have hcr : c_w ∈ H₁_b.reach s₁ := by
                rw [H₁a.reach_prefix_eq hp₁_0b hs₁_ty.lt_len]
                exact H₁a.child_mem_reach hw_in_reach hw_ty.lt_len
                  (by rw [List.getElem?_eq_getElem hw_ty.lt_len, Option.some.injEq] at hnd₁_w
                      simp [hnd₁_w])
              exact ⟨fun u hu ↦ H₁_b.reach_trans hcr hu, fun _ _ ↦ SpanNode.le_refl _⟩
            have hcw2_sub : (H₂_b.fullSpanGraph c_w').SubgraphOf
                (H₂_b.normSpanGraph (.normMu P) s₂) := by
              rw [H₂_b.normSpanGraph_of_isNormal rfl]
              have hcr : c_w' ∈ H₂_b.reach s₂ := by
                rw [H₂a.reach_prefix_eq hp₂_0b hs₂_ty.lt_len]
                exact H₂a.child_mem_reach hw'_in_reach hw'_ty.lt_len
                  (by rw [List.getElem?_eq_getElem hw'_ty.lt_len, Option.some.injEq] at hnd₂_w
                      simp [hnd₂_w])
              exact ⟨fun v hv ↦ H₂_b.reach_trans hcr hv, fun _ _ ↦ SpanNode.le_refl _⟩
            have hs_in : (.normMu P, s₁, s₂) ∈ kids_mem :=
              List.mem_append_right _ List.mem_cons_self
            let hsi_b := ψ_bef0.toSpanIso hs_in
            have hcw_map_b : hsi_b.toFun c_w = c_w' := by
              have h1 : hsi_b.toFun c_w = ψ_k.toFun c_w := by simp [hsi_b, ψ_bef0]
              rw [h1, hk_to c_w hcw₁_ty.lt_len, hcw_map]
            obtain ⟨hm1, hm2, hlb⟩ := hsi_b.sub_fullSpanGraph
              (Nat.lt_of_lt_of_le hcw₁_ty.lt_len hp₁_0b.len_le)
              (Nat.lt_of_lt_of_le hcw₂_ty.lt_len hp₂_0b.len_le)
              hcw1_sub hcw2_sub hcw_map_b
            simp only [hsi_b, MultiSpanIso.toSpanIso_toFun, MultiSpanIso.toSpanIso_invFun]
              at hm1 hm2 hlb hcw_map_b
            have hGc1 : H₁_b.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) c_w =
                H₁_b.fullSpanGraph c_w :=
              H₁_b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _) c_w
            have hGc2 : H₂_b.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) c_w' =
                H₂_b.fullSpanGraph c_w' :=
              H₂_b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _) c_w'
            exact ⟨ψ_bef0.toFun, ψ_bef0.invFun,
              fun u hu ↦ by
                rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
                simp only [List.map_cons, List.mem_cons] at hq
                rcases hq with rfl | hq
                · rw [hGc1] at hqu
                  exact ψ_bef0.left_inv u (mem_multiSpanVerts_iff.mpr
                    ⟨_, List.mem_map.mpr ⟨_, hs_in, rfl⟩, hcw1_sub.1 hqu⟩)
                · exact ψ_bef0.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩),
              fun v hv ↦ by
                rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
                simp only [List.map_cons, List.mem_cons] at hq
                rcases hq with rfl | hq
                · rw [hGc2] at hqv
                  exact ψ_bef0.right_inv v (mem_multiSpanVerts_iff.mpr
                    ⟨_, List.mem_map.mpr ⟨_, hs_in, rfl⟩, hcw2_sub.1 hqv⟩)
                · exact ψ_bef0.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩),
              fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp
                · rw [hGc1, hGc2]
                  exact ⟨hm1, hm2, by
                    simp [Nat.lt_of_lt_of_le hcw₁_ty.lt_len hp₁_0b.len_le,
                      Nat.lt_of_lt_of_le hcw₂_ty.lt_len hp₂_0b.len_le, hcw_map_b], hlb⟩
                · exact ψ_bef0.item_iso p hp⟩
          have hcw_to : ψ_cw.toFun = ψ_k.toFun := by
            change ψ_bef0.toFun = ψ_k.toFun; simp [ψ_bef0]
          have hcw_inv : ψ_cw.invFun = ψ_k.invFun := by
            change ψ_bef0.invFun = ψ_k.invFun; simp [ψ_bef0]
          have hhapp₁_fin : H₁a.applyPHeap P γ.toNorm memo₁ c_w H₁_b = some (H₁_a, r₁_a) := by
            rw [← happ₁_w]
            exact applyPHeap_memo_congr hcw₁_ty.lt_len (fun q hq ↦ by
              obtain ⟨hqw, hq_rec⟩ := hch₁ q hq
              exact (hbm₁ q ((Finset.mem_sort _).mpr hq_rec) hqw).1.symm)
          have hhapp₂_fin : H₂a.applyPHeap P γ.toNorm memo₂ c_w' H₂_b = some (H₂_a, r₂_a) := by
            rw [← happ₂_w]
            exact applyPHeap_memo_congr hcw₂_ty.lt_len (fun q hq ↦ by
              obtain ⟨hqw, hq_rec⟩ := hch₂ q hq
              exact (hbm₂ q ((Finset.mem_sort _).mpr hq_rec) hqw).1.symm)
          have hkids_cw_lt : ∀ p ∈ (RTy.ofNorm (P.applyNorm (.mu P)), c_w, c_w') :: kids_mem,
              p.2.1 < H₁_b.len ∧ p.2.2 < H₂_b.len := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨Nat.lt_of_lt_of_le hcw₁_ty.lt_len hp₁_0b.len_le,
                Nat.lt_of_lt_of_le hcw₂_ty.lt_len hp₂_0b.len_le⟩
            · exact hkids_lt p hp
          have hm₁_b_ty : ∀ q ∈ H₁a.polyIdChildren P c_w, H₁_b.HasType (memo₁ q) γ.toNorm := by
            intro q hq
            obtain ⟨hqw, hq_rec⟩ := hch₁ q hq
            have hq_ws : q ∈ ws₁ := (Finset.mem_sort _).mpr hq_rec
            exact (hm₁_ty q hq_ws).of_prefix hp₁_bf (hbm₁ q hq_ws hqw).2
          have hm₂_b_ty : ∀ q ∈ H₂a.polyIdChildren P c_w', H₂_b.HasType (memo₂ q) γ.toNorm := by
            intro q hq
            obtain ⟨hqw, hq_rec⟩ := hch₂ q hq
            have hq_ws : q ∈ ws₂ := (Finset.mem_sort _).mpr hq_rec
            exact (hm₂_ty q hq_ws).of_prefix hp₂_bf (hbm₂ q hq_ws hqw).2
          have hw_arg := ψ_cw.applyPHeap_pair hp₁_0b hp₂_0b hcw₁_ty hcw₂_ty List.mem_cons_self
            (fun q hq ↦ by
              have hq_lt : q < H₁a.len :=
                H₁a.reach_lt_len hcw₁_ty.lt_len
                  (H₁a.polyIdChildren_subset_reach P hcw₁_ty.lt_len hq)
              rw [hcw_to, hk_to q hq_lt]
              exact List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)))
            hkids_cw_lt hm₁_b_ty hm₂_b_ty hhapp₁_fin hhapp₂_fin
          obtain ⟨ψ_arg, harg_to, harg_inv⟩ := hw_arg.iso_exists
          have hr₁a_ty : H₁_a.HasType r₁_a (P.applyNorm γ.toNorm) := by
            obtain ⟨H', r', ha', _, hty', _, _⟩ := Heap.applyPHeap_spec hp₁_0b hcw₁_ty hm₁_b_ty
            rw [hhapp₁_fin, Option.some.injEq] at ha'
            injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
          have hr₂a_ty : H₂_a.HasType r₂_a (P.applyNorm γ.toNorm) := by
            obtain ⟨H', r', ha', _, hty', _, _⟩ := Heap.applyPHeap_spec hp₂_0b hcw₂_ty hm₂_b_ty
            rw [hhapp₂_fin, Option.some.injEq] at ha'
            injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
          have hlt_arg : ∀ p ∈ (RTy.ofNorm (P.applyNorm γ.toNorm), r₁_a, r₂_a) ::
              (RTy.ofNorm (P.applyNorm (.mu P)), c_w, c_w') :: kids_mem,
              p.2.1 < H₁_a.len ∧ p.2.2 < H₂_a.len := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨hr₁a_ty.lt_len, hr₂a_ty.lt_len⟩
            · exact ⟨Nat.lt_of_lt_of_le (hkids_cw_lt p hp).1 hp₁_ba.len_le,
                Nat.lt_of_lt_of_le (hkids_cw_lt p hp).2 hp₂_ba.len_le⟩
          have hwf := hfn ψ_arg
            ((hwt₁.mono he₁a.prefix_le).mono (Heap.prefix_trans hp₁_0b hp₁_ba))
            ((hwt₂.mono he₂a.prefix_le).mono (Heap.prefix_trans hp₂_0b hp₂_ba))
            (by simpa [PolyF.toNorm_applyRTy, RTy.toNorm_toSafe] using hr₁a_ty)
            (by simpa [PolyF.toNorm_applyRTy, RTy.toNorm_toSafe] using hr₂a_ty)
            hlt_arg
            (by simp [PolyF.toNorm_applyRTy, RTy.toNorm_toSafe])
            (fun x hx σ u₁ u₂ hΓ hu1 hu2 ↦
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (hfv x (Finset.mem_union_left _ hx) σ u₁ u₂ hΓ hu1 hu2)))))
            he₁_w he₂_w
          obtain ⟨ψ_st, hst_to, hst_inv⟩ := hwf.iso_exists
          let ψ_st' : MultiSpanIso H₁_n H₂_n
              ((RTy.ofNorm γ.toNorm, r₁_w, r₂_w) ::
                (RTy.ofNorm (P.applyNorm γ.toNorm), r₁_a, r₂_a) ::
                (RTy.ofNorm (P.applyNorm (.mu P)), c_w, c_w') :: kids_mem) :=
            ψ_st.retype rfl rfl (by simp [RTy.toNorm_toSafe])
          have hr₁w_lt : r₁_w < H₁_n.len := he₁_w.root_lt
          have hr₂w_lt : r₂_w < H₂_n.len := he₂_w.root_lt
          have hdisj1_k := hk_d1 k hwk (le_refl k) hsp₁_w hnd₁_w happ₁_w he₁_w
          have hdisj2_k := hk_d2 k hwk (le_refl k) hsp₂_w hnd₂_w happ₂_w he₂_w
          obtain ⟨ψ_glued, hgl_b1, hgl_b2, _, _⟩ :=
            ψ_k.glue_disjoint hp₁_nf hp₂_nf hr₁w_lt hr₂w_lt hdisj1_k hdisj2_k ψ_st'
              (fun u hu ↦ by
                simp [ψ_st', hst_to u (Nat.lt_of_lt_of_le hu hp₁_ba.len_le),
                  harg_to u hu, hcw_to])
              (fun v hv ↦ by
                simp [ψ_st', hst_inv v (Nat.lt_of_lt_of_le hv hp₂_ba.len_le),
                  harg_inv v hv, hcw_inv])
          have hdone_eq : ∀ p ∈ doneItems (k + 1),
              p ∈ (RTy.ofNorm γ.toNorm, r₁_w, r₂_w) :: doneItems k := by
            intro p hp
            simp only [doneItems, List.take_succ_eq_append_getElem hwk, List.map_append,
              List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hp ⊢
            rcases hp with (hprev | rfl) | hbase
            · exact Or.inr (Or.inl hprev)
            · exact Or.inl (by simp [hm₁_w, hm₂_w, w, w'])
            · exact Or.inr (Or.inr hbase)
          let ψ_next := ψ_glued.sublist hdone_eq
          have hfresh_rw1 : ∀ u ∈ (H₁'.normSpanGraph (RTy.ofNorm γ.toNorm) r₁_w).verts,
              u < H₁_b.len →
              u ∈ multiSpanVerts H₁' ((doneItems k).map fun p ↦ (p.1, p.2.1)) := by
            intro u hu hub
            rw [(H₁_n.normSpanGraph_prefix_eq hp₁_nf _ hr₁w_lt).1] at hu
            have hm := hwf.fresh₁ u (by simpa [RTy.toNorm_toSafe] using hu)
              (Nat.lt_of_lt_of_le hub hp₁_ba.len_le)
            rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqu⟩ := hm
            rw [List.map_cons, List.mem_cons] at hq
            have hkids_to_dk : ∀ z ∈ multiSpanVerts H₁_b
                (((RTy.ofNorm (P.applyNorm (.mu P)), c_w, c_w') :: kids_mem).map
                  fun p ↦ (p.1, p.2.1)),
                z ∈ multiSpanVerts H₁' ((doneItems k).map fun p ↦ (p.1, p.2.1)) := by
              intro z hz
              rw [mem_multiSpanVerts_iff] at hz ⊢; obtain ⟨q', hq', hqz⟩ := hz
              rw [List.map_cons, List.mem_cons] at hq'
              rcases hq' with rfl | hq'
              · rw [H₁_b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)] at hqz
                have hcr : c_w ∈ H₁_b.reach s₁ := by
                  rw [H₁a.reach_prefix_eq hp₁_0b hs₁_ty.lt_len]
                  exact H₁a.child_mem_reach hw_in_reach hw_ty.lt_len
                    (by rw [List.getElem?_eq_getElem hw_ty.lt_len, Option.some.injEq] at hnd₁_w
                        simp [hnd₁_w])
                have hz_s : z ∈ (H₁'.normSpanGraph (.normMu P) s₁).verts := by
                  rw [H₁'.normSpanGraph_of_isNormal rfl]
                  simp only [Heap.fullSpanGraph_verts]
                  rw [H₁_b.reach_prefix_eq hp₁_bf
                    (Nat.lt_of_lt_of_le hs₁_ty.lt_len hp₁_0b.len_le)]
                  exact H₁_b.reach_trans hcr hqz
                exact ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩,
                  hz_s⟩
              · simp only [List.mem_map] at hq'; obtain ⟨p, hp, rfl⟩ := hq'
                rw [← (H₁_b.normSpanGraph_prefix_eq hp₁_bf p.1 (hkids_lt p hp).1).1] at hqz
                exact ⟨_, List.mem_map.mpr ⟨p, hkids_sub p hp, rfl⟩, hqz⟩
            rcases hq with rfl | hq
            · exact hkids_to_dk u (hw_arg.fresh₁ u hqu hub)
            · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
              rw [(H₁_b.normSpanGraph_prefix_eq hp₁_ba p.1 (hkids_cw_lt p hp).1).1] at hqu
              exact hkids_to_dk u (mem_multiSpanVerts_iff.mpr
                ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩)
          have hfresh_rw2 : ∀ v ∈ (H₂'.normSpanGraph (RTy.ofNorm γ.toNorm) r₂_w).verts,
              v < H₂_b.len →
              v ∈ multiSpanVerts H₂' ((doneItems k).map fun p ↦ (p.1, p.2.2)) := by
            intro v hv hvb
            rw [(H₂_n.normSpanGraph_prefix_eq hp₂_nf _ hr₂w_lt).1] at hv
            have hm := hwf.fresh₂ v (by simpa [RTy.toNorm_toSafe] using hv)
              (Nat.lt_of_lt_of_le hvb hp₂_ba.len_le)
            rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqv⟩ := hm
            rw [List.map_cons, List.mem_cons] at hq
            have hkids_to_dk : ∀ z ∈ multiSpanVerts H₂_b
                (((RTy.ofNorm (P.applyNorm (.mu P)), c_w, c_w') :: kids_mem).map
                  fun p ↦ (p.1, p.2.2)),
                z ∈ multiSpanVerts H₂' ((doneItems k).map fun p ↦ (p.1, p.2.2)) := by
              intro z hz
              rw [mem_multiSpanVerts_iff] at hz ⊢; obtain ⟨q', hq', hqz⟩ := hz
              rw [List.map_cons, List.mem_cons] at hq'
              rcases hq' with rfl | hq'
              · rw [H₂_b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)] at hqz
                have hcr : c_w' ∈ H₂_b.reach s₂ := by
                  rw [H₂a.reach_prefix_eq hp₂_0b hs₂_ty.lt_len]
                  exact H₂a.child_mem_reach hw'_in_reach hw'_ty.lt_len
                    (by rw [List.getElem?_eq_getElem hw'_ty.lt_len, Option.some.injEq] at hnd₂_w
                        simp [hnd₂_w])
                have hz_s : z ∈ (H₂'.normSpanGraph (.normMu P) s₂).verts := by
                  rw [H₂'.normSpanGraph_of_isNormal rfl]
                  simp only [Heap.fullSpanGraph_verts]
                  rw [H₂_b.reach_prefix_eq hp₂_bf
                    (Nat.lt_of_lt_of_le hs₂_ty.lt_len hp₂_0b.len_le)]
                  exact H₂_b.reach_trans hcr hqz
                exact ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩,
                  hz_s⟩
              · simp only [List.mem_map] at hq'; obtain ⟨p, hp, rfl⟩ := hq'
                rw [← (H₂_b.normSpanGraph_prefix_eq hp₂_bf p.1 (hkids_lt p hp).2).1] at hqz
                exact ⟨_, List.mem_map.mpr ⟨p, hkids_sub p hp, rfl⟩, hqz⟩
            rcases hq with rfl | hq
            · exact hkids_to_dk v (hw_arg.fresh₂ v hqv hvb)
            · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
              rw [(H₂_b.normSpanGraph_prefix_eq hp₂_ba p.1 (hkids_cw_lt p hp).2).1] at hqv
              exact hkids_to_dk v (mem_multiSpanVerts_iff.mpr
                ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩)
          refine ⟨ψ_next,
            fun u hu ↦ by
              simpa [ψ_next] using
                (hgl_b1 u (Nat.lt_of_lt_of_le hu hp₁_0b.len_le)).trans (hk_to u hu),
            fun v hv ↦ by
              simpa [ψ_next] using
                (hgl_b2 v (Nat.lt_of_lt_of_le hv hp₂_0b.len_le)).trans (hk_inv v hv),
            ?_, ?_, ?_, ?_⟩
          · intro u hu hua
            rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
            simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rcases List.mem_cons.mp (hdone_eq p hp) with rfl | hp'
            · exact hk_f1 u (hfresh_rw1 u hqu (Nat.lt_of_lt_of_le hua hp₁_0b.len_le)) hua
            · exact hk_f1 u (mem_multiSpanVerts_iff.mpr
                ⟨_, List.mem_map.mpr ⟨p, hp', rfl⟩, hqu⟩) hua
          · intro v hv hva
            rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
            simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rcases List.mem_cons.mp (hdone_eq p hp) with rfl | hp'
            · exact hk_f2 v (hfresh_rw2 v hqv (Nat.lt_of_lt_of_le hva hp₂_0b.len_le)) hva
            · exact hk_f2 v (mem_multiSpanVerts_iff.mpr
                ⟨_, List.mem_map.mpr ⟨p, hp', rfl⟩, hqv⟩) hva
          · intro j hj hjk H_b1 H_a1 H_n1 r_a1 r_w1 c_s1 c1 m_b1 hs1 hnd1 happ1 he1 u hu
            rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
            simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rcases List.mem_cons.mp (hdone_eq p hp) with rfl | hp'
            · have hne_kj : k ≠ j := by omega
              have hne_w : w ≠ ws₁[j] := fun heq ↦
                hne_kj ((List.Nodup.getElem_inj_iff hnd₁).mp heq)
              have hd := EvalDPFold.steps_disjoint hw_mem (List.getElem_mem hj) hne_w
                hsp₁_w hs1 hnd₁_w happ₁_w he₁_w hnd1 happ1 he1
              have hu_lt_n : u < H₁_n.len := by
                rw [(H₁_n.normSpanGraph_prefix_eq hp₁_nf _ hr₁w_lt).1] at hqu
                exact H₁_n.normSpanGraph_verts_lt_len _ hr₁w_lt u hqu
              by_cases hub : u < H₁_b.len
              · exact hk_d1 j hj (Nat.le_of_succ_le hjk) hs1 hnd1 happ1 he1 u
                  (hfresh_rw1 u hqu hub)
              · rcases hd with hle | hle <;> omega
            · exact hk_d1 j hj (Nat.le_of_succ_le hjk) hs1 hnd1 happ1 he1 u
                (mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp', rfl⟩, hqu⟩)
          · intro j hj hjk H_b2 H_a2 H_n2 r_a2 r_w2 c_s2 c2 m_b2 hs2 hnd2 happ2 he2 v hv
            rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
            simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rcases List.mem_cons.mp (hdone_eq p hp) with rfl | hp'
            · have hne_kj : k ≠ j := by omega
              have hne_w : w ≠ ws₁[j] := fun heq ↦
                hne_kj ((List.Nodup.getElem_inj_iff hnd₁).mp heq)
              have hne_w' : w' ≠ ψ₁.toFun ws₁[j] := by
                intro heq
                have hw1_in : w ∈ (H₁a.normSpanGraph (.normMu P) s₁).verts := by
                  rw [hG1]; exact hw_in_reach
                have hw2_in : ws₁[j] ∈ (H₁a.normSpanGraph (.normMu P) s₁).verts := by
                  rw [hG1]
                  exact (Finset.mem_filter.mp (H₁a.recNodes_subset_cVerts P s₁
                    ((Finset.mem_sort _).mp (List.getElem_mem hj)))).1
                have h1 := ψ₁.left_inv w (mem_multiSpanVerts_iff.mpr
                  ⟨_, List.mem_cons_self, hw1_in⟩)
                have h2 := ψ₁.left_inv ws₁[j] (mem_multiSpanVerts_iff.mpr
                  ⟨_, List.mem_cons_self, hw2_in⟩)
                exact hne_w (by rw [← h1, ← h2]; exact congrArg ψ₁.invFun heq)
              have hwj'_mem : ψ₁.toFun ws₁[j] ∈ ws₂ :=
                (Finset.mem_sort _).mpr (hrec_to _ ((Finset.mem_sort _).mp (List.getElem_mem hj)))
              have hd := EvalDPFold.steps_disjoint hw'_mem hwj'_mem hne_w'
                hsp₂_w hs2 hnd₂_w happ₂_w he₂_w hnd2 happ2 he2
              have hv_lt_n : v < H₂_n.len := by
                rw [(H₂_n.normSpanGraph_prefix_eq hp₂_nf _ hr₂w_lt).1] at hqv
                exact H₂_n.normSpanGraph_verts_lt_len _ hr₂w_lt v hqv
              by_cases hvb : v < H₂_b.len
              · exact hk_d2 j hj (Nat.le_of_succ_le hjk) hs2 hnd2 happ2 he2 v
                  (hfresh_rw2 v hqv hvb)
              · rcases hd with hle | hle <;> omega
            · exact hk_d2 j hj (Nat.le_of_succ_le hjk) hs2 hnd2 happ2 he2 v
                (mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp', rfl⟩, hqv⟩)
      obtain ⟨ψ_fin, hfin_to, hfin_inv, hfin_f1, hfin_f2, _, _⟩ := hloop ws₁.length (le_refl _)
      have hs1_in_ws : s₁ ∈ ws₁ := (Finset.mem_sort _).mpr hr₁_rec
      have hres_in : (RTy.ofNorm γ.toNorm, memo₁ s₁, memo₂ s₂) ∈ doneItems ws₁.length := by
        simp only [doneItems, List.take_length, List.mem_append, List.mem_map]
        exact Or.inl ⟨s₁, hs1_in_ws, by simp [hmaps]⟩
      have hsub_fin : ∀ p ∈ (RTy.ofNorm γ.toNorm, memo₁ s₁, memo₂ s₂) :: items,
          p ∈ doneItems ws₁.length := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hres_in
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      have hres : PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm γ.toNorm)
          (memo₁ s₁) (memo₂ s₂) φ := by
        refine ⟨⟨ψ_fin.sublist hsub_fin,
          fun u hu ↦ by
            have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu he₁a.prefix_le.len_le
            simpa using (hfin_to u hua).trans (h1_to u hu),
          fun v hv ↦ by
            have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv he₂a.prefix_le.len_le
            simpa using (hfin_inv v hva).trans (h1_inv v hv)⟩, ?_, ?_⟩
        · intro u hu hu₀
          have hm := hfin_f1 u (mem_multiSpanVerts_iff.mpr
            ⟨_, List.mem_map.mpr ⟨_, hres_in, rfl⟩, hu⟩)
            (Nat.lt_of_lt_of_le hu₀ he₁a.prefix_le.len_le)
          rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqu⟩ := hm
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hw₁.fresh₁ u hqu hu₀
          · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₁.normSpanGraph_prefix_eq he₁a.prefix_le p.1 (hlt p hp).1).1] at hqu
            exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩
        · intro v hv hv₀
          have hm := hfin_f2 v (mem_multiSpanVerts_iff.mpr
            ⟨_, List.mem_map.mpr ⟨_, hres_in, rfl⟩, hv⟩)
            (Nat.lt_of_lt_of_le hv₀ he₂a.prefix_le.len_le)
          rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqv⟩ := hm
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hw₁.fresh₂ v hqv hv₀
          · simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
            rw [(H₂.normSpanGraph_prefix_eq he₂a.prefix_le p.1 (hlt p hp).2).1] at hqv
            exact mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩
      simpa [RTy.toNorm_toSafe] using hres

end Papers.arxiv_2205_10348
