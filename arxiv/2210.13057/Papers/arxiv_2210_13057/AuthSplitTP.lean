module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.AuthCore
public import Papers.arxiv_2210_13057.TriviallyPerfect

import Mathlib.Tactic.Ring

/-!
# Appendix (Part 1): Authenticating Split and Trivially Perfect YES-Certificates

This module formalizes the first and third Appendix authentication propositions of
Meyer–Tran–Tsakalidis (`arXiv:2210.13057`, `main.tex:592-600,613-618`)
together with the shared `emAuthExtendToRank` primitive used for authenticating partial vertex
orderings `β = (u_0, ..., u_{k-1})` in `Authentication.lean`:

- **`prop_auth_split`** (`prop:auth-split`): `emAuthSplit` authenticates any split-partition
  indicator array `[(π r, isK (π r), 0, 0)]` (including `splitCertArray W n σ k` directly) against
  `AdjRowRep W B G` in `≤ 25 * sortIO M B (n + 1 + 2 * m)` I/Os, returning
  `true ↔ G.IsSplitPartition K I` (and hence `→ G.IsSplit`).
- **`prop_auth_triviallyperfect`**: `emAuthTriviallyPerfect` authenticates any vertex ordering
  `[(γ r, ...)]` (including `ucoCertArray W n γ`) against `AdjRowRep W B G` in
  `≤ 45 * sortIO M B (n + 1 + 2 * m)` I/Os, returning `true ↔ IsUCO G γ` (and hence
  `→ IsTriviallyPerfect G`).
- `emAuthExtendToRank` (`emAuthExtendToRank_run`): extends any `k`-element injective vertex sequence
  `β : Fin k ↪ Fin n` (reading vertex IDs from `f0` or `f1`) to `rankArray W σ` for a canonical
  bijection `σ : Fin n ≃ Fin n` agreeing with `β` on `[0, k)`, in `≤ 12 * sortIO M B n` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Shared scratch-slot helper and `EMProg` composition combinator -/

/-- Packed input `(n, 2m, ptrG, edgeG, certBase, scrBase)` for Appendix authenticators. -/
abbrev AuthIn (W : ℕ) := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W

/-- Scratch slot `idx` (`0 ≤ idx ≤ 7`, stride `2 * numBlocks B (n + 1 + 2m)`) inside `scrBase`. -/
@[expose]
def authSlot {W : ℕ} [NeZero W] (B : ℕ) (nF twoMF scrBase : Fin W) (idx : ℕ) : Fin W :=
  finOfNat W (scrBase.val + idx * (2 * numBlocks B (nF.val + 1 + twoMF.val)))

theorem run_pure_first_map_auth {W M B : ℕ} [NeZero W] {α β γ δ ε : Type}
    [BoundedCtrl W α] [BoundedCtrl W γ] [BoundedCtrl W δ]
    {p : EMProg W M B β γ} {f : α → δ × β} {g : δ × γ → ε}
    {a : α} {c : γ} {cfg cfg' : EMConfig W (M / B)} {io : ℕ}
    (hwf : cfg.WellFormed B) (hp : p.Run (f a).2 cfg c cfg' io) :
    ((EMProg.pure f).comp (p.first δ) |>.comp (EMProg.pure g)).Run
      a cfg (g ((f a).1, c)) cfg' io := by
  have h1 := EMProg.run_comp (io₁ := 0) (io₂ := io) hwf (EMProg.run_pure f a cfg)
    (EMProg.run_first δ hp)
  simpa only [Nat.zero_add, Nat.add_zero] using
    EMProg.run_comp hwf h1 (EMProg.run_pure g ((f a).1, c) cfg')

/-! ### Extending a `k`-element vertex sequence `β : Fin k ↪ Fin n` to `rankArray W σ` -/

/-- Scan-map step extracting vertex IDs (from `f1` if `useF1`, else `f0`) and attaching sequential
rank `0..k-1`. -/
@[expose]
def authIdxFromStep {W : ℕ} [NeZero W] (useF1 : Bool) :
    Fin W → EMElem W → Fin W × Option (EMElem W)
  | idx, e =>
      let v := if useF1 then e.f1.val else e.f0.val
      (finOfNat W (idx.val + 1), some (mkElem W v idx.val 0 0))

theorem stepBlock_authIdxFrom {W n k : ℕ} [NeZero W] (useF1 : Bool) (hnW : n < W) (hk : k ≤ n)
    (β : Fin k ↪ Fin n) (g0 g1 g2 g3 : Fin k → ℕ)
    (hv : ∀ r : Fin k, (if useF1 then g1 r else g0 r) = (β r).val) :
    (stepBlock (authIdxFromStep (W := W) useF1) ⟨0, NeZero.pos W⟩
      ((List.finRange k).map fun r => mkElem W (g0 r) (g1 r) (g2 r) (g3 r))).2 =
      (List.finRange k).map fun r => mkElem W (β r).val r.val 0 0 := by
  have hgen : ∀ (xs : List (Fin k)) (r0 : ℕ) (hr : r0 + xs.length ≤ k)
      (hxs : ∀ j (hj : j < xs.length), (xs[j]'hj).val = r0 + j),
      (stepBlock (authIdxFromStep (W := W) useF1) ⟨r0, by omega⟩
        (xs.map fun r => mkElem W (g0 r) (g1 r) (g2 r) (g3 r))).2 =
        xs.map fun r => mkElem W (β r).val r.val 0 0 := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp [stepBlock_nil]
    | cons a tl ih =>
        intro r0 hr hxs
        simp only [List.length_cons] at hr
        have ha : a.val = r0 := by have h0 := hxs 0 (by simp); simpa using h0
        have hv_eq : (if useF1 then (mkElem W (g0 a) (g1 a) (g2 a) (g3 a)).f1.val
            else (mkElem W (g0 a) (g1 a) (g2 a) (g3 a)).f0.val) = (β a).val := by
          cases useF1 <;> simp only [Bool.false_eq_true, ↓reduceIte, mkElem_eq_mk] at hv ⊢
          · rw [hv a]; exact finOfNat_val (by omega)
          · rw [hv a]; exact finOfNat_val (by omega)
        have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
        rw [List.map_cons, stepBlock_cons]
        simp only [authIdxFromStep, hv_eq, hfn]
        rw [ih (r0 + 1) (by omega) (fun j hj => by
          have := hxs (j + 1) (by simp; omega); simp at this; omega), ← ha]
        rfl
  exact hgen (List.finRange k) 0 (by simp) (fun j hj => by simp)

/-- Two-stream step merging `[0..n-1]` with `leF0`-sorted `[(β r, r, 0, 0)]`, assigning ranks
`k..n-1` to vertices outside `Set.range β`. -/
@[expose]
def authCompleteRankStep {W : ℕ} [NeZero W] :
    Fin W → Option (EMElem W) → Option (EMElem W) → Fin W × Bool × Bool × Option (EMElem W)
  | nextK, some a, some b =>
      if a.f0 = b.f0 then
        (nextK, true, true, some (mkElem W a.f0.val b.f1.val 0 0))
      else
        (finOfNat W (nextK.val + 1), true, false, some (mkElem W a.f0.val nextK.val 0 0))
  | nextK, some a, none =>
      (finOfNat W (nextK.val + 1), true, false, some (mkElem W a.f0.val nextK.val 0 0))
  | nextK, none, some _ => (nextK, false, true, none)
  | nextK, none, none => (nextK, false, false, none)

/-- Canonical rank function extending an embedding `β : Fin k ↪ Fin n` to a bijection
`Fin n → Fin n`: `β r ↦ r`, and `v ∉ range β ↦ k + |{u < v | u ∉ range β}|`. -/
private noncomputable def extendRankFn {n k : ℕ} (hk : k ≤ n) (β : Fin k ↪ Fin n) (v : Fin n) :
    Fin n := by
  classical
  exact if h : ∃ r : Fin k, β r = v then
    ⟨(Classical.choose h).val, by omega⟩
  else
    ⟨k + (Finset.univ.filter fun u : Fin n => u < v ∧ u ∉ Set.range β).card, by
      have hsub : Finset.univ.filter (fun u : Fin n => u < v ∧ u ∉ Set.range β) ⊆
          (Finset.univ.filter fun u : Fin n => u ∉ Set.range β) \ {v} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton] at hu ⊢
        exact ⟨hu.2, ne_of_lt hu.1⟩
      have hv_mem : v ∈ Finset.univ.filter (fun u : Fin n => u ∉ Set.range β) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]; exact h
      have hcard_compl : (Finset.univ.filter fun u : Fin n => u ∉ Set.range β).card = n - k := by
        have hdisj : Disjoint (Finset.univ.image β)
            (Finset.univ.filter fun u : Fin n => u ∉ Set.range β) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hu2
          exact hu2 hu1
        have hunion : Finset.univ.image β ∪
            (Finset.univ.filter fun u : Fin n => u ∉ Set.range β) = Finset.univ := by
          ext u; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_filter, Set.mem_range, iff_true]; exact em _
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_fin, Finset.card_image_of_injective _ β.injective,
          Finset.card_fin] at hsum
        omega
      have hlt := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_mem),
        Finset.card_singleton, hcard_compl] at hlt
      have hpos : 0 < n - k := by
        rw [← hcard_compl]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
      omega⟩

private theorem extendRankFn_val_of_mem {n k : ℕ} (hk : k ≤ n) (β : Fin k ↪ Fin n)
    {v : Fin n} (r : Fin k) (hr : β r = v) :
    (extendRankFn hk β v).val = r.val := by
  classical
  unfold extendRankFn
  split_ifs with h
  · exact congrArg Fin.val (β.injective ((Classical.choose_spec h).trans hr.symm))
  · exact absurd ⟨r, hr⟩ h

private theorem extendRankFn_val_of_notMem {n k : ℕ} (hk : k ≤ n) (β : Fin k ↪ Fin n)
    {v : Fin n} (hv : ¬ ∃ r : Fin k, β r = v) :
    (extendRankFn hk β v).val =
      k + (Finset.univ.filter fun u : Fin n => u.val < v.val ∧ u ∉ Set.range β).card := by
  classical
  unfold extendRankFn
  simp only [hv, ↓reduceDIte]
  rfl

private theorem extendRankFn_injective {n k : ℕ} (hk : k ≤ n) (β : Fin k ↪ Fin n) :
    Function.Injective (extendRankFn hk β) := by
  classical
  intro u v huv
  have hval := congrArg Fin.val huv
  by_cases hu : ∃ r : Fin k, β r = u
  · obtain ⟨ru, rfl⟩ := hu
    by_cases hv : ∃ r : Fin k, β r = v
    · obtain ⟨rv, rfl⟩ := hv
      rw [extendRankFn_val_of_mem hk β ru rfl, extendRankFn_val_of_mem hk β rv rfl] at hval
      rw [Fin.ext hval]
    · rw [extendRankFn_val_of_mem hk β ru rfl, extendRankFn_val_of_notMem hk β hv] at hval
      have := ru.isLt; omega
  · by_cases hv : ∃ r : Fin k, β r = v
    · obtain ⟨rv, rfl⟩ := hv
      rw [extendRankFn_val_of_notMem hk β hu, extendRankFn_val_of_mem hk β rv rfl] at hval
      have := rv.isLt; omega
    · rw [extendRankFn_val_of_notMem hk β hu, extendRankFn_val_of_notMem hk β hv] at hval
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hss : (Finset.univ.filter fun w : Fin n => w.val < u.val ∧ w ∉ Set.range β) ⊂
            (Finset.univ.filter fun w : Fin n => w.val < v.val ∧ w ∉ Set.range β) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨lt_trans hw.1 hlt, hw.2⟩
          · have hu_in : u ∈ Finset.univ.filter
                (fun w : Fin n => w.val < v.val ∧ w ∉ Set.range β) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
              exact ⟨hlt, hu⟩
            rw [← heq] at hu_in; simp at hu_in
        have := Finset.card_lt_card hss; omega
      · have hss : (Finset.univ.filter fun w : Fin n => w.val < v.val ∧ w ∉ Set.range β) ⊂
            (Finset.univ.filter fun w : Fin n => w.val < u.val ∧ w ∉ Set.range β) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨lt_trans hw.1 hlt, hw.2⟩
          · have hv_in : v ∈ Finset.univ.filter
                (fun w : Fin n => w.val < u.val ∧ w ∉ Set.range β) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
              exact ⟨hlt, hv⟩
            rw [← heq] at hv_in; simp at hv_in
        have := Finset.card_lt_card hss; omega

/-- Canonical bijection `Fin n ≃ Fin n` extending `β : Fin k ↪ Fin n` on `[0, k)`. -/
noncomputable def extendEquiv {n k : ℕ} (hk : k ≤ n) (β : Fin k ↪ Fin n) : Fin n ≃ Fin n :=
  (Equiv.ofBijective (extendRankFn hk β)
    (Finite.injective_iff_bijective.mp (extendRankFn_injective hk β))).symm

theorem extendEquiv_apply_lt {n k : ℕ} (hk : k ≤ n) (β : Fin k ↪ Fin n) (r : Fin k) :
    extendEquiv hk β ⟨r.val, by omega⟩ = β r := by
  have hrank : extendRankFn hk β (β r) = ⟨r.val, by omega⟩ :=
    Fin.ext (extendRankFn_val_of_mem hk β r rfl)
  unfold extendEquiv
  exact (Equiv.symm_apply_eq _).mpr hrank.symm

theorem extendEquiv_symm_lt_iff {n k : ℕ} (hk : k ≤ n) (β : Fin k ↪ Fin n) (v : Fin n) :
    ((extendEquiv hk β).symm v).val < k ↔ v ∈ Set.range β := by
  change (extendRankFn hk β v).val < k ↔ v ∈ Set.range β
  by_cases h : ∃ r : Fin k, β r = v
  · obtain ⟨r, rfl⟩ := h
    rw [extendRankFn_val_of_mem hk β r rfl]
    simp [r.isLt]
  · rw [extendRankFn_val_of_notMem hk β h]
    simp only [Set.mem_range, h, iff_false]; omega

theorem runTwoStream_authCompleteRank {W n k : ℕ} [NeZero W] (hnW : n < W) (hk : k ≤ n)
    (β : Fin k ↪ Fin n) {ys : List (EMElem W)}
    (hperm : ys.Perm ((List.finRange k).map fun r => mkElem W (β r).val r.val 0 0))
    (hpw : ys.Pairwise fun a b => leF0 a b = true) :
    (runTwoStream (authCompleteRankStep (W := W)) ⟨k, by omega⟩
      ((List.finRange n).map fun v => mkElem W v.val 0 0 0) ys).2 =
      rankArray W (extendEquiv hk β) := by
  classical
  have hmem_ys : ∀ y ∈ ys, ∃ r : Fin k, y = mkElem W (β r).val r.val 0 0 := fun y hy => by
    have hm := hperm.subset hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hm
    obtain ⟨r, rfl⟩ := hm; exact ⟨r, rfl⟩
  have hnd_ys : ys.Nodup := by
    refine hperm.nodup_iff.mpr ((List.nodup_finRange k).map fun r₁ r₂ h => ?_)
    have hv := congrArg (fun e : EMElem W => e.f1.val) h
    simp only [mkElem_eq_mk, finOfNat_val (by omega : r₁.val < W),
      finOfNat_val (by omega : r₂.val < W)] at hv
    exact Fin.ext hv
  have hgen : ∀ (v0 : ℕ) (hv0 : v0 ≤ n) (zs : List (EMElem W)),
      zs.Pairwise (fun a b => leF0 a b = true) →
      zs.Nodup →
      (∀ z ∈ zs, ∃ r : Fin k, z = mkElem W (β r).val r.val 0 0 ∧ v0 ≤ (β r).val) →
      (∀ r : Fin k, v0 ≤ (β r).val → mkElem W (β r).val r.val 0 0 ∈ zs) →
      let c0 := k + (Finset.univ.filter fun u : Fin n => u.val < v0 ∧ u ∉ Set.range β).card
      ∀ (hc0 : c0 ≤ n),
      (runTwoStream (authCompleteRankStep (W := W)) ⟨c0, by omega⟩
        (((List.finRange n).drop v0).map fun v => mkElem W v.val 0 0 0) zs).2 =
        ((List.finRange n).drop v0).map fun v =>
          mkElem W v.val ((extendEquiv hk β).symm v).val 0 0 := by
    intro v0
    have hrec : ∀ d : ℕ, ∀ v0 : ℕ, n - v0 = d → ∀ (hv0 : v0 ≤ n) (zs : List (EMElem W)),
        zs.Pairwise (fun a b => leF0 a b = true) →
        zs.Nodup →
        (∀ z ∈ zs, ∃ r : Fin k, z = mkElem W (β r).val r.val 0 0 ∧ v0 ≤ (β r).val) →
        (∀ r : Fin k, v0 ≤ (β r).val → mkElem W (β r).val r.val 0 0 ∈ zs) →
        let c0 := k + (Finset.univ.filter fun u : Fin n => u.val < v0 ∧ u ∉ Set.range β).card
        ∀ (hc0 : c0 ≤ n),
        (runTwoStream (authCompleteRankStep (W := W)) ⟨c0, by omega⟩
          (((List.finRange n).drop v0).map fun v => mkElem W v.val 0 0 0) zs).2 =
          ((List.finRange n).drop v0).map fun v =>
            mkElem W v.val ((extendEquiv hk β).symm v).val 0 0 := by
      intro d
      induction d with
      | zero =>
          intro v0 hd hv0 zs _ _ hmem _ c0 hc0
          have hv0n : v0 = n := by omega
          subst hv0n
          have hzs_nil : zs = [] := by
            cases zs with
            | nil => rfl
            | cons z _ =>
                obtain ⟨r, _, hge⟩ := hmem z List.mem_cons_self
                have := (β r).isLt; omega
          rw [hzs_nil, List.drop_of_length_le (by simp), List.map_nil]
          rw [runTwoStream_nil_nil]; rfl
      | succ d ih =>
          intro v0 hd hv0 zs hpwz hndz hmemz hallz c0 hc0
          have hvlt : v0 < n := by omega
          let vf : Fin n := ⟨v0, hvlt⟩
          have hdrop : (List.finRange n).drop v0 = vf :: (List.finRange n).drop (v0 + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [vf]
          rw [hdrop, List.map_cons, List.map_cons]
          by_cases hhit : ∃ r : Fin k, β r = vf
          · obtain ⟨r₀, hr₀⟩ := hhit
            have hmem0 : mkElem W v0 r₀.val 0 0 ∈ zs := by
              have := hallz r₀ (by rw [hr₀]); rwa [hr₀] at this
            cases zs with
            | nil => simp at hmem0
            | cons b bt =>
                rw [List.pairwise_cons] at hpwz
                rw [List.nodup_cons] at hndz
                obtain ⟨rb, hbeq, hrb_ge⟩ := hmemz b List.mem_cons_self
                have hrb_le : (β rb).val ≤ v0 := by
                  rcases List.mem_cons.mp hmem0 with heq | hmt
                  · have h0 := congrArg (fun e : EMElem W => e.f0.val) (heq.trans hbeq)
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : v0 < W),
                      finOfNat_val (by omega : (β rb).val < W)] at h0
                    omega
                  · have hle := hpwz.1 _ hmt
                    simp only [hbeq, leF0_eq_true, mkElem_eq_mk,
                      finOfNat_val (by omega : (β rb).val < W),
                      finOfNat_val (by omega : v0 < W)] at hle
                    exact hle
                have hrb_eq : rb = r₀ := β.injective (Fin.ext (by
                  have h1 : (β r₀).val = v0 := congrArg Fin.val hr₀; omega))
                subst hrb_eq; subst hbeq
                have hbf0 : (mkElem W v0 0 0 0).f0 = (mkElem W (β rb).val rb.val 0 0).f0 := by
                  have h1 : (β rb).val = v0 := congrArg Fin.val hr₀
                  simp only [mkElem_eq_mk, h1]
                have hbf1 : (mkElem W (β rb).val rb.val 0 0).f1.val = rb.val :=
                  finOfNat_val (by omega)
                have haf0 : (mkElem W v0 0 0 0).f0.val = v0 := finOfNat_val (by omega)
                have hc_eq : (Finset.univ.filter fun u : Fin n => u.val < v0 + 1 ∧
                    u ∉ Set.range β) =
                    Finset.univ.filter fun u : Fin n => u.val < v0 ∧ u ∉ Set.range β := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hlt, hnr⟩
                    refine ⟨?_, hnr⟩
                    by_contra hge
                    have huv : u = vf := Fin.ext (by omega)
                    exact hnr ⟨rb, hr₀.trans huv.symm⟩
                  · rintro ⟨hlt, hnr⟩; exact ⟨by omega, hnr⟩
                have hrank_v : ((extendEquiv hk β).symm vf).val = rb.val := by
                  have h1 : extendEquiv hk β ⟨rb.val, by omega⟩ = vf :=
                    (extendEquiv_apply_lt hk β rb).trans hr₀
                  have h2 := congrArg (extendEquiv hk β).symm h1
                  rw [Equiv.symm_apply_apply] at h2; exact congrArg Fin.val h2.symm
                rw [runTwoStream_cons_cons]
                dsimp only [vf]
                simp only [authCompleteRankStep, ite_eq_left_of_eq_true _ _ (eq_true hbf0),
                  Bool.true_or, ↓reduceIte, haf0, hbf1]
                congr 1
                · rw [hrank_v]
                · have hsub := ih (v0 + 1) (by omega) (by omega) bt hpwz.2 hndz.2
                    (fun z hz => by
                      obtain ⟨rz, rfl, hge⟩ := hmemz z (List.mem_cons_of_mem _ hz)
                      refine ⟨rz, rfl, ?_⟩
                      by_contra hlt_rz
                      have hrz_eq : rz = rb := β.injective (Fin.ext (by
                        have h1 : (β rb).val = v0 := congrArg Fin.val hr₀; omega))
                      subst hrz_eq; exact hndz.1 hz)
                    (fun rz hge => by
                      have hm := hallz rz (by omega)
                      rcases List.mem_cons.mp hm with heq | hmt
                      · exfalso
                        have h0 := congrArg (fun e : EMElem W => e.f0.val) heq
                        simp only [mkElem_eq_mk,
                          finOfNat_val (by omega : (β rz).val < W),
                          finOfNat_val (by omega : (β rb).val < W)] at h0
                        have h1 : (β rb).val = v0 := congrArg Fin.val hr₀; omega
                      · exact hmt)
                    (by rw [hc_eq]; exact hc0)
                  simpa only [hc_eq] using hsub
          · have hnot_mem : ∀ z ∈ zs, (mkElem W v0 0 0 0).f0 ≠ z.f0 := fun z hz heq => by
              obtain ⟨rz, rfl, _⟩ := hmemz z hz
              have h0 := congrArg Fin.val heq
              simp only [mkElem_eq_mk,
                finOfNat_val (by omega : v0 < W),
                finOfNat_val (by omega : (β rz).val < W)] at h0
              exact hhit ⟨rz, Fin.ext h0.symm⟩
            have hc_succ : (Finset.univ.filter fun u : Fin n => u.val < v0 + 1 ∧
                u ∉ Set.range β).card =
                (Finset.univ.filter fun u : Fin n => u.val < v0 ∧ u ∉ Set.range β).card + 1 := by
              have hins : (Finset.univ.filter fun u : Fin n => u.val < v0 + 1 ∧ u ∉ Set.range β) =
                  insert vf (Finset.univ.filter fun u : Fin n => u.val < v0 ∧ u ∉ Set.range β) := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hlt, hnr⟩
                  by_cases huv : u = vf
                  · exact Or.inl huv
                  · exact Or.inr ⟨by
                      have hne : u.val ≠ v0 := fun h => huv (Fin.ext h)
                      omega, hnr⟩
                · rintro (rfl | ⟨hlt, hnr⟩)
                  · exact ⟨by dsimp only [vf]; omega, hhit⟩
                  · exact ⟨by omega, hnr⟩
              rw [hins, Finset.card_insert_of_notMem (by simp [vf])]
            have hrank_v : ((extendEquiv hk β).symm vf).val = c0 := by
              change (extendRankFn hk β vf).val = c0
              rw [extendRankFn_val_of_notMem hk β hhit]
            have hc0_lt : c0 < n := by
              rw [← hrank_v]; exact ((extendEquiv hk β).symm vf).isLt
            have hfn : finOfNat W (c0 + 1) = ⟨c0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
            have haf0 : (mkElem W v0 0 0 0).f0.val = v0 := finOfNat_val (by omega)
            have hstep_zs : ∀ z ∈ zs, ∃ r : Fin k, z = mkElem W (β r).val r.val 0 0 ∧
                v0 + 1 ≤ (β r).val := fun z hz => by
              obtain ⟨rz, rfl, hge⟩ := hmemz z hz
              refine ⟨rz, rfl, ?_⟩
              by_contra hlt_rz
              exact hhit ⟨rz, Fin.ext (by dsimp only [vf]; omega)⟩
            have hsub := ih (v0 + 1) (by omega) (by omega) zs hpwz hndz hstep_zs
              (fun rz hge => hallz rz (by omega)) (by rw [hc_succ]; omega)
            have hst_eq : (⟨c0 + 1, by omega⟩ : Fin W) =
                ⟨k + (Finset.univ.filter fun u : Fin n => u.val < v0 + 1 ∧ u ∉ Set.range β).card,
                  by rw [hc_succ]; omega⟩ := Fin.ext (by dsimp only [c0]; omega)
            cases zs with
            | nil =>
                rw [runTwoStream_cons_nil]
                dsimp only [vf]
                simp only [authCompleteRankStep, haf0, hfn]
                congr 1
                · rw [hrank_v]
                · rw [hst_eq]; exact hsub
            | cons b bt =>
                have hne := hnot_mem b List.mem_cons_self
                rw [runTwoStream_cons_cons]
                dsimp only [vf]
                simp only [authCompleteRankStep, ite_eq_right_of_eq_false _ _ (eq_false hne),
                  Bool.true_or, ↓reduceIte, Bool.false_eq_true, haf0, hfn]
                congr 1
                · rw [hrank_v]
                · rw [hst_eq]; exact hsub
    exact hrec (n - v0) v0 rfl
  have h0 := hgen 0 (Nat.zero_le n) ys hpw hnd_ys
    (fun z hz => by obtain ⟨r, rfl⟩ := hmem_ys z hz; exact ⟨r, rfl, Nat.zero_le _⟩)
    (fun r _ => hperm.symm.subset (by simp)) (by simp [hk])
  simpa only [List.drop_zero, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty,
    Nat.add_zero, rankArray_eq_map] using h0

/-- EM subroutine extending a `k`-element vertex list at `certBase` (`f0` if `!useF1`, `f1` if
`useF1`) to `rankArray W (extendEquiv hk β)` at `outRankBase` using scratch slots `buf1`, `buf2`,
`bufScr` (`≤ 12 * sortIO M B n` I/Os). -/
def emAuthExtendToRank {W M B : ℕ} [NeZero W] (hF6 : 6 ≤ M / B) (useF1 : Bool) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) Unit :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  -- (certBase, kF, nF, buf1, buf2, bufScr, outRankBase)
  let p1 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      (inp, (inp.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.2.1,
        (⟨0, NeZero.pos W⟩ : Fin W))))
    |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authIdxFromStep (W := W) useF1)).first In)
    |>.comp (EMProg.pure Prod.fst)
  let p2 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      (inp, (inp.2.2.2.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.2.2.2.1, inp.2.2.2.2.1)))
    |>.comp ((emSort (leF0 (W := W))).first In)
    |>.comp (EMProg.pure Prod.fst)
  let p3 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      (inp, (inp.2.2.2.1, inp.2.2.1, (⟨0, NeZero.pos W⟩ : Fin W))))
    |>.comp ((emGenerate (by omega : 0 < M / B)
      (fun x : Fin W => (finOfNat W (x.val + 1), mkElem W x.val 0 0 0))).first In)
    |>.comp (EMProg.pure Prod.fst)
  let p4 : EMProg W M B In Unit :=
    EMProg.pure (fun inp : In =>
      (inp.2.2.2.1, finOfNat W (numBlocks B inp.2.2.1.val),
       inp.2.2.2.2.1, finOfNat W (numBlocks B inp.2.1.val),
       inp.2.2.2.2.2.2, inp.2.1))
    |>.comp (emTwoStream (by omega : 4 ≤ M / B) (authCompleteRankStep (W := W)))
    |>.comp (EMProg.pure fun _ => ())
  p1.comp (p2.comp (p3.comp p4))

theorem emAuthExtendToRank_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF6 : 6 ≤ M / B)
    (useF1 : Bool) {n k : ℕ} (hnkW : n + k < W) (hk : k ≤ n) (β : Fin k ↪ Fin n)
    (g0 g1 g2 g3 : Fin k → ℕ)
    (hv : ∀ r : Fin k, (if useF1 then g1 r else g0 r) = (β r).val)
    {certBase buf1 buf2 bufScr outBase : Fin W}
    (hd1C : buf1.val + numBlocks B n ≤ certBase.val ∨ certBase.val + numBlocks B n ≤ buf1.val)
    (hd21 : buf2.val + numBlocks B n ≤ buf1.val ∨ buf1.val + numBlocks B n ≤ buf2.val)
    (hdS1 : bufScr.val + numBlocks B n ≤ buf1.val ∨ buf1.val + numBlocks B n ≤ bufScr.val)
    (hd2S : buf2.val + numBlocks B n ≤ bufScr.val ∨ bufScr.val + numBlocks B n ≤ buf2.val)
    (hdO1 : outBase.val + numBlocks B (n + k) ≤ buf1.val ∨ buf1.val + numBlocks B n ≤ outBase.val)
    (hdO2 : outBase.val + numBlocks B (n + k) ≤ buf2.val ∨ buf2.val + numBlocks B n ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hcert : DiskSlice cfg.disk B certBase.val
      ((List.finRange k).map fun r => mkElem W (g0 r) (g1 r) (g2 r) (g3 r))) :
    ∃ cfg' io,
      (emAuthExtendToRank (W := W) (M := M) (B := B) hF6 useF1).Run
        (certBase, ⟨k, by omega⟩, ⟨n, by omega⟩, buf1, buf2, bufScr, outBase) cfg () cfg' io ∧
      io ≤ 12 * sortIO M B n ∧
      DiskSlice cfg'.disk B outBase.val (rankArray W (extendEquiv hk β)) ∧
      (∀ a,
        (a < buf1.val ∨ buf1.val + numBlocks B n ≤ a) →
        (a < buf2.val ∨ buf2.val + numBlocks B n ≤ a) →
        (a < bufScr.val ∨ bufScr.val + numBlocks B n ≤ a) →
        (a < outBase.val ∨ outBase.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  let inp : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W :=
    (certBase, ⟨k, by omega⟩, ⟨n, by omega⟩, buf1, buf2, bufScr, outBase)
  have hqK_le : numBlocks B k ≤ numBlocks B n := numBlocks_mono hk
  have hqN_le : numBlocks B n ≤ sortIO M B n :=
    (numBlocks_le_scanIO B n).trans (scanIO_le_sortIO M B n)
  have hfn_qK : finOfNat W (numBlocks B k) =
      ⟨numBlocks B k, by have := numBlocks_le_self (B := B) (N := k) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := k) hB; omega))
  have hfn_qN : finOfNat W (numBlocks B n) =
      ⟨numBlocks B n, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n) hB; omega))
  -- Step 1: scan-map authIdxFromStep
  let xs0 := (List.finRange k).map fun r => mkElem W (g0 r) (g1 r) (g2 r) (g3 r)
  have hlen0 : xs0.length = k := by simp [xs0]
  obtain ⟨cfg₁, hrun₁, hds₁, hpres₁⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (authIdxFromStep (W := W) useF1)
      (inBase := certBase) (outBase := buf1) (xs := xs0)
      (by rw [hlen0]; omega)
      (by rw [hlen0]; rcases hd1C with h | h <;> [left; right] <;> omega)
      ⟨0, NeZero.pos W⟩ cfg hwf hcert
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hidx_eq := stepBlock_authIdxFrom (W := W) useF1 (by omega) hk β g0 g1 g2 g3 hv
  rw [hidx_eq] at hds₁
  let xs1 := (List.finRange k).map fun r => mkElem W (β r).val r.val 0 0
  have hlen1 : xs1.length = k := by simp [xs1]
  -- Step 2: sort xs1 by leF0 (buf1 -> buf2, scratch bufScr)
  obtain ⟨ys₂, cfg₂, io₂, hrun₂, hio₂, hperm₂, hpw₂, hds₂, hpres₂⟩ :=
    emSort_run hB hF6 (leF0 (W := W)) leF0_trans leF0_total
      (inBase := buf1) (scratchBase := bufScr) (outBase := buf2) (xs := xs1)
      (by rw [hlen1]; omega)
      (by rw [hlen1]; rcases hd21 with h | h <;> [left; right] <;> omega)
      (by rw [hlen1]; rcases hdS1 with h | h <;> [left; right] <;> omega)
      (by rw [hlen1]; rcases hd2S with h | h <;> [left; right] <;> omega)
      hwf₁ hds₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hys₂_len : ys₂.length = k := hperm₂.length_eq.trans hlen1
  -- Step 3: generate [0..n-1] at buf1
  obtain ⟨cfg₃, hrun₃, hds₃, hpres₃⟩ :=
    emGenerate_run hB (by omega : 0 < M / B)
      (fun x : Fin W => (finOfNat W (x.val + 1), mkElem W x.val 0 0 0))
      (outBase := buf1) (len := n) (by omega) ⟨0, NeZero.pos W⟩ cfg₂ hwf₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hgen3_eq : (genList (fun x : Fin W => (finOfNat W (x.val + 1), mkElem W x.val 0 0 0))
      n ⟨0, NeZero.pos W⟩).2 = (List.finRange n).map fun v => mkElem W v.val 0 0 0 := by
    have hgen : ∀ (m r0 : ℕ) (hm : r0 + m ≤ n),
        (genList (fun x : Fin W => (finOfNat W (x.val + 1), mkElem W x.val 0 0 0))
          m ⟨r0, by omega⟩).2 =
          ((List.finRange n).drop r0 |>.take m).map fun v => mkElem W v.val 0 0 0 := by
      intro m; induction m with
      | zero => intro _ _; simp [genList_zero]
      | succ m ihm =>
          intro r0 hm
          have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
          have hdt : ((List.finRange n).drop r0).take (m + 1) =
              ⟨r0, by omega⟩ :: ((List.finRange n).drop (r0 + 1)).take m := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
          rw [genList_succ, hdt, List.map_cons, hfn]
          dsimp only
          rw [ihm (r0 + 1) (by omega)]
    have h0 := hgen n 0 (by omega)
    rw [List.drop_zero, List.take_of_length_le (by simp)] at h0
    exact h0
  rw [hgen3_eq] at hds₃
  have hds2_3 : DiskSlice cfg₃.disk B buf2.val ys₂ := by
    intro j hj; rw [← hds₂ j hj]; rw [hys₂_len] at hj
    exact hpres₃ _ (by rcases hd21 with h | h <;> [left; right] <;> omega)
  -- Step 4: two-stream authCompleteRankStep (buf1, buf2) -> outBase
  obtain ⟨cfg₄, hrun₄, hds₄, hpres₄⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (authCompleteRankStep (W := W))
      (baseL := buf1) (baseR := buf2) (outBase := outBase)
      (xs := (List.finRange n).map fun v => mkElem W v.val 0 0 0) (ys := ys₂)
      (by simp only [List.length_map, List.length_finRange, hys₂_len]; omega)
      (by simp only [List.length_map, List.length_finRange, hys₂_len]; exact hdO1)
      (by simp only [List.length_map, List.length_finRange, hys₂_len]
          rcases hdO2 with h | h <;> [left; right] <;> omega)
      ⟨k, by omega⟩ cfg₃ hwf₃ hds₃ hds2_3
  have hcomp_eq := runTwoStream_authCompleteRank (by omega) hk β hperm₂ hpw₂
  rw [hcomp_eq] at hds₄
  have hio2_le : io₂ ≤ 6 * sortIO M B n := by
    rw [hlen1] at hio₂; exact hio₂.trans (Nat.mul_le_mul_left 6 (sortIO_mono hk))
  let ioTot := (numBlocks B k + numBlocks B k) +
    (io₂ + (numBlocks B n + (numBlocks B n + numBlocks B k + numBlocks B n)))
  have hrun_all : (emAuthExtendToRank (W := W) (M := M) (B := B) hF6 useF1).Run
      inp cfg () cfg₄ ioTot := by
    dsimp only [emAuthExtendToRank]
    have hp1 : (EMProg.pure (fun inp : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (inp, (inp.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.2.1,
          (⟨0, NeZero.pos W⟩ : Fin W))))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authIdxFromStep (W := W) useF1)).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg inp cfg₁ (numBlocks B k + numBlocks B k) := by
      have hlen_o : (stepBlock (authIdxFromStep (W := W) useF1) ⟨0, NeZero.pos W⟩ xs0).2.length =
          k := by dsimp only [xs0]; rw [hidx_eq]; simp
      exact run_pure_first_fst hwf (by
        dsimp only [inp]; rw [hfn_qK]; simpa only [hlen0, hlen_o] using hrun₁)
    have hp2 : (EMProg.pure (fun inp : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (inp, (inp.2.2.2.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.2.2.2.1,
          inp.2.2.2.2.1)))
        |>.comp ((emSort (leF0 (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₁ inp cfg₂ io₂ :=
      run_pure_first_fst hwf₁ (by dsimp only [inp]; rw [hfn_qK]; simpa only [hlen1] using hrun₂)
    have hp3 : (EMProg.pure (fun inp : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (inp, (inp.2.2.2.1, inp.2.2.1, (⟨0, NeZero.pos W⟩ : Fin W))))
        |>.comp ((emGenerate (by omega : 0 < M / B)
          (fun x : Fin W => (finOfNat W (x.val + 1), mkElem W x.val 0 0 0))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₂ inp cfg₃ (numBlocks B n) :=
      run_pure_first_fst hwf₂ hrun₃
    have hp4 : (EMProg.pure (fun inp : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (inp.2.2.2.1, finOfNat W (numBlocks B inp.2.2.1.val),
         inp.2.2.2.2.1, finOfNat W (numBlocks B inp.2.1.val),
         inp.2.2.2.2.2.2, inp.2.1))
        |>.comp (emTwoStream (by omega : 4 ≤ M / B) (authCompleteRankStep (W := W)))
        |>.comp (EMProg.pure fun _ => ())).Run inp cfg₃ () cfg₄
        (numBlocks B n + numBlocks B k + numBlocks B n) := by
      have h4a := EMProg.run_comp (io₁ := 0) (io₂ := numBlocks B n + numBlocks B k + numBlocks B n)
        hwf₃ (EMProg.run_pure (fun inp : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
          (inp.2.2.2.1, finOfNat W (numBlocks B inp.2.2.1.val),
           inp.2.2.2.2.1, finOfNat W (numBlocks B inp.2.1.val),
           inp.2.2.2.2.2.2, inp.2.1)) inp cfg₃) (by
          dsimp only [inp]; rw [hfn_qN, hfn_qK]
          simpa only [List.length_map, List.length_finRange, hys₂_len, hcomp_eq,
            rankArray_length] using hrun₄)
      simpa only [Nat.zero_add, Nat.add_zero] using
        EMProg.run_comp hwf₃ h4a (EMProg.run_pure (fun _ : Fin W × Fin W => ()) _ cfg₄)
    exact EMProg.run_comp hwf hp1 (EMProg.run_comp hwf₁ hp2 (EMProg.run_comp hwf₂ hp3 hp4))
  refine ⟨cfg₄, ioTot, hrun_all, by dsimp only [ioTot]; omega, hds₄, fun a ha1 ha2 haS haO => ?_⟩
  rw [hpres₄ a (by rw [hcomp_eq, rankArray_length]; exact haO),
      hpres₃ a ha1,
      hpres₂ a (by rw [hlen1]; rcases ha2 with h | h <;> [left; right] <;> omega)
        (by rw [hlen1]; rcases haS with h | h <;> [left; right] <;> omega),
      hpres₁ a (by
        have : (stepBlock (authIdxFromStep (W := W) useF1) ⟨0, NeZero.pos W⟩ xs0).2.length = k := by
          dsimp only [xs0]; rw [hidx_eq]; simp
        rw [this]; rcases ha1 with h | h <;> [left; right] <;> omega)]

/-! ### Appendix Proposition 1: Split-Graph Certificate Authentication (`prop:auth-split`) -/

/-- External-memory authenticator for split-graph YES-certificates (`prop:auth-split`,
`main.tex:592-600`). Given `(n, 2m, ptrG, edgeG, certBase, scrBase)`
with `certBase` storing any permutation of `[(v, isK v, 0, 0)]` (including `splitCertArray`),
verifies `(K, I)` in `O(sort(n + m))` I/Os. -/
def emAuthSplit {W M B : ℕ} [NeZero W] (hF6 : 6 ≤ M / B) : EMProg W M B (AuthIn W) Bool :=
  let sl (inp : AuthIn W) (idx : ℕ) : Fin W := authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 idx
  let comb1 : EMElem W → EMElem W → EMElem W := fun v e => mkElem W e.f1.val e.f0.val v.f1.val 0
  let comb2 : EMElem W → EMElem W → EMElem W :=
    fun v e => mkElem W e.f1.val e.f0.val e.f2.val v.f1.val
  -- 1: sort certBase -> s0 (scratch s7) by leF0
  let p1 : EMProg W M B (AuthIn W) (AuthIn W) :=
    EMProg.pure (fun inp : AuthIn W =>
      (inp, (inp.2.2.2.2.1, finOfNat W (numBlocks B inp.1.val), sl inp 7, sl inp 0)))
    |>.comp ((emSort (leF0 (W := W))).first (AuthIn W))
    |>.comp (EMProg.pure Prod.fst)
  -- 2: count |K| on s0
  let p2 : EMProg W M B (AuthIn W) (AuthIn W × Fin W) :=
    EMProg.pure (fun inp : AuthIn W =>
      (inp, (sl inp 0, finOfNat W (numBlocks B inp.1.val), (⟨0, NeZero.pos W⟩ : Fin W))))
    |>.comp ((emScanFold (by omega : 0 < M / B) (authCountKStep (W := W))).first (AuthIn W))
  -- 3: materialize dirEdgeArray W G -> s1
  let p3 : EMProg W M B (AuthIn W × Fin W) (AuthIn W × Fin W) :=
    EMProg.pure (fun st : AuthIn W × Fin W =>
      (st, (st.1.2.2.1, finOfNat W (numBlocks B (st.1.1.val + 1)),
        st.1.2.2.2.1, finOfNat W (numBlocks B st.1.2.1.val), sl st.1 1,
        (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first (AuthIn W × Fin W))
    |>.comp (EMProg.pure Prod.fst)
  -- 4: attach isK u: (s1, s0) -> s2
  let p4 : EMProg W M B (AuthIn W × Fin W) (AuthIn W × Fin W) :=
    EMProg.pure (fun st : AuthIn W × Fin W =>
      (st, (sl st.1 1, finOfNat W (numBlocks B st.1.2.1.val),
        sl st.1 0, finOfNat W (numBlocks B st.1.1.val), sl st.1 2, ())))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb1)).first (AuthIn W × Fin W))
    |>.comp (EMProg.pure Prod.fst)
  -- 5: sort s2 -> s3 (scratch s7) by leF0
  let p5 : EMProg W M B (AuthIn W × Fin W) (AuthIn W × Fin W) :=
    EMProg.pure (fun st : AuthIn W × Fin W =>
      (st, (sl st.1 2, finOfNat W (numBlocks B st.1.2.1.val), sl st.1 7, sl st.1 3)))
    |>.comp ((emSort (leF0 (W := W))).first (AuthIn W × Fin W))
    |>.comp (EMProg.pure Prod.fst)
  -- 6: attach isK v: (s3, s0) -> s4
  let p6 : EMProg W M B (AuthIn W × Fin W) (AuthIn W × Fin W) :=
    EMProg.pure (fun st : AuthIn W × Fin W =>
      (st, (sl st.1 3, finOfNat W (numBlocks B st.1.2.1.val),
        sl st.1 0, finOfNat W (numBlocks B st.1.1.val), sl st.1 4, ())))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb2)).first (AuthIn W × Fin W))
    |>.comp (EMProg.pure Prod.fst)
  -- 7: fold authSplitEdgeStep on s4 and check badII = 0 ∧ cntKK = |K|*(|K|-1)
  let p7 : EMProg W M B (AuthIn W × Fin W) Bool :=
    EMProg.pure (fun st : AuthIn W × Fin W =>
      (st.2, (sl st.1 4, finOfNat W (numBlocks B st.1.2.1.val),
        ((⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W)))))
    |>.comp ((emScanFold (by omega : 0 < M / B) (authSplitEdgeStep (W := W))).first (Fin W))
    |>.comp (EMProg.pure fun (cntK, (badII, cntKK)) =>
      decide (badII.val = 0 ∧ cntKK.val = cntK.val * (cntK.val - 1)))
  p1.comp (p2.comp (p3.comp (p4.comp (p5.comp (p6.comp p7)))))

/-- **Appendix Proposition (`prop:auth-split`, `main.tex:592-600`)**:
Authenticating any split-partition certificate `(K, I)` stored as any permutation
`[(π r, if isK (π r) then 1 else 0, 0, 0)]` (including `splitCertArray W n σ k`) against
`AdjRowRep W B G` takes `≤ 25 * sortIO M B (n + 1 + 2 * m)` I/Os, returning
`true ↔ G.IsSplitPartition {v | isK v = true} {v | isK v = false}` (hence `→ G.IsSplit`). -/
theorem prop_auth_split {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B) (hW2 : 2 ≤ W)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin n ≃ Fin n) (isK : Fin n → Bool)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    {ptrG edgeG certBase scrBase : Fin W}
    (hscrW : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjP : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrG.val ∨
      ptrG.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjE : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeG.val ∨
      edgeG.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    (hdisjC : certBase.val + numBlocks B n ≤ scrBase.val ∨
      scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ certBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrG.val edgeG.val)
    (hcert : DiskSlice cfg.disk B certBase.val
      ((List.finRange n).map fun r => mkElem W (π r).val (if isK (π r) then 1 else 0) 0 0)) :
    let inp : AuthIn W :=
      (⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ptrG, edgeG, certBase, scrBase)
    ∃ (ans : Bool) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emAuthSplit (W := W) (M := M) (B := B) hF6).Run inp cfg ans cfg' io ∧
      io ≤ 25 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      (ans = true ↔
        G.IsSplitPartition {v : Fin n | isK v = true} {v : Fin n | isK v = false}) ∧
      (ans = true → G.IsSplit) ∧
      (∀ a, a < scrBase.val ∨
        scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  set twoM := 2 * G.edgeFinset.card
  set N := n + 1 + twoM
  set Q := numBlocks B N
  have hqN_le : numBlocks B n ≤ Q := numBlocks_mono (by omega)
  have hqP_le : numBlocks B (n + 1) ≤ Q := numBlocks_mono (by omega)
  have hqM_le : numBlocks B twoM ≤ Q := numBlocks_mono (by omega)
  have hq2m_eq : numBlocks B (2 * G.edgeFinset.card) = numBlocks B twoM := rfl
  have hqMN_le : numBlocks B (twoM + n) ≤ Q := numBlocks_mono (by omega)
  have hq2mn_eq : numBlocks B (2 * G.edgeFinset.card + n) = numBlocks B (twoM + n) := rfl
  have hQ_eq : numBlocks B (n + 1 + 2 * G.edgeFinset.card) = Q := rfl
  have hQ_le_scan : Q ≤ scanIO B N := numBlocks_le_scanIO B N
  have hscan_le_sort : scanIO B N ≤ sortIO M B N := scanIO_le_sortIO M B N
  let nF : Fin W := ⟨n, by omega⟩
  let mF : Fin W := ⟨twoM, by omega⟩
  let inp : AuthIn W := (nF, mF, ptrG, edgeG, certBase, scrBase)
  let slF (idx : ℕ) : Fin W := authSlot B nF mF scrBase idx
  have hsl_val : ∀ idx ≤ 7, (slF idx).val = scrBase.val + idx * (2 * Q) := fun idx hidx =>
    finOfNat_val (by
      change scrBase.val + idx * (2 * Q) < W
      have : idx * (2 * Q) ≤ 14 * Q := by nlinarith
      omega)
  have hfn_qN : finOfNat W (numBlocks B n) =
      ⟨numBlocks B n, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n) hB; omega))
  have hfn_qP : finOfNat W (numBlocks B (n + 1)) =
      ⟨numBlocks B (n + 1), by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega))
  have hfn_qM : finOfNat W (numBlocks B twoM) =
      ⟨numBlocks B twoM, by have := numBlocks_le_self (B := B) (N := twoM) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := twoM) hB; omega))
  let valK (v : Fin n) : ℕ := if isK v then 1 else 0
  let comb1 : EMElem W → EMElem W → EMElem W := fun v e => mkElem W e.f1.val e.f0.val v.f1.val 0
  let comb2 : EMElem W → EMElem W → EMElem W :=
    fun v e => mkElem W e.f1.val e.f0.val e.f2.val v.f1.val
  let kArr : List (EMElem W) := (List.finRange n).map fun v => mkElem W v.val (valK v) 0 0
  have hkArr_len : kArr.length = n := by simp [kArr]
  -- Step 1: sort certBase -> s0 (scratch s7) by leF0
  let certList := (List.finRange n).map fun r => mkElem W (π r).val (valK (π r)) 0 0
  have hcert_len : certList.length = n := by simp [certList]
  obtain ⟨ys₁, cfg₁, io₁, hrun₁, hio₁, hperm₁, hpw₁, hds₁, hpres₁⟩ :=
    emSort_run hB hF6 (leF0 (W := W)) leF0_trans leF0_total
      (inBase := certBase) (scratchBase := slF 7) (outBase := slF 0) (xs := certList)
      (by rw [hcert_len]; omega)
      (by rw [hcert_len, hsl_val 0 (by omega)]
          rcases hdisjC with h | h <;> [right; left] <;> omega)
      (by rw [hcert_len, hsl_val 7 (by omega)]
          rcases hdisjC with h | h <;> [right; left] <;> omega)
      (by rw [hcert_len, hsl_val 0 (by omega), hsl_val 7 (by omega)]; left; omega)
      hwf hcert
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hys₁_eq : ys₁ = kArr := by
    have h := sort_leF0_finRange_eq π (fun r => mkElem W (π r).val (valK (π r)) 0 0)
      (fun r => finOfNat_val (by omega)) hperm₁ hpw₁
    simpa only [kArr, Equiv.apply_symm_apply] using h
  rw [hys₁_eq] at hds₁
  -- Step 2: fold authCountKStep on s0
  obtain ⟨fr₂, hrun₂⟩ := emScanFold_run hB (by omega : 0 < M / B) (authCountKStep (W := W))
    (base := slF 0) (xs := kArr)
    (by rw [hkArr_len]; have := numBlocks_le_self (B := B) (N := n) hB; omega)
    ⟨0, NeZero.pos W⟩ cfg₁ hwf₁ hds₁
  let cfg₂ : EMConfig W (M / B) := ⟨fr₂, cfg₁.disk⟩
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  let cntK : Fin W := kArr.foldl (authCountKStep (W := W)) ⟨0, NeZero.pos W⟩
  have hcntK_val : cntK.val = (Finset.univ.filter fun v : Fin n => isK v = true).card :=
    foldl_authCountK (by omega) hW2 isK
  have hrep₂ : AdjRowRep W B G cfg₂.disk ptrG.val edgeG.val := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [ptrArray_length] at hj
      change cfg₁.disk _ = _
      rw [hpres₁ _ (by rw [hcert_len, hsl_val 0 (by omega)]
                       rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hcert_len, hsl_val 7 (by omega)]
                rcases hdisjP with h | h <;> [right; left] <;> omega)]
      exact hrep.1 j (by rw [ptrArray_length]; exact hj)
    · rw [edgeArray_length] at hj
      change cfg₁.disk _ = _
      rw [hpres₁ _ (by rw [hcert_len, hsl_val 0 (by omega)]
                       rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hcert_len, hsl_val 7 (by omega)]
                rcases hdisjE with h | h <;> [right; left] <;> omega)]
      exact hrep.2 j (by rw [edgeArray_length]; exact hj)
  -- Step 3: materialize dirEdgeArray W G -> s1
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hds₃, hpres₃⟩ :=
    emMaterializeDirEdges_run hB (by omega : 4 ≤ M / B) G hnmW (outBase := slF 1)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjP with h | h <;> [left; right] <;> omega)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjE with h | h <;> [left; right] <;> omega)
      hwf₂ hrep₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hk0_3 : DiskSlice cfg₃.disk B (slF 0).val kArr := by
    intro j hj; rw [← hds₁ j hj]; rw [hkArr_len] at hj
    exact hpres₃ _ (by rw [hsl_val 0 (by omega), hsl_val 1 (by omega)]; left; omega)
  -- Step 4: attach isK u ((s1, s0) -> s2)
  obtain ⟨cfg₄, hrun₄, hds₄, hpres₄⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb1)
      (baseL := slF 1) (baseR := slF 0) (outBase := slF 2)
      (xs := dirEdgeArray W G) (ys := kArr)
      (by rw [dirEdgeArray_length, hkArr_len]; omega)
      (by rw [dirEdgeArray_length, hkArr_len, hsl_val 1 (by omega), hsl_val 2 (by omega)]
          have : numBlocks B (twoM + n) ≤ Q := numBlocks_mono (by omega)
          right; omega)
      (by rw [dirEdgeArray_length, hkArr_len, hsl_val 0 (by omega), hsl_val 2 (by omega)]
          right; omega)
      () cfg₃ hwf₃ hds₃ hk0_3
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hdir_lt : ∀ e ∈ dirEdgeArray W G, e.f0.val < n := fun e he => by
    obtain ⟨u, v, _, rfl⟩ := (mem_dirEdgeArray_iff G).mp he
    simp only [mkElem_eq_mk,
      finOfNat_val (by omega : u.val < W)]; exact u.isLt
  have hpass1_eq : (runTwoStream (bipAnnotJoinStep comb1) () (dirEdgeArray W G) kArr).2 =
      (dirEdgeArray W G).map fun e =>
        if h : e.f0.val < n then comb1 (mkElem W e.f0.val (valK ⟨e.f0.val, h⟩) 0 0) e else e :=
    runTwoStream_bipAnnotJoin (W := W) (by omega) comb1 valK hdir_lt
      ((dirEdgeArray_pairwise_leF0F1 (by omega) G).imp fun h => by
        simp only [leF0F1_eq_true] at h; omega)
  have hlist4_eq : (runTwoStream (bipAnnotJoinStep comb1) () (dirEdgeArray W G) kArr).2 =
      (List.finRange twoM).map fun i =>
        mkElem W (dirEdgeEquiv G i).val.2.val (dirEdgeEquiv G i).val.1.val
          (valK (dirEdgeEquiv G i).val.1) 0 := by
    rw [hpass1_eq, dirEdgeArray_eq_finRange, List.map_map]
    apply List.map_congr_left; intro i _
    set u := (dirEdgeEquiv G i).val.1; set v := (dirEdgeEquiv G i).val.2
    have hf0 : (mkElem W u.val v.val 0 0).f0.val = u.val := finOfNat_val (by omega)
    have hf1 : (mkElem W u.val v.val 0 0).f1.val = v.val := finOfNat_val (by omega)
    have hcv : (mkElem W u.val (valK u) 0 0).f1.val = valK u :=
      finOfNat_val (by dsimp only [valK]; split_ifs <;> omega)
    dsimp only [Function.comp_def]
    split_ifs with h
    · dsimp only [comb1]
      have hfin : (⟨(mkElem W u.val v.val 0 0).f0.val, h⟩ : Fin n) = u := Fin.ext hf0
      rw [hfin, hf0, hf1, hcv]
    · exfalso; exact h (by rw [hf0]; exact u.isLt)
  let list4 := (List.finRange twoM).map fun i =>
    mkElem W (dirEdgeEquiv G i).val.2.val (dirEdgeEquiv G i).val.1.val
      (valK (dirEdgeEquiv G i).val.1) 0
  have hlist4_len : list4.length = twoM := by simp [list4]
  rw [show (runTwoStream (bipAnnotJoinStep comb1) () (dirEdgeArray W G) kArr).2 = list4 from
    hlist4_eq] at hds₄
  -- Step 5: sort s2 -> s3 (scratch s7) by leF0
  obtain ⟨ys₅, cfg₅, io₅, hrun₅, hio₅, hperm₅, hpw₅, hds₅, hpres₅⟩ :=
    emSort_run hB hF6 (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 2) (scratchBase := slF 7) (outBase := slF 3) (xs := list4)
      (by rw [hlist4_len]; omega)
      (by rw [hlist4_len, hsl_val 2 (by omega), hsl_val 3 (by omega)]; right; omega)
      (by rw [hlist4_len, hsl_val 2 (by omega), hsl_val 7 (by omega)]; right; omega)
      (by rw [hlist4_len, hsl_val 3 (by omega), hsl_val 7 (by omega)]; left; omega)
      hwf₄ hds₄
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  have hys₅_len : ys₅.length = twoM := hperm₅.length_eq.trans hlist4_len
  have hk0_5 : DiskSlice cfg₅.disk B (slF 0).val kArr := by
    intro j hj; rw [← hk0_3 j hj]; rw [hkArr_len] at hj
    rw [hpres₅ _ (by rw [hlist4_len, hsl_val 0 (by omega), hsl_val 3 (by omega)]; left; omega)
          (by rw [hlist4_len, hsl_val 0 (by omega), hsl_val 7 (by omega)]; left; omega),
        hpres₄ _ (by rw [show (runTwoStream _ _ _ _).2 = list4 from hlist4_eq, hlist4_len,
          hsl_val 0 (by omega), hsl_val 2 (by omega)]; left; omega)]
  -- Step 6: attach isK v ((s3, s0) -> s4)
  obtain ⟨cfg₆, hrun₆, hds₆, hpres₆⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb2)
      (baseL := slF 3) (baseR := slF 0) (outBase := slF 4)
      (xs := ys₅) (ys := kArr)
      (by rw [hys₅_len, hkArr_len]; omega)
      (by rw [hys₅_len, hkArr_len, hsl_val 3 (by omega), hsl_val 4 (by omega)]
          have : numBlocks B (twoM + n) ≤ Q := numBlocks_mono (by omega)
          right; omega)
      (by rw [hys₅_len, hkArr_len, hsl_val 0 (by omega), hsl_val 4 (by omega)]; right; omega)
      () cfg₅ hwf₅ hds₅ hk0_5
  have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
  have hys₅_lt : ∀ x ∈ ys₅, x.f0.val < n := fun x hx => by
    have hm := hperm₅.subset hx
    simp only [list4, List.mem_map, List.mem_finRange, true_and] at hm
    obtain ⟨i, rfl⟩ := hm
    simp only [mkElem_eq_mk,
      finOfNat_val (by omega : (dirEdgeEquiv G i).val.2.val < W)]
    exact (dirEdgeEquiv G i).val.2.isLt
  have hys₅_mono : ys₅.Pairwise fun a b => a.f0.val ≤ b.f0.val :=
    hpw₅.imp fun h => by simpa only [leF0_eq_true] using h
  have hpass2_eq : (runTwoStream (bipAnnotJoinStep comb2) () ys₅ kArr).2 =
      ys₅.map fun e =>
        if h : e.f0.val < n then comb2 (mkElem W e.f0.val (valK ⟨e.f0.val, h⟩) 0 0) e else e :=
    runTwoStream_bipAnnotJoin (W := W) (by omega) comb2 valK hys₅_lt hys₅_mono
  let list6 := (runTwoStream (bipAnnotJoinStep comb2) () ys₅ kArr).2
  let canon6 := (List.finRange twoM).map fun i =>
    mkElem W (dirEdgeEquiv G i).val.1.val (dirEdgeEquiv G i).val.2.val
      (valK (dirEdgeEquiv G i).val.1) (valK (dirEdgeEquiv G i).val.2)
  have hlist6_perm : list6.Perm canon6 := by
    let f2 : EMElem W → EMElem W := fun e =>
      if h : e.f0.val < n then comb2 (mkElem W e.f0.val (valK ⟨e.f0.val, h⟩) 0 0) e else e
    have hp : list6.Perm (list4.map f2) := by
      dsimp only [list6]; rw [hpass2_eq]; exact hperm₅.map f2
    have hmap : list4.map f2 = canon6 := by
      dsimp only [list4, canon6]; rw [List.map_map]
      apply List.map_congr_left; intro i _
      set u := (dirEdgeEquiv G i).val.1; set v := (dirEdgeEquiv G i).val.2
      have hf0 : (mkElem W v.val u.val (valK u) 0).f0.val = v.val := finOfNat_val (by omega)
      have hf1 : (mkElem W v.val u.val (valK u) 0).f1.val = u.val := finOfNat_val (by omega)
      have hf2 : (mkElem W v.val u.val (valK u) 0).f2.val = valK u :=
        finOfNat_val (by dsimp only [valK]; split_ifs <;> omega)
      have hcv : (mkElem W v.val (valK v) 0 0).f1.val = valK v :=
        finOfNat_val (by dsimp only [valK]; split_ifs <;> omega)
      dsimp only [Function.comp_def, f2]
      split_ifs with h
      · dsimp only [comb2]
        have hfin : (⟨(mkElem W v.val u.val (valK u) 0).f0.val, h⟩ : Fin n) = v := Fin.ext hf0
        rw [hfin, hf0, hf1, hf2, hcv]
      · exfalso; exact h (by rw [hf0]; exact v.isLt)
    rwa [hmap] at hp
  have hlist6_len : list6.length = twoM := by rw [hlist6_perm.length_eq]; simp [canon6]
  -- Step 7: fold authSplitEdgeStep on s4
  obtain ⟨fr₇, hrun₇⟩ := emScanFold_run hB (by omega : 0 < M / B) (authSplitEdgeStep (W := W))
    (base := slF 4) (xs := list6)
    (by rw [hlist6_len]; have := numBlocks_le_self (B := B) (N := twoM) hB; omega)
    (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg₆ hwf₆ hds₆
  let cfg₇ : EMConfig W (M / B) := ⟨fr₇, cfg₆.disk⟩
  let fold7 := list6.foldl (authSplitEdgeStep (W := W)) (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  obtain ⟨hbadII_eq, hcntKK_eq⟩ := foldl_authSplitEdge list6 (by omega)
  have hbadII_canon : fold7.1.val = ((List.finRange twoM).filter fun i =>
      !isK (dirEdgeEquiv G i).val.1 && !isK (dirEdgeEquiv G i).val.2).length := by
    rw [hbadII_eq, (hlist6_perm.filter _).length_eq]
    dsimp only [canon6]; rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro i _
    have h2 : (mkElem W (dirEdgeEquiv G i).val.1.val (dirEdgeEquiv G i).val.2.val
        (valK (dirEdgeEquiv G i).val.1) (valK (dirEdgeEquiv G i).val.2)).f2.val =
        valK (dirEdgeEquiv G i).val.1 := finOfNat_val (by dsimp only [valK]; split_ifs <;> omega)
    have h3 : (mkElem W (dirEdgeEquiv G i).val.1.val (dirEdgeEquiv G i).val.2.val
        (valK (dirEdgeEquiv G i).val.1) (valK (dirEdgeEquiv G i).val.2)).f3.val =
        valK (dirEdgeEquiv G i).val.2 := finOfNat_val (by dsimp only [valK]; split_ifs <;> omega)
    dsimp only [Function.comp_def]; rw [h2, h3]; dsimp only [valK]
    by_cases h1 : isK (dirEdgeEquiv G i).val.1 = true <;>
      by_cases h2' : isK (dirEdgeEquiv G i).val.2 = true <;> simp [h1, h2']
  have hcntKK_canon : fold7.2.val = ((List.finRange twoM).filter fun i =>
      isK (dirEdgeEquiv G i).val.1 && isK (dirEdgeEquiv G i).val.2).length := by
    rw [hcntKK_eq, (hlist6_perm.filter _).length_eq]
    dsimp only [canon6]; rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro i _
    have h2 : (mkElem W (dirEdgeEquiv G i).val.1.val (dirEdgeEquiv G i).val.2.val
        (valK (dirEdgeEquiv G i).val.1) (valK (dirEdgeEquiv G i).val.2)).f2.val =
        valK (dirEdgeEquiv G i).val.1 := finOfNat_val (by dsimp only [valK]; split_ifs <;> omega)
    have h3 : (mkElem W (dirEdgeEquiv G i).val.1.val (dirEdgeEquiv G i).val.2.val
        (valK (dirEdgeEquiv G i).val.1) (valK (dirEdgeEquiv G i).val.2)).f3.val =
        valK (dirEdgeEquiv G i).val.2 := finOfNat_val (by dsimp only [valK]; split_ifs <;> omega)
    dsimp only [Function.comp_def]; rw [h2, h3]; dsimp only [valK]
    by_cases h1 : isK (dirEdgeEquiv G i).val.1 = true <;>
      by_cases h2' : isK (dirEdgeEquiv G i).val.2 = true <;> simp [h1, h2']
  -- Semantic equivalence
  let ans : Bool := decide (fold7.1.val = 0 ∧ fold7.2.val = cntK.val * (cntK.val - 1))
  have hans_iff : ans = true ↔
      G.IsSplitPartition {v : Fin n | isK v = true} {v : Fin n | isK v = false} := by
    have hcl_iff := card_clique_dirEdges_iff G isK
    dsimp only at hcl_iff
    simp only [ans, decide_eq_true_eq, hbadII_canon, hcntKK_canon, hcntK_val, twoM,
      hcl_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      List.mem_finRange, true_imp_iff]
    constructor
    · rintro ⟨hI0, hKcl⟩
      refine ⟨Set.disjoint_left.mpr (fun v h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; cases h2),
        (by ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            cases isK v <;> simp),
        hKcl, fun u hu v hv _ huv => ?_⟩
      let i := (dirEdgeEquiv G).symm ⟨(u, v), huv⟩
      have hi := hI0 i
      simp only [i, Equiv.apply_symm_apply, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact hi ⟨hu, hv⟩
    · intro hsp
      refine ⟨fun i => ?_, hsp.isClique⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      rintro ⟨h1, h2⟩
      exact hsp.isIndepSet h1 h2 (G.ne_of_adj (dirEdgeEquiv G i).2) (dirEdgeEquiv G i).2
  -- Assemble Run and I/O bound
  let ioTot := io₁ + (numBlocks B n + (io₃ +
    ((numBlocks B twoM + numBlocks B n + numBlocks B twoM) +
      (io₅ + ((numBlocks B twoM + numBlocks B n + numBlocks B twoM) + numBlocks B twoM)))))
  have hio_bound : ioTot ≤ 25 * sortIO M B N := by
    have h1 : io₁ ≤ 6 * sortIO M B N := by
      rw [hcert_len] at hio₁; exact hio₁.trans (Nat.mul_le_mul_left 6 (sortIO_mono (by omega)))
    have h3 : io₃ ≤ 3 * scanIO B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₃
    have h5 : io₅ ≤ 6 * sortIO M B N := by
      rw [hlist4_len] at hio₅; exact hio₅.trans (Nat.mul_le_mul_left 6 (sortIO_mono (by omega)))
    dsimp only [ioTot]; omega
  have hrun_all : (emAuthSplit (W := W) (M := M) (B := B) hF6).Run inp cfg ans cfg₇ ioTot := by
    dsimp only [emAuthSplit]
    have hp1 : (EMProg.pure (fun inp : AuthIn W =>
        (inp, (inp.2.2.2.2.1, finOfNat W (numBlocks B inp.1.val),
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 7, authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 0)))
        |>.comp ((emSort (leF0 (W := W))).first (AuthIn W))
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg inp cfg₁ io₁ :=
      run_pure_first_fst hwf (by
        dsimp only [inp, nF]; rw [hfn_qN]; simpa only [hcert_len] using hrun₁)
    have hp2 : (EMProg.pure (fun inp : AuthIn W =>
        (inp, (authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 0, finOfNat W (numBlocks B inp.1.val),
          (⟨0, NeZero.pos W⟩ : Fin W))))
        |>.comp ((emScanFold (by omega : 0 < M / B)
          (authCountKStep (W := W))).first (AuthIn W))).Run
        inp cfg₁ (inp, cntK) cfg₂ (numBlocks B n) := by
      simpa only [Nat.zero_add] using
        EMProg.run_comp (io₁ := 0) (io₂ := numBlocks B n) hwf₁ (EMProg.run_pure _ inp cfg₁) (by
          dsimp only [inp, nF]; rw [hfn_qN]
          exact EMProg.run_first (AuthIn W) (by simpa only [hkArr_len] using hrun₂))
    have hp3 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (st.1.2.2.1, finOfNat W (numBlocks B (st.1.1.val + 1)),
          st.1.2.2.2.1, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1,
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run (inp, cntK) cfg₂ (inp, cntK) cfg₃ io₃ :=
      run_pure_first_fst hwf₂ (by dsimp only [inp, nF, mF]; rw [hfn_qP, hfn_qM]; exact hrun₃)
    have hp4 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 0, finOfNat W (numBlocks B st.1.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2, ())))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb1)).first _)
        |>.comp (EMProg.pure Prod.fst)).Run (inp, cntK) cfg₃ (inp, cntK) cfg₄
        (numBlocks B twoM + numBlocks B n + numBlocks B twoM) :=
      run_pure_first_fst hwf₃ (by
        dsimp only [inp, nF, mF]; rw [hfn_qM, hfn_qN]
        simpa only [dirEdgeArray_length, hkArr_len,
          show (runTwoStream _ _ _ _).2 = list4 from hlist4_eq, hlist4_len] using hrun₄)
    have hp5 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 7,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 3)))
        |>.comp ((emSort (leF0 (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run (inp, cntK) cfg₄ (inp, cntK) cfg₅ io₅ :=
      run_pure_first_fst hwf₄ (by
        dsimp only [inp, mF]; rw [hfn_qM]; simpa only [hlist4_len] using hrun₅)
    have hp6 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 3, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 0, finOfNat W (numBlocks B st.1.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 4, ())))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb2)).first _)
        |>.comp (EMProg.pure Prod.fst)).Run (inp, cntK) cfg₅ (inp, cntK) cfg₆
        (numBlocks B twoM + numBlocks B n + numBlocks B twoM) :=
      run_pure_first_fst hwf₅ (by
        dsimp only [inp, nF, mF]; rw [hfn_qM, hfn_qN]
        simpa only [hys₅_len, hkArr_len,
          show (runTwoStream _ _ _ _).2.length = twoM from hlist6_len] using hrun₆)
    have hp7 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st.2, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 4, finOfNat W (numBlocks B st.1.2.1.val),
          ((⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W)))))
        |>.comp ((emScanFold (by omega : 0 < M / B) (authSplitEdgeStep (W := W))).first (Fin W))
        |>.comp (EMProg.pure fun (cntK, (badII, cntKK)) =>
          decide (badII.val = 0 ∧ cntKK.val = cntK.val * (cntK.val - 1)))).Run
        (inp, cntK) cfg₆ ans cfg₇ (numBlocks B twoM) := by
      refine run_pure_first_map_auth hwf₆ ?_
      dsimp only [inp, mF]; rw [hfn_qM]; simpa only [hlist6_len] using hrun₇
    exact EMProg.run_comp hwf hp1
      (EMProg.run_comp hwf₁ hp2
        (EMProg.run_comp hwf₂ hp3
          (EMProg.run_comp hwf₃ hp4
            (EMProg.run_comp hwf₄ hp5
              (EMProg.run_comp hwf₅ hp6 hp7)))))
  refine ⟨ans, cfg₇, ioTot, hrun_all, hio_bound, hans_iff,
    fun h => ⟨_, _, hans_iff.mp h⟩, fun a ha => ?_⟩
  change cfg₆.disk a = cfg.disk a
  rw [hpres₆ a (by
        rw [show (runTwoStream _ _ _ _).2.length = twoM from hlist6_len, hsl_val 4 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₅ a (by
          rw [hlist4_len, hsl_val 3 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega)
        (by
          rw [hlist4_len, hsl_val 7 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega),
      hpres₄ a (by
        rw [show (runTwoStream _ _ _ _).2 = list4 from hlist4_eq, hlist4_len, hsl_val 2 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₃ a (by rw [hsl_val 1 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)]
  change cfg₁.disk a = cfg.disk a
  rw [hpres₁ a (by
          rw [hcert_len, hsl_val 0 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega)
        (by
          rw [hcert_len, hsl_val 7 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega)]

/-! ### Appendix Proposition 3: Trivially Perfect YES-Certificate Authentication -/

/-- External-memory authenticator for trivially perfect YES-certificates (`ucoCertArray W n γ`,
`main.tex:613-618`) running in `O(sort(n + m))` I/Os via
`emAuthCertToRank`, `emRelabelDirEdges`, and `emVerifyUCO` (`prop_uco`). -/
def emAuthTriviallyPerfect {W M B : ℕ} [NeZero W] (hF6 : 6 ≤ M / B) :
    EMProg W M B (AuthIn W) Bool :=
  let sl (inp : AuthIn W) (idx : ℕ) : Fin W := authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 idx
  -- 1: convert certBase -> rankArray W γ at s0 (scratch s1, s7)
  let p1 : EMProg W M B (AuthIn W) (AuthIn W) :=
    EMProg.pure (fun inp : AuthIn W =>
      (inp, (inp.2.2.2.2.1, inp.1, sl inp 1, sl inp 7, sl inp 0)))
    |>.comp ((emAuthCertToRank (W := W) (M := M) (B := B) hF6).first (AuthIn W))
    |>.comp (EMProg.pure Prod.fst)
  -- 2: materialize dirEdgeArray W G -> s1
  let p2 : EMProg W M B (AuthIn W) (AuthIn W) :=
    EMProg.pure (fun inp : AuthIn W =>
      (inp, (inp.2.2.1, finOfNat W (numBlocks B (inp.1.val + 1)),
        inp.2.2.2.1, finOfNat W (numBlocks B inp.2.1.val), sl inp 1,
        (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first (AuthIn W))
    |>.comp (EMProg.pure Prod.fst)
  -- 3: relabel dirEdgeArray W G by rankArray W γ -> s2 (scratch s3, s4, s7)
  let p3 : EMProg W M B (AuthIn W) (AuthIn W) :=
    EMProg.pure (fun inp : AuthIn W =>
      (inp, (sl inp 1, sl inp 0, inp.1, inp.2.1, sl inp 3, sl inp 4, sl inp 7, sl inp 2)))
    |>.comp ((emRelabelDirEdges (W := W) (M := M) (B := B) hF6).first (AuthIn W))
    |>.comp (EMProg.pure Prod.fst)
  -- 4: run emVerifyUCO (prop_uco) on s2 (scratch s3, s4, s5)
  let p4 : EMProg W M B (AuthIn W) Bool :=
    EMProg.pure (fun inp : AuthIn W => (sl inp 2, inp.2.1, sl inp 3, sl inp 4, sl inp 5))
    |>.comp (emVerifyUCO (W := W) (M := M) (B := B) hF6)
    |>.comp (EMProg.pure Option.isNone)
  p1.comp (p2.comp (p3.comp p4))

/-- **Appendix Proposition (`main.tex:613-618`)**:
Authenticating any vertex ordering `γ = (v_0, ..., v_{n-1})` stored as `[(γ r, g1 r, g2 r, g3 r)]`
(including `ucoCertArray W n γ`) against `AdjRowRep W B G` takes
`≤ 45 * sortIO M B (n + 1 + 2 * m)` I/Os, returning `true ↔ IsUCO G γ` (and hence
`→ IsTriviallyPerfect G`). -/
theorem prop_auth_triviallyperfect {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : Fin n ≃ Fin n) (g1 g2 g3 : Fin n → ℕ)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    {ptrG edgeG certBase scrBase : Fin W}
    (hscrW : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjP : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrG.val ∨
      ptrG.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjE : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeG.val ∨
      edgeG.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    (hdisjC : certBase.val + numBlocks B n ≤ scrBase.val ∨
      scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ certBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrG.val edgeG.val)
    (hcert : DiskSlice cfg.disk B certBase.val
      ((List.finRange n).map fun r => mkElem W (γ r).val (g1 r) (g2 r) (g3 r))) :
    let inp : AuthIn W :=
      (⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ptrG, edgeG, certBase, scrBase)
    ∃ (ans : Bool) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emAuthTriviallyPerfect (W := W) (M := M) (B := B) hF6).Run inp cfg ans cfg' io ∧
      io ≤ 45 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      (ans = true ↔ IsUCO G γ) ∧
      (ans = true → IsTriviallyPerfect G) ∧
      (∀ a, a < scrBase.val ∨
        scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  set twoM := 2 * G.edgeFinset.card
  set N := n + 1 + twoM
  set Q := numBlocks B N
  have hqN_le : numBlocks B n ≤ Q := numBlocks_mono (by omega)
  have hqP_le : numBlocks B (n + 1) ≤ Q := numBlocks_mono (by omega)
  have hqM_le : numBlocks B twoM ≤ Q := numBlocks_mono (by omega)
  have hq2m_eq : numBlocks B (2 * G.edgeFinset.card) = numBlocks B twoM := rfl
  have hqMN_le : numBlocks B (twoM + n) ≤ Q := numBlocks_mono (by omega)
  have hq2mn_eq : numBlocks B (2 * G.edgeFinset.card + n) = numBlocks B (twoM + n) := rfl
  have hQ_eq : numBlocks B (n + 1 + 2 * G.edgeFinset.card) = Q := rfl
  have hscan_le_sort : scanIO B N ≤ sortIO M B N := scanIO_le_sortIO M B N
  let nF : Fin W := ⟨n, by omega⟩
  let mF : Fin W := ⟨twoM, by omega⟩
  let inp : AuthIn W := (nF, mF, ptrG, edgeG, certBase, scrBase)
  let slF (idx : ℕ) : Fin W := authSlot B nF mF scrBase idx
  have hsl_val : ∀ idx ≤ 7, (slF idx).val = scrBase.val + idx * (2 * Q) := fun idx hidx =>
    finOfNat_val (by
      change scrBase.val + idx * (2 * Q) < W
      have : idx * (2 * Q) ≤ 14 * Q := by nlinarith
      omega)
  have hfn_qP : finOfNat W (numBlocks B (n + 1)) =
      ⟨numBlocks B (n + 1), by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega))
  have hfn_qM : finOfNat W (numBlocks B twoM) =
      ⟨numBlocks B twoM, by have := numBlocks_le_self (B := B) (N := twoM) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := twoM) hB; omega))
  -- Step 1: certBase -> rankArray W γ at s0
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hrank₁, hpres₁⟩ :=
    emAuthCertToRank_run hB hF6 (by omega) γ g1 g2 g3
      (buf1 := slF 1) (bufScr := slF 7) (outBase := slF 0)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjC with h | h <;> [right; left] <;> omega)
      (by rw [hsl_val 0 (by omega), hsl_val 1 (by omega)]; left; omega)
      (by rw [hsl_val 1 (by omega), hsl_val 7 (by omega)]; right; omega)
      (by rw [hsl_val 0 (by omega), hsl_val 7 (by omega)]; left; omega)
      hwf hcert
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B G cfg₁.disk ptrG.val edgeG.val := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [ptrArray_length] at hj
      rw [hpres₁ _ (by rw [hsl_val 1 (by omega)]
                       rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 7 (by omega)]; rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 0 (by omega)]; rcases hdisjP with h | h <;> [right; left] <;> omega)]
      exact hrep.1 j (by rw [ptrArray_length]; exact hj)
    · rw [edgeArray_length] at hj
      rw [hpres₁ _ (by rw [hsl_val 1 (by omega)]
                       rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 7 (by omega)]; rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 0 (by omega)]; rcases hdisjE with h | h <;> [right; left] <;> omega)]
      exact hrep.2 j (by rw [edgeArray_length]; exact hj)
  -- Step 2: materialize dirEdgeArray W G -> s1
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdir₂, hpres₂⟩ :=
    emMaterializeDirEdges_run hB (by omega : 4 ≤ M / B) G hnmW (outBase := slF 1)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjP with h | h <;> [left; right] <;> omega)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjE with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrank₂ : DiskSlice cfg₂.disk B (slF 0).val (rankArray W γ) := by
    intro j hj; rw [← hrank₁ j hj]; rw [rankArray_length] at hj
    exact hpres₂ _ (by rw [hsl_val 0 (by omega), hsl_val 1 (by omega)]; left; omega)
  -- Step 3: relabel dirEdgeArray W G -> dirEdgeArray W (G.comap γ) at s2
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdir₃, hpres₃⟩ :=
    emRelabelDirEdges_run hB hF6 G γ (by omega)
      (dirBase := slF 1) (rankBase := slF 0) (buf1 := slF 3) (buf2 := slF 4)
      (bufScr := slF 7) (outBase := slF 2)
      (by dsimp only
          rw [hsl_val 0 (by omega), hsl_val 1 (by omega), hsl_val 2 (by omega),
              hsl_val 3 (by omega), hsl_val 4 (by omega), hsl_val 7 (by omega)]
          exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
            Or.inl (by omega), Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
            Or.inl (by omega)⟩)
      hwf₂ hdir₂ hrank₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  -- Step 4: run emVerifyUCO (prop_uco) on s2
  obtain ⟨res, cfg₄, io₄, hrun₄, hio₄, huco_iff, _, hpres₄⟩ :=
    prop_uco hB hF6 G γ (by omega) (by omega)
      (dirBase := slF 2) (bufFwd := slF 3) (bufScr := slF 4) (bufSort := slF 5)
      (by dsimp only
          rw [hsl_val 2 (by omega), hsl_val 3 (by omega), hsl_val 4 (by omega),
              hsl_val 5 (by omega)]
          exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩)
      hwf₃ hdir₃
  let ioTot := io₁ + (io₂ + (io₃ + io₄))
  have hio_bound : ioTot ≤ 45 * sortIO M B N := by
    have h1 : io₁ ≤ 8 * sortIO M B N := hio₁.trans (Nat.mul_le_mul_left 8 (sortIO_mono (by omega)))
    have h2 : io₂ ≤ 3 * scanIO B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₂
    have h3 : io₃ ≤ 20 * sortIO M B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₃
    have h4 : io₄ ≤ 9 * sortIO M B N := hio₄.trans (Nat.mul_le_mul_left 9 (sortIO_mono (by omega)))
    dsimp only [ioTot]; omega
  have hrun_all : (emAuthTriviallyPerfect (W := W) (M := M) (B := B) hF6).Run
      inp cfg res.isNone cfg₄ ioTot := by
    dsimp only [emAuthTriviallyPerfect]
    have hp1 : (EMProg.pure (fun inp : AuthIn W =>
        (inp, (inp.2.2.2.2.1, inp.1, authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 1,
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 7, authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 0)))
        |>.comp ((emAuthCertToRank (W := W) (M := M) (B := B) hF6).first (AuthIn W))
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg inp cfg₁ io₁ :=
      run_pure_first_fst hwf hrun₁
    have hp2 : (EMProg.pure (fun inp : AuthIn W =>
        (inp, (inp.2.2.1, finOfNat W (numBlocks B (inp.1.val + 1)),
          inp.2.2.2.1, finOfNat W (numBlocks B inp.2.1.val),
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 1,
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first (AuthIn W))
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₁ inp cfg₂ io₂ :=
      run_pure_first_fst hwf₁ (by dsimp only [inp, nF, mF]; rw [hfn_qP, hfn_qM]; exact hrun₂)
    have hp3 : (EMProg.pure (fun inp : AuthIn W =>
        (inp, (authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 1,
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 0, inp.1, inp.2.1,
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 3, authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 4,
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 7, authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 2)))
        |>.comp ((emRelabelDirEdges (W := W) (M := M) (B := B) hF6).first (AuthIn W))
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₂ inp cfg₃ io₃ :=
      run_pure_first_fst hwf₂ hrun₃
    have hp4 : (EMProg.pure (fun inp : AuthIn W =>
        (authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 2, inp.2.1,
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 3, authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 4,
          authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 5))
        |>.comp (emVerifyUCO (W := W) (M := M) (B := B) hF6)
        |>.comp (EMProg.pure Option.isNone)).Run inp cfg₃ res.isNone cfg₄ io₄ := by
      have h4a := EMProg.run_comp (io₁ := 0) (io₂ := io₄) hwf₃
        (EMProg.run_pure (fun inp : AuthIn W =>
          (authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 2, inp.2.1,
            authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 3, authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 4,
            authSlot B inp.1 inp.2.1 inp.2.2.2.2.2 5)) inp cfg₃) hrun₄
      simpa only [Nat.zero_add, Nat.add_zero] using
        EMProg.run_comp hwf₃ h4a (EMProg.run_pure Option.isNone res cfg₄)
    exact EMProg.run_comp hwf hp1
      (EMProg.run_comp hwf₁ hp2 (EMProg.run_comp hwf₂ hp3 hp4))
  have hans_iff : res.isNone = true ↔ IsUCO G γ := by
    rw [Option.isNone_iff_eq_none]; exact huco_iff
  refine ⟨res.isNone, cfg₄, ioTot, hrun_all, hio_bound, hans_iff,
    fun h => isTriviallyPerfect_of_isUCO (hans_iff.mp h), fun a ha => ?_⟩
  rw [hpres₄ a (by rw [hsl_val 3 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 4 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 5 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
      hpres₃ a (by rw [hsl_val 3 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 4 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 7 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 2 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
      hpres₂ a (by rw [hsl_val 1 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
      hpres₁ a (by rw [hsl_val 1 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 7 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 0 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)]

end Papers.arxiv_2210_13057
