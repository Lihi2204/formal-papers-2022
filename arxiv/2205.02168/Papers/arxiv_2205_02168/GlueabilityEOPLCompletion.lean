module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02168.GlueabilityEOPLBase

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `EOPL* ∉ FP^{dt}` and Completion Trees for `EOPL*` (Section 7.3)

Formalizes `not_inFPdt_eoplStarSeq` (`eoplStarSeq ∉ FP^{dt}`) and the three completion-tree
stages (`eoplStarCheckNode`, `eoplStarFollowUp`, `eoplStarFollowDown`) together with their depth
and partial-leaf specifications used to prove Lemma `lem:eopl-glue` in `Glueability.lean`.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section


/-! ## `eoplStarSeq ∉ FP^{dt}` (`main.tex:1763-1765`) -/

/-- **Direct corollary**: `eoplStarSeq ∉ FP^{dt}` (`main.tex:1763-1765`). -/
public theorem not_inFPdt_eoplStarSeq : ¬ InFPdt eoplStarSeq := by
  classical
  rintro ⟨_, C, k, hC⟩
  let A_big : ℕ := 10 * (C + 1) * 4 ^ k + 20
  obtain ⟨N₀, hN₀⟩ := exists_pow_gt_poly_log A_big (k + 1)
  let n := max N₀ 20
  let N := n + 1
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  obtain ⟨T_idx, hTd, hTsol⟩ := hC n
  let e : Fin (eoplStarSeq.inputLen n) ≃ EoPLStarVar N :=
    (Fintype.equivFin (EoPLStarVar N)).symm
  set d := T_idx.depth
  have hN_gt : A_big * (Nat.clog 2 N + 1) ^ (k + 1) < N := hN₀ N (by dsimp [N, n]; omega)
  have hd_room : 4 * d + 12 < N := by
    set B := Nat.clog 2 (eoplStarSeq.inputLen n + 2)
    have hcard : eoplStarSeq.inputLen n = N * N + 2 * N * N * ptrBits N := by
      simp [eoplStarSeq_inputLen, N, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin]
      ring
    have hB_le : B ≤ 4 * (Nat.clog 2 N + 1) := by
      have hNle : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (b := 2) (by decide) N
      have hpble : ptrBits N ≤ 2 * 2 ^ Nat.clog 2 N := by
        have : ptrBits N ≤ N + 1 :=
          (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
        have := Nat.two_pow_pos (Nat.clog 2 N); omega
      have h1 : eoplStarSeq.inputLen n + 2 ≤ 2 ^ (4 * (Nat.clog 2 N + 1)) := by
        rw [hcard]
        have hpos : 1 ≤ 2 ^ Nat.clog 2 N := Nat.two_pow_pos _
        have hsq : N * N ≤ 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N := Nat.mul_le_mul hNle hNle
        have hcu : 2 * N * N * ptrBits N ≤
            4 * (2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N) := by
          have := Nat.mul_le_mul hsq hpble; nlinarith
        have h3 : 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N =
            2 ^ (3 * Nat.clog 2 N) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h4 : 2 ^ (3 * Nat.clog 2 N) ≤ 2 ^ (4 * Nat.clog 2 N) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h5 : 2 ^ (4 * (Nat.clog 2 N + 1)) = 16 * 2 ^ (4 * Nat.clog 2 N) := by
          rw [mul_add, mul_one, pow_add]; ring
        nlinarith
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr h1
    set L := Nat.clog 2 N + 1
    have hL1 : 1 ≤ L := by omega
    have hd_L : d ≤ C * 4 ^ k * L ^ k := by
      calc d ≤ C * B ^ k := hTd
        _ ≤ C * (4 * L) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hB_le k)
        _ = C * 4 ^ k * L ^ k := by rw [mul_pow]; ring
    have hLk : L ^ k ≤ L ^ (k + 1) := Nat.pow_le_pow_right hL1 (by omega)
    have hL1' : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ hL1
    have h4d : 4 * d ≤ 4 * (C + 1) * 4 ^ k * L ^ (k + 1) := by
      have : C * 4 ^ k * L ^ k ≤ (C + 1) * 4 ^ k * L ^ (k + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hLk
      nlinarith
    dsimp only [A_big] at hN_gt; nlinarith
  let zN : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let r₀ : PartialAssign (EoPLStarVar N) := fun w =>
    match w with
    | Sum.inl u => if u.1.val ≤ d + 2 ∧ u.2 = zN then some true else none
    | Sum.inr (false, u, t) =>
      if u.1.val < d + 2 ∧ u.2 = zN then some (encodeOpt N (ptrBits N) (some zN) t) else none
    | Sum.inr (true, u, t) =>
      if 0 < u.1.val ∧ u.1.val ≤ d + 2 ∧ u.2 = zN then
        some (encodeOpt N (ptrBits N) (some zN) t)
      else none
  have hst₀ : EoPLStarAdvState N r₀ (d + 2) (d + 3) := {
    zeroActive := by simp [r₀, zN]
    activeRowLt := fun u hu => by
      dsimp only [r₀] at hu; split_ifs at hu with h; omega
    lowPredAssigned := fun u hu hne hlow t => by
      dsimp only [r₀] at hu ⊢
      split_ifs at hu with h
      · have hpos : 0 < u.1.val := by
          rcases hne with h1 | h2
          · exact Nat.pos_of_ne_zero h1
          · exact (h2 (congrArg Fin.val h.2)).elim
        have hc : 0 < u.1.val ∧ u.1.val ≤ d + 2 ∧ u.2 = zN := ⟨hpos, by omega, h.2⟩
        simp [hc]
    succComplete := fun u t₀ ht₀ => by
      dsimp only [r₀] at ht₀
      split_ifs at ht₀ with h
      · refine ⟨by simp [r₀, show u.1.val ≤ d + 2 by omega, h.2],
          fun hf => by simp [r₀, show u.1.val ≤ d + 2 by omega, h.2] at hf,
          fun _ => ?_⟩
        have hlt : u.1.val + 1 < N := by omega
        refine ⟨hlt, zN, fun t => by simp [r₀, h], fun x hx => ?_,
          by simp [r₀, show u.1.val + 1 ≤ d + 2 by omega],
          fun t => by dsimp only [r₀]; rw [ite_eq_left ⟨by omega, by omega, rfl⟩]; rfl,
          fun x hx => ?_⟩
        · simp only [eoplStarSucc_eq_decodeOpt]
          have hbf : (fun t => x (Sum.inr (false, u, t))) =
              fun t => encodeOpt N (ptrBits N) (some zN) t := funext fun t =>
            hx _ _ (by simp [r₀, h])
          rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N)]
        · simp only [eoplStarPred_eq_decodeOpt]
          have hbf : (fun t => x (Sum.inr (true, (⟨u.1.val + 1, hlt⟩, zN), t))) =
              fun t => encodeOpt N (ptrBits N) (some zN) t := funext fun t =>
            hx _ _ (by dsimp only [r₀]; rw [ite_eq_left ⟨by omega, by omega, rfl⟩])
          rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N), h.2]
      · simp at ht₀
    predComplete := fun u t₀ ht₀ => by
      dsimp only [r₀] at ht₀
      split_ifs at ht₀ with h
      · refine ⟨by simp [r₀, h.2.1, h.2.2],
          fun hf => by simp [r₀, h.2.1, h.2.2] at hf,
          fun _ _ => ?_⟩
        refine ⟨h.1, zN, fun t => by dsimp only [r₀]; rw [ite_eq_left h]; rfl, fun x hx => ?_,
          by simp [r₀, show u.1.val - 1 ≤ d + 2 by omega],
          fun t => by simp [r₀, show u.1.val - 1 < d + 2 by omega],
          fun x hx => ?_⟩
        · simp only [eoplStarPred_eq_decodeOpt]
          have hbf : (fun t => x (Sum.inr (true, u, t))) =
              fun t => encodeOpt N (ptrBits N) (some zN) t := funext fun t =>
            hx _ _ (by dsimp only [r₀]; rw [ite_eq_left h])
          rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N)]
        · simp only [eoplStarSucc_eq_decodeOpt]
          have hbf : (fun t => x (Sum.inr (false, (⟨u.1.val - 1, by omega⟩, zN), t))) =
              fun t => encodeOpt N (ptrBits N) (some zN) t := funext fun t =>
            hx _ _ (by simp [r₀, show u.1.val - 1 < d + 2 by omega])
          rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N), h.2.2]
      · simp at ht₀
  }
  have hcard₀ : (eoplStarTouched r₀).card ≤ d + 3 := by
    let emb : Fin (d + 3) → Fin N × Fin N := fun i => (⟨i.val, by omega⟩, zN)
    have hsub : eoplStarTouched r₀ ⊆ Finset.univ.image emb := by
      intro u hu
      rw [mem_eoplStarTouched] at hu
      have hle : u.1.val ≤ d + 2 ∧ u.2 = zN := by
        rcases hu with ha | ⟨t, hs⟩ | ⟨t, hp⟩
        · dsimp only [r₀] at ha
          split_ifs at ha with h <;> first | exact h | simp at ha
        · dsimp only [r₀] at hs
          split_ifs at hs with h <;> first | exact ⟨by omega, h.2⟩ | simp at hs
        · dsimp only [r₀] at hp
          split_ifs at hp with h <;> first | exact h.2 | simp at hp
      exact Finset.mem_image.mpr ⟨⟨u.1.val, by omega⟩, Finset.mem_univ _,
        Prod.ext (Fin.ext rfl) hle.2.symm⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  let T_raw : DecisionTree (EoPLStarVar N) (Fin N × Fin N) := dtRenameVars e T_idx
  have hT_raw_d : T_raw.depth ≤ d := by
    change (dtRenameVars e T_idx).depth ≤ T_idx.depth
    rw [depth_dtRenameVars]
  refine eoplStar_adversary_lb d T_raw r₀ (d + 2) (d + 3) hT_raw_d hst₀
    (by omega) le_rfl (by omega) fun x _ => ?_
  have hsol := hTsol (x ∘ e)
  change eoplStarRel ((x ∘ e) ∘ e.symm) (T_idx.eval (x ∘ e)) at hsol
  have hfun : (x ∘ e) ∘ e.symm = x := by funext v; simp
  rw [hfun] at hsol
  change eoplStarRel x ((dtRenameVars e T_idx).eval x)
  rw [eval_dtRenameVars]
  exact hsol

/-! ## Completion trees for `EOPL*` (`lem:eopl-glue`, `main.tex:1772-1791`) -/

/-- Decision tree querying an `m`-bit vector of variables in order. -/
@[expose] public def dtReadBitsEoPL {ι : Type*} :
    ∀ {m : ℕ}, (Fin m → ι) → DecisionTree ι (Fin m → Bool)
  | 0, _ => DecisionTree.leaf Fin.elim0
  | _ + 1, vars =>
    (DecisionTree.node (vars 0) (DecisionTree.leaf false) (DecisionTree.leaf true)).bind
      fun b0 => (dtReadBitsEoPL (fun t => vars t.succ)).map (Fin.cons b0)

public theorem depth_dtReadBitsEoPL_le {ι : Type*} :
    ∀ {m : ℕ} (vars : Fin m → ι), (dtReadBitsEoPL vars).depth ≤ m
  | 0, _ => by simp [dtReadBitsEoPL, DecisionTree.depth_leaf]
  | m + 1, vars => by
    unfold dtReadBitsEoPL
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := m) fun _ => ?_) ?_
    · rw [DecisionTree.depth_map]; exact depth_dtReadBitsEoPL_le (fun t => vars t.succ)
    · simp only [DecisionTree.depth_node, DecisionTree.depth_leaf]; omega

/-- Decision tree querying all pointer bits of `u` (predecessor if `isPred`, successor otherwise)
and passing the decoded `Option (Fin N)` to `cont`. -/
@[expose] public def dtReadPtrUnit {N : ℕ} (isPred : Bool) (u : Fin N × Fin N)
    (cont : Option (Fin N) → DecisionTree (EoPLStarVar N) Unit) :
    DecisionTree (EoPLStarVar N) Unit :=
  (dtReadBitsEoPL fun t : Fin (ptrBits N) => (Sum.inr (isPred, u, t) : EoPLStarVar N)).bind
    fun bs => cont (decodeOpt N bs)

public theorem depth_dtReadPtrUnit_le {N : ℕ} (isPred : Bool) (u : Fin N × Fin N)
    (cont : Option (Fin N) → DecisionTree (EoPLStarVar N) Unit) (d : ℕ)
    (hcont : ∀ opt, (cont opt).depth ≤ d) :
    (dtReadPtrUnit isPred u cont).depth ≤ ptrBits N + d := by
  unfold dtReadPtrUnit
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun _ => hcont _) ?_
  have h1 := depth_dtReadBitsEoPL_le
    (fun t : Fin (ptrBits N) => (Sum.inr (isPred, u, t) : EoPLStarVar N))
  omega

public theorem dtPartialLeavesAux_bind_eopl {N : ℕ} {β γ : Type*}
    (T₁ : DecisionTree (EoPLStarVar N) β)
    (f : β → DecisionTree (EoPLStarVar N) γ) (a₀ q : PartialAssign (EoPLStarVar N)) (c : γ) :
    (q, c) ∈ dtPartialLeavesAux a₀ (T₁.bind f) →
    ∃ a₁ b, (a₁, b) ∈ dtPartialLeavesAux a₀ T₁ ∧ (q, c) ∈ dtPartialLeavesAux a₁ (f b) := by
  induction T₁ generalizing a₀ with
  | leaf b =>
    intro hq
    exact ⟨a₀, b, by simp [dtPartialLeavesAux_leaf],
      by simpa [DecisionTree.bind] using hq⟩
  | node i l r ihl ihr =>
    intro hq
    simp only [DecisionTree.bind, dtPartialLeavesAux_node] at hq ⊢
    cases ha : a₀ i with
    | some d =>
      rw [ha] at hq
      cases d with
      | false => exact ihl a₀ hq
      | true => exact ihr a₀ hq
    | none =>
      rw [ha, List.mem_append] at hq
      rcases hq with hl | hr
      · obtain ⟨a₁, b, h1, h2⟩ := ihl _ hl
        exact ⟨a₁, b, List.mem_append.mpr (Or.inl h1), h2⟩
      · obtain ⟨a₁, b, h1, h2⟩ := ihr _ hr
        exact ⟨a₁, b, List.mem_append.mpr (Or.inr h1), h2⟩

public theorem dtPartialLeavesAux_map_eopl {N : ℕ} {β γ : Type*}
    (T : DecisionTree (EoPLStarVar N) β) (g : β → γ)
    (a a' : PartialAssign (EoPLStarVar N)) (c : γ) :
    (a', c) ∈ dtPartialLeavesAux a (T.map g) →
    ∃ b, (a', b) ∈ dtPartialLeavesAux a T ∧ c = g b := by
  induction T generalizing a with
  | leaf b =>
    intro h
    simp only [DecisionTree.map, dtPartialLeavesAux_leaf,
      List.mem_singleton, Prod.mk.injEq] at h
    exact ⟨b, by simp [dtPartialLeavesAux_leaf, h.1], h.2⟩
  | node i l r ihl ihr =>
    intro h
    simp only [DecisionTree.map, dtPartialLeavesAux_node] at h ⊢
    cases ha : a i with
    | some d =>
      rw [ha] at h
      cases d with
      | false => exact ihl a h
      | true => exact ihr a h
    | none =>
      rw [ha, List.mem_append] at h
      rcases h with hl | hr
      · obtain ⟨b, h1, h2⟩ := ihl _ hl
        exact ⟨b, List.mem_append.mpr (Or.inl h1), h2⟩
      · obtain ⟨b, h1, h2⟩ := ihr _ hr
        exact ⟨b, List.mem_append.mpr (Or.inr h1), h2⟩

public theorem dtPartialLeavesAux_readPtrUnit {N : ℕ} (isPred : Bool) (u : Fin N × Fin N)
    (cont : Option (Fin N) → DecisionTree (EoPLStarVar N) Unit)
    (acc q : PartialAssign (EoPLStarVar N)) :
    (q, ()) ∈ dtPartialLeavesAux acc (dtReadPtrUnit isPred u cont) →
    ∃ opt : Option (Fin N),
      (∀ t : Fin (ptrBits N), (q (Sum.inr (isPred, u, t))).isSome) ∧
      (∀ x : EoPLStarVar N → Bool, q.Extends x →
        (if isPred then eoplStarPred x u else eoplStarSucc x u) = opt) ∧
      ∃ acc₁ : PartialAssign (EoPLStarVar N),
        (∀ v b, acc v = some b → acc₁ v = some b) ∧
        (∀ v b, acc₁ v = some b → acc v = some b ∨ ∃ t, v = Sum.inr (isPred, u, t)) ∧
        (∀ t, (acc₁ (Sum.inr (isPred, u, t))).isSome) ∧
        (∀ x, acc₁.Extends x → (if isPred then eoplStarPred x u else eoplStarSucc x u) = opt) ∧
        (q, ()) ∈ dtPartialLeavesAux acc₁ (cont opt) := by
  intro hq
  unfold dtReadPtrUnit at hq
  obtain ⟨a₁, bs, ha₁, hq_cont⟩ := dtPartialLeavesAux_bind_eopl _ _ acc q () hq
  have hcomb : ∀ {m : ℕ} (vars : Fin m → EoPLStarVar N) (a₀ a₁ : PartialAssign (EoPLStarVar N))
      (bs : Fin m → Bool),
      (a₁, bs) ∈ dtPartialLeavesAux a₀ (dtReadBitsEoPL vars) →
      (∀ v b, a₀ v = some b → a₁ v = some b) ∧
      (∀ v b, a₁ v = some b → a₀ v = some b ∨ ∃ t, v = vars t) ∧
      (∀ t : Fin m, a₁ (vars t) = some (bs t)) := by
    intro m
    induction m with
    | zero =>
      intro vars a₀ a₁ bs h
      simp only [dtReadBitsEoPL, dtPartialLeavesAux_leaf,
        List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact ⟨fun _ _ h => h, fun _ _ h => Or.inl h, fun t => Fin.elim0 t⟩
    | succ m ih =>
      intro vars a₀ a₁ bs h
      unfold dtReadBitsEoPL at h
      obtain ⟨a_mid, b0, h0, hrest⟩ := dtPartialLeavesAux_bind_eopl _ _ a₀ a₁ bs h
      obtain ⟨bs', hbs', hcons_eq⟩ := dtPartialLeavesAux_map_eopl _ _ a_mid a₁ bs hrest
      obtain ⟨hsub_r, htouch_r, hbits_r⟩ := ih (fun t => vars t.succ) a_mid a₁ bs' hbs'
      have h0_spec : (∀ v b, a₀ v = some b → a_mid v = some b) ∧
          (∀ v b, a_mid v = some b → a₀ v = some b ∨ v = vars 0) ∧
          a_mid (vars 0) = some b0 := by
        simp only [dtPartialLeavesAux_leaf, dtPartialLeavesAux_node] at h0
        cases ha : a₀ (vars 0) with
        | some d =>
          rw [ha] at h0
          cases d <;>
            (simp only [List.mem_singleton, Prod.mk.injEq] at h0;
             rcases h0 with ⟨rfl, rfl⟩;
             exact ⟨fun _ _ h => h, fun _ _ h => Or.inl h, ha⟩)
        | none =>
          rw [ha, List.mem_append] at h0
          simp only [List.mem_singleton, Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            refine ⟨fun v b hv => ?_, fun v b hv => ?_, by simp⟩
          · have hne : v ≠ vars 0 := fun h => by subst h; rw [ha] at hv; cases hv
            simp [Function.update, hne, hv]
          · by_cases hveq : v = vars 0
            · exact Or.inr hveq
            · exact Or.inl (by simpa [Function.update, hveq] using hv)
          · have hne : v ≠ vars 0 := fun h => by subst h; rw [ha] at hv; cases hv
            simp [Function.update, hne, hv]
          · by_cases hveq : v = vars 0
            · exact Or.inr hveq
            · exact Or.inl (by simpa [Function.update, hveq] using hv)
      refine ⟨fun v b hv => hsub_r v b (h0_spec.1 v b hv), fun v b hv => ?_, fun t => ?_⟩
      · rcases htouch_r v b hv with hm | ⟨t, rfl⟩
        · rcases h0_spec.2.1 v b hm with h' | rfl
          · exact Or.inl h'
          · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨t.succ, rfl⟩
      · rw [hcons_eq]
        refine Fin.cases ?_ (fun t' => ?_) t
        · simp only [Fin.cons_zero]; exact hsub_r _ _ h0_spec.2.2
        · simp only [Fin.cons_succ]; exact hbits_r t'
  obtain ⟨hsub1, htouch1, hbits1⟩ := hcomb (fun t => Sum.inr (isPred, u, t)) acc a₁ bs ha₁
  have hsub_q := (dtPartialLeavesAux_eval (cont (decodeOpt N bs)) a₁ hq_cont).1
  have hdec : ∀ (p : PartialAssign (EoPLStarVar N)),
      (∀ t, p (Sum.inr (isPred, u, t)) = some (bs t)) →
      ∀ x, p.Extends x → (if isPred then eoplStarPred x u else eoplStarSucc x u) = decodeOpt N bs :=
    fun p hp x hx => by
      cases isPred with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [eoplStarSucc_eq_decodeOpt]; congr 1; funext t; exact hx _ _ (hp t)
      | true =>
        simp only [↓reduceIte]
        simp only [eoplStarPred_eq_decodeOpt]; congr 1; funext t; exact hx _ _ (hp t)
  refine ⟨decodeOpt N bs, fun t => by simp [hsub_q _ _ (hbits1 t)],
    hdec q (fun t => hsub_q _ _ (hbits1 t)), a₁, hsub1, htouch1,
    fun t => by simp [hbits1 t], hdec a₁ hbits1, hq_cont⟩

public theorem dtPartialLeavesAux_node_step {N : ℕ} (v : EoPLStarVar N)
    (l r : DecisionTree (EoPLStarVar N) Unit) (a₀ q : PartialAssign (EoPLStarVar N)) :
    (q, ()) ∈ dtPartialLeavesAux a₀ (DecisionTree.node v l r) →
    ∃ b : Bool, ∃ a₁ : PartialAssign (EoPLStarVar N),
      (∀ w c, a₀ w = some c → a₁ w = some c) ∧
      (∀ w c, a₁ w = some c → a₀ w = some c ∨ w = v) ∧
      a₁ v = some b ∧ q v = some b ∧
      (q, ()) ∈ dtPartialLeavesAux a₁ (if b then r else l) := by
  intro hq
  simp only [dtPartialLeavesAux_node] at hq
  cases ha : a₀ v with
  | some b =>
    rw [ha] at hq
    cases b with
    | false =>
      have hsub := (dtPartialLeavesAux_eval l a₀ hq).1
      exact ⟨false, a₀, fun _ _ h => h, fun _ _ h => Or.inl h, ha, hsub _ _ ha, hq⟩
    | true =>
      have hsub := (dtPartialLeavesAux_eval r a₀ hq).1
      exact ⟨true, a₀, fun _ _ h => h, fun _ _ h => Or.inl h, ha, hsub _ _ ha, hq⟩
  | none =>
    rw [ha, List.mem_append] at hq
    rcases hq with hl | hr
    · have hsub := (dtPartialLeavesAux_eval l _ hl).1
      refine ⟨false, Function.update a₀ v (some false), fun w c hw => ?_, fun w c hw => ?_,
        by simp, hsub _ _ (by simp), hl⟩
      · have hne : w ≠ v := fun h => by subst h; rw [ha] at hw; cases hw
        simp [Function.update, hne, hw]
      · by_cases hweq : w = v
        · exact Or.inr hweq
        · exact Or.inl (by simpa [Function.update, hweq] using hw)
    · have hsub := (dtPartialLeavesAux_eval r _ hr).1
      refine ⟨true, Function.update a₀ v (some true), fun w c hw => ?_, fun w c hw => ?_,
        by simp, hsub _ _ (by simp), hr⟩
      · have hne : w ≠ v := fun h => by subst h; rw [ha] at hw; cases hw
        simp [Function.update, hne, hw]
      · by_cases hweq : w = v
        · exact Or.inr hweq
        · exact Or.inl (by simpa [Function.update, hweq] using hw)

/-- Stage 1 tree for a single node `u`: query `a_u`, `s_u`, `p_u`; if `a_u = true`, query `a` and
`p` at `s_u` (if `u.1 + 1 < N`) and query `a` and `s` at `p_u` (if `0 < u.1`). -/
@[expose] public def eoplStarCheckNode {N : ℕ} (u : Fin N × Fin N) :
    DecisionTree (EoPLStarVar N) Unit :=
  DecisionTree.node (Sum.inl u)
    (dtReadPtrUnit false u fun _ => dtReadPtrUnit true u fun _ => DecisionTree.leaf ())
    (dtReadPtrUnit false u fun optS =>
      dtReadPtrUnit true u fun optP =>
        let stepPred : DecisionTree (EoPLStarVar N) Unit :=
          match optP with
          | none => DecisionTree.leaf ()
          | some c =>
            if hpos : 0 < u.1.val then
              let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
              DecisionTree.node (Sum.inl prv)
                (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
                (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
            else DecisionTree.leaf ()
        match optS with
        | none => stepPred
        | some c =>
          if hlt : u.1.val + 1 < N then
            let nxt : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, c)
            DecisionTree.node (Sum.inl nxt)
              (dtReadPtrUnit true nxt fun _ => stepPred)
              (dtReadPtrUnit true nxt fun _ => stepPred)
          else stepPred)

public theorem depth_eoplStarCheckNode_le {N : ℕ} (u : Fin N × Fin N) :
    (eoplStarCheckNode u).depth ≤ 4 * ptrBits N + 3 := by
  unfold eoplStarCheckNode
  rw [DecisionTree.depth_node]
  have hl : (dtReadPtrUnit false u fun _ =>
      dtReadPtrUnit true u fun _ => DecisionTree.leaf ()).depth ≤ 2 * ptrBits N := by
    refine le_trans (depth_dtReadPtrUnit_le false u _ (ptrBits N) fun _ => ?_) (by omega)
    exact le_trans (depth_dtReadPtrUnit_le true u _ 0
      (fun _ => by simp [DecisionTree.depth_leaf])) (by omega)
  have hsp : ∀ optP : Option (Fin N),
      (match optP with
        | none => DecisionTree.leaf ()
        | some c =>
          if hpos : 0 < u.1.val then
            let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
            DecisionTree.node (Sum.inl prv)
              (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
              (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
          else DecisionTree.leaf ()).depth ≤ ptrBits N + 1 := fun optP => by
    cases optP with
    | none => simp [DecisionTree.depth_leaf]
    | some c =>
      split_ifs with hpos
      · rw [DecisionTree.depth_node]
        have hd := depth_dtReadPtrUnit_le false (⟨u.1.val - 1, by omega⟩, c)
          (fun _ => DecisionTree.leaf ()) 0 (fun _ => by simp [DecisionTree.depth_leaf])
        omega
      · simp [DecisionTree.depth_leaf]
  have hr : (dtReadPtrUnit false u fun optS =>
      dtReadPtrUnit true u fun optP =>
        let stepPred : DecisionTree (EoPLStarVar N) Unit :=
          match optP with
          | none => DecisionTree.leaf ()
          | some c =>
            if hpos : 0 < u.1.val then
              let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
              DecisionTree.node (Sum.inl prv)
                (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
                (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
            else DecisionTree.leaf ()
        match optS with
        | none => stepPred
        | some c =>
          if hlt : u.1.val + 1 < N then
            let nxt : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, c)
            DecisionTree.node (Sum.inl nxt)
              (dtReadPtrUnit true nxt fun _ => stepPred)
              (dtReadPtrUnit true nxt fun _ => stepPred)
          else stepPred).depth ≤ 4 * ptrBits N + 2 := by
    refine le_trans (depth_dtReadPtrUnit_le false u _ (3 * ptrBits N + 2) fun optS => ?_) (by omega)
    refine le_trans (depth_dtReadPtrUnit_le true u _ (2 * ptrBits N + 2) fun optP => ?_) (by omega)
    dsimp only
    let stepPred : DecisionTree (EoPLStarVar N) Unit :=
      match optP with
      | none => DecisionTree.leaf ()
      | some c =>
        if hpos : 0 < u.1.val then
          let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
          DecisionTree.node (Sum.inl prv)
            (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
            (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
        else DecisionTree.leaf ()
    cases optS with
    | none => exact le_trans (hsp optP) (by omega)
    | some c =>
      dsimp only
      by_cases hlt : u.1.val + 1 < N
      · rw [dite_eq_left hlt, DecisionTree.depth_node]
        have hd := depth_dtReadPtrUnit_le true (⟨u.1.val + 1, hlt⟩, c)
          (fun _ => stepPred) (ptrBits N + 1) (fun _ => hsp optP)
        dsimp only [stepPred] at hd
        omega
      · rw [dite_eq_right hlt]; exact le_trans (hsp optP) (by omega)
  omega

/-- Leaf specification of `eoplStarCheckNode u`. -/
public theorem eoplStarCheckNode_leaf_spec {N : ℕ} (u : Fin N × Fin N)
    (a₀ q : PartialAssign (EoPLStarVar N))
    (hq : (q, ()) ∈ dtPartialLeavesAux a₀ (eoplStarCheckNode u)) :
    (∀ v b, a₀ v = some b → q v = some b) ∧
    (q (Sum.inl u)).isSome ∧
    (∀ t, (q (Sum.inr (false, u, t))).isSome) ∧
    (∀ t, (q (Sum.inr (true, u, t))).isSome) ∧
    (∃ optS optP,
      (∀ x, q.Extends x → eoplStarSucc x u = optS ∧ eoplStarPred x u = optP) ∧
      (q (Sum.inl u) = some true →
        (∀ (hlt : u.1.val + 1 < N) (c : Fin N), optS = some c →
          (q (Sum.inl (⟨u.1.val + 1, hlt⟩, c))).isSome ∧
          (∀ t, (q (Sum.inr (true, (⟨u.1.val + 1, hlt⟩, c), t))).isSome) ∧
          (∃ optPn, ∀ x, q.Extends x → eoplStarPred x (⟨u.1.val + 1, hlt⟩, c) = optPn)) ∧
        (∀ (hpos : 0 < u.1.val) (c : Fin N), optP = some c →
          (q (Sum.inl (⟨u.1.val - 1, by omega⟩, c))).isSome ∧
          (∀ t, (q (Sum.inr (false, (⟨u.1.val - 1, by omega⟩, c), t))).isSome) ∧
          (∃ optSp, ∀ x, q.Extends x → eoplStarSucc x (⟨u.1.val - 1, by omega⟩, c) = optSp))) ∧
      (∀ v b, q v = some b →
        a₀ v = some b ∨
        v = Sum.inl u ∨
        (∃ t, v = Sum.inr (false, u, t)) ∨
        (∃ t, v = Sum.inr (true, u, t)) ∨
        (∃ (hlt : u.1.val + 1 < N) (c : Fin N),
          q (Sum.inl u) = some true ∧ optS = some c ∧
          (v = Sum.inl (⟨u.1.val + 1, hlt⟩, c) ∨
            ∃ t, v = Sum.inr (true, (⟨u.1.val + 1, hlt⟩, c), t))) ∨
        (∃ (hpos : 0 < u.1.val) (c : Fin N),
          q (Sum.inl u) = some true ∧ optP = some c ∧
          (v = Sum.inl (⟨u.1.val - 1, by omega⟩, c) ∨
            ∃ t, v = Sum.inr (false, (⟨u.1.val - 1, by omega⟩, c), t))))) := by
  have hsub_all := (dtPartialLeavesAux_eval (eoplStarCheckNode u) a₀ hq).1
  obtain ⟨bu, a₁, h01, ht01, ha1u, hqu, hq1⟩ := dtPartialLeavesAux_node_step (Sum.inl u) _ _ a₀ q hq
  cases bu with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hq1
    obtain ⟨optS, hqs, hxs, a₂, h12, ht12, _, _, hq2⟩ :=
      dtPartialLeavesAux_readPtrUnit false u _ a₁ q hq1
    obtain ⟨optP, hqp, hxp, a₃, h23, ht23, _, _, hq3⟩ :=
      dtPartialLeavesAux_readPtrUnit true u _ a₂ q hq2
    simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
      Prod.mk.injEq] at hq3
    have hqa3 : q = a₃ := hq3.1
    refine ⟨hsub_all, by simp [hqu], hqs, hqp, optS, optP,
      fun x hx => ⟨by simpa using hxs x hx, by simpa using hxp x hx⟩,
      (fun ht => by rw [hqu] at ht; cases ht), fun v b hv => ?_⟩
    rw [hqa3] at hv
    rcases ht23 v b hv with h2 | ⟨t, rfl⟩
    · rcases ht12 v b h2 with h1 | ⟨t, rfl⟩
      · rcases ht01 v b h1 with h0 | rfl
        · exact Or.inl h0
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))
  | true =>
    simp only [↓reduceIte] at hq1
    obtain ⟨optS, hqs, hxs, a₂, h12, ht12, _, _, hq2⟩ :=
      dtPartialLeavesAux_readPtrUnit false u _ a₁ q hq1
    obtain ⟨optP, hqp, hxp, a₃, h23, ht23, _, _, hq3⟩ :=
      dtPartialLeavesAux_readPtrUnit true u _ a₂ q hq2
    -- Analyze `stepPred` from any intermediate assignment `a_mid`.
    let stepPred (oP : Option (Fin N)) : DecisionTree (EoPLStarVar N) Unit :=
      match oP with
      | none => DecisionTree.leaf ()
      | some c =>
        if hpos : 0 < u.1.val then
          let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
          DecisionTree.node (Sum.inl prv)
            (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
            (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ())
        else DecisionTree.leaf ()
    have hsp_spec : ∀ (oP : Option (Fin N)) (a_mid),
        (q, ()) ∈ dtPartialLeavesAux a_mid (stepPred oP) →
        (∀ (hpos : 0 < u.1.val) (c : Fin N), oP = some c →
          (q (Sum.inl (⟨u.1.val - 1, by omega⟩, c))).isSome ∧
          (∀ t, (q (Sum.inr (false, (⟨u.1.val - 1, by omega⟩, c), t))).isSome) ∧
          (∃ optSp, ∀ x, q.Extends x → eoplStarSucc x (⟨u.1.val - 1, by omega⟩, c) = optSp)) ∧
        (∀ v b, q v = some b → a_mid v = some b ∨
          ∃ (hpos : 0 < u.1.val) (c : Fin N), oP = some c ∧
            (v = Sum.inl (⟨u.1.val - 1, by omega⟩, c) ∨
              ∃ t, v = Sum.inr (false, (⟨u.1.val - 1, by omega⟩, c), t))) := by
      intro oP a_mid hqm
      cases oP with
      | none =>
        simp only [stepPred, dtPartialLeavesAux_leaf, List.mem_singleton,
          Prod.mk.injEq] at hqm
        exact ⟨(fun _ _ hc => by cases hc), fun v b hv => Or.inl (hqm.1 ▸ hv)⟩
      | some c =>
        dsimp only [stepPred] at hqm
        by_cases hpos : 0 < u.1.val
        · rw [dite_eq_left hpos] at hqm
          let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
          obtain ⟨bp, a₄, _, ht4, _, hqp_a, hq4⟩ :=
            dtPartialLeavesAux_node_step (Sum.inl prv) _ _ a_mid q hqm
          have hq4' : (q, ()) ∈
              dtPartialLeavesAux a₄ (dtReadPtrUnit false prv fun _ => DecisionTree.leaf ()) := by
            cases bp with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hq4; exact hq4
            | true => simp only [↓reduceIte] at hq4; exact hq4
          obtain ⟨optSp, hqsp, hxsp, a₅, _, ht5, _, _, hq5⟩ :=
            dtPartialLeavesAux_readPtrUnit false prv _ a₄ q hq4'
          simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
            Prod.mk.injEq] at hq5
          refine ⟨fun hpos' c' hc' => ?_, fun v b hv => ?_⟩
          · have hce : c' = c := (Option.some.inj hc').symm
            subst hce
            have hqp' : q (Sum.inl (⟨u.1.val - 1, by omega⟩, c')) = some bp := hqp_a
            exact ⟨by rw [hqp']; rfl, hqsp, optSp, fun x hx => by simpa using hxsp x hx⟩
          · rw [hq5.1] at hv
            rcases ht5 v b hv with h4 | ⟨t, rfl⟩
            · rcases ht4 v b h4 with hm | rfl
              · exact Or.inl hm
              · exact Or.inr ⟨hpos, c, rfl, Or.inl rfl⟩
            · exact Or.inr ⟨hpos, c, rfl, Or.inr ⟨t, rfl⟩⟩
        · rw [dite_eq_right hpos] at hqm
          simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
            Prod.mk.injEq] at hqm
          exact ⟨fun hpos' _ _ => (hpos hpos').elim, fun v b hv => Or.inl (hqm.1 ▸ hv)⟩
    have hback_a3 : ∀ v b, a₃ v = some b →
        a₀ v = some b ∨ v = Sum.inl u ∨
        (∃ t, v = Sum.inr (false, u, t)) ∨ (∃ t, v = Sum.inr (true, u, t)) := by
      intro v b hv
      rcases ht23 v b hv with h2 | ⟨t, rfl⟩
      · rcases ht12 v b h2 with h1 | ⟨t, rfl⟩
        · rcases ht01 v b h1 with h0 | rfl
          · exact Or.inl h0
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))
    -- Now analyze `optS` step followed by `stepPred`.
    cases hos : optS with
    | none =>
      rw [hos] at hq3; dsimp only at hq3
      obtain ⟨hp_spec, htouch_p⟩ := hsp_spec optP a₃ hq3
      refine ⟨hsub_all, by simp [hqu], hqs, hqp, none, optP,
        fun x hx => ⟨by simpa [hos] using hxs x hx, by simpa using hxp x hx⟩,
        fun _ => ⟨(fun _ _ hc => by cases hc), hp_spec⟩, fun v b hv => ?_⟩
      rcases htouch_p v b hv with h3 | ⟨hpos, c, hc, hv'⟩
      · rcases hback_a3 v b h3 with h0 | h1 | h2 | h3'
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpos, c, hqu, hc, hv'⟩))))
    | some c =>
      rw [hos] at hq3; dsimp only at hq3
      by_cases hlt : u.1.val + 1 < N
      · rw [dite_eq_left hlt] at hq3
        let nxt : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, c)
        obtain ⟨bn, a₄, _, ht4, _, hqn_a, hq4⟩ :=
          dtPartialLeavesAux_node_step (Sum.inl nxt) _ _ a₃ q hq3
        have hq4' : (q, ()) ∈
            dtPartialLeavesAux a₄ (dtReadPtrUnit true nxt fun _ => stepPred optP) := by
          cases bn with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hq4; exact hq4
          | true => simp only [↓reduceIte] at hq4; exact hq4
        obtain ⟨optPn, hqpn, hxpn, a₅, _, ht5, _, _, hq5⟩ :=
          dtPartialLeavesAux_readPtrUnit true nxt _ a₄ q hq4'
        obtain ⟨hp_spec, htouch_p⟩ := hsp_spec optP a₅ hq5
        refine ⟨hsub_all, by simp [hqu], hqs, hqp, some c, optP,
          fun x hx => ⟨by simpa [hos] using hxs x hx, by simpa using hxp x hx⟩,
          fun _ => ⟨fun hlt' c' hc' => ?_, hp_spec⟩, fun v b hv => ?_⟩
        · have hce : c' = c := (Option.some.inj hc').symm
          subst hce
          have hqn' : q (Sum.inl (⟨u.1.val + 1, hlt'⟩, c')) = some bn := hqn_a
          exact ⟨by rw [hqn']; rfl, hqpn, optPn, fun x hx => by simpa using hxpn x hx⟩
        · rcases htouch_p v b hv with h5 | ⟨hpos, cp, hcp, hv'⟩
          · rcases ht5 v b h5 with h4 | ⟨t, rfl⟩
            · rcases ht4 v b h4 with h3 | rfl
              · rcases hback_a3 v b h3 with h0 | h1 | h2 | h3'
                · exact Or.inl h0
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr (Or.inl h2))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, c, hqu, rfl, Or.inl rfl⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, c, hqu, rfl, Or.inr ⟨t, rfl⟩⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpos, cp, hqu, hcp, hv'⟩))))
      · rw [dite_eq_right hlt] at hq3
        obtain ⟨hp_spec, htouch_p⟩ := hsp_spec optP a₃ hq3
        refine ⟨hsub_all, by simp [hqu], hqs, hqp, some c, optP,
          fun x hx => ⟨by simpa [hos] using hxs x hx, by simpa using hxp x hx⟩,
          fun _ => ⟨fun hlt' _ _ => (hlt hlt').elim, hp_spec⟩, fun v b hv => ?_⟩
        rcases htouch_p v b hv with h3 | ⟨hpos, cp, hcp, hv'⟩
        · rcases hback_a3 v b h3 with h0 | h1 | h2 | h3'
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpos, cp, hqu, hcp, hv'⟩))))

/-- Stage 2 upward path-following tree from `cur` with fuel `fuel`: while `cur ≠ (0, 0)` and
`a_cur = true`, query `p_cur`, step to `prv = (cur.1 - 1, c)`, query `a_prv` and `s_prv`, and
recurse on `prv` with `fuel - 1`. -/
@[expose] public def eoplStarFollowUp {N : ℕ} :
    ℕ → Fin N × Fin N → DecisionTree (EoPLStarVar N) Unit
  | 0, _ => DecisionTree.leaf ()
  | fuel + 1, cur =>
    if _ : cur.1.val = 0 ∧ cur.2.val = 0 then DecisionTree.leaf ()
    else
      DecisionTree.node (Sum.inl cur)
        (DecisionTree.leaf ())
        (dtReadPtrUnit true cur fun optP =>
          match optP with
          | none => DecisionTree.leaf ()
          | some c =>
            if hpos : 0 < cur.1.val then
              let prv : Fin N × Fin N := (⟨cur.1.val - 1, by omega⟩, c)
              DecisionTree.node (Sum.inl prv)
                (DecisionTree.leaf ())
                (dtReadPtrUnit false prv fun _ => eoplStarFollowUp fuel prv)
            else DecisionTree.leaf ())

public theorem eoplStarFollowUp_succ {N : ℕ} (fuel : ℕ) (cur : Fin N × Fin N) :
    eoplStarFollowUp (fuel + 1) cur =
      if _ : cur.1.val = 0 ∧ cur.2.val = 0 then DecisionTree.leaf ()
      else
        DecisionTree.node (Sum.inl cur)
          (DecisionTree.leaf ())
          (dtReadPtrUnit true cur fun optP =>
            match optP with
            | none => DecisionTree.leaf ()
            | some c =>
              if hpos : 0 < cur.1.val then
                let prv : Fin N × Fin N := (⟨cur.1.val - 1, by omega⟩, c)
                DecisionTree.node (Sum.inl prv)
                  (DecisionTree.leaf ())
                  (dtReadPtrUnit false prv fun _ => eoplStarFollowUp fuel prv)
              else DecisionTree.leaf ()) := rfl

public theorem depth_eoplStarFollowUp_le {N : ℕ} :
    ∀ (fuel : ℕ) (cur : Fin N × Fin N),
      (eoplStarFollowUp fuel cur).depth ≤ fuel * (2 * ptrBits N + 2)
  | 0, _ => by simp [eoplStarFollowUp, DecisionTree.depth_leaf]
  | fuel + 1, cur => by
    unfold eoplStarFollowUp
    by_cases h00 : cur.1.val = 0 ∧ cur.2.val = 0
    · rw [dite_eq_left h00]; simp [DecisionTree.depth_leaf]
    · rw [dite_eq_right h00, DecisionTree.depth_node, DecisionTree.depth_leaf]
      have h1 := depth_dtReadPtrUnit_le true cur
        (fun optP => match optP with
          | none => DecisionTree.leaf ()
          | some c =>
            if hpos : 0 < cur.1.val then
              let prv : Fin N × Fin N := (⟨cur.1.val - 1, by omega⟩, c)
              DecisionTree.node (Sum.inl prv) (DecisionTree.leaf ())
                (dtReadPtrUnit false prv fun _ => eoplStarFollowUp fuel prv)
            else DecisionTree.leaf ())
        (ptrBits N + 1 + fuel * (2 * ptrBits N + 2))
        (fun optP => by
          cases optP with
          | none => simp [DecisionTree.depth_leaf]
          | some c =>
            dsimp only
            by_cases hpos : 0 < cur.1.val
            · rw [dite_eq_left hpos, DecisionTree.depth_node, DecisionTree.depth_leaf]
              let prv : Fin N × Fin N := (⟨cur.1.val - 1, by omega⟩, c)
              have h2 := depth_dtReadPtrUnit_le false prv
                (fun _ => eoplStarFollowUp fuel prv) (fuel * (2 * ptrBits N + 2))
                (fun _ => depth_eoplStarFollowUp_le fuel prv)
              dsimp only [prv] at h2
              omega
            · rw [dite_eq_right hpos]; simp [DecisionTree.depth_leaf])
      have : (fuel + 1) * (2 * ptrBits N + 2) = 2 * ptrBits N + 2 + fuel * (2 * ptrBits N + 2) := by
        ring
      omega

/-- Exact specification of `eoplStarFollowUp fuel cur` on any non-witnessing super-assignment `q`:
every active node reached (with row `≤ cur.1 ≤ fuel`) has `p` assigned, and every newly assigned
`s`/`p`/`a` satisfies the matched-edge invariants of `EoPLStarAdvState`. -/
public theorem eoplStarFollowUp_spec {N : ℕ} [NeZero N] :
    ∀ (fuel : ℕ) (cur : Fin N × Fin N) (a₀ a_end q : PartialAssign (EoPLStarVar N)),
      cur.1.val ≤ fuel →
      (a_end, ()) ∈ dtPartialLeavesAux a₀ (eoplStarFollowUp fuel cur) →
      (∀ v b, a_end v = some b → q v = some b) →
      ¬ q.Witnessing (eoplStarProblem N) →
      (∀ v b, a₀ v = some b → a_end v = some b) ∧
      -- Every newly active node `w` (or `cur` if active) has row `≤ cur.1` and (if `≠ (0,0)`)
      -- has all bits of `p_w` assigned in `a_end`.
      (a_end (Sum.inl cur) = some true → (cur.1.val ≠ 0 ∨ cur.2.val ≠ 0) →
        ∀ t, (a_end (Sum.inr (true, cur, t))).isSome) ∧
      (∀ w, a₀ (Sum.inl w) ≠ some true → a_end (Sum.inl w) = some true →
        w.1.val ≤ cur.1.val ∧
        ((w.1.val ≠ 0 ∨ w.2.val ≠ 0) → ∀ t, (a_end (Sum.inr (true, w, t))).isSome)) ∧
      -- Every newly assigned `s_w` bit is completely matched with an active successor `u'`.
      (∀ w t₀, a₀ (Sum.inr (false, w, t₀)) = none → (a_end (Sum.inr (false, w, t₀))).isSome →
        ∃ (hlt : w.1.val + 1 < N) (c : Fin N),
          a_end (Sum.inl w) = some true ∧
          (∀ t, (a_end (Sum.inr (false, w, t))).isSome) ∧
          (∀ x, q.Extends x → eoplStarSucc x w = some c) ∧
          a_end (Sum.inl (⟨w.1.val + 1, hlt⟩, c)) = some true ∧
          (∀ t, (a_end (Sum.inr (true, (⟨w.1.val + 1, hlt⟩, c), t))).isSome) ∧
          (∀ x, q.Extends x → eoplStarPred x (⟨w.1.val + 1, hlt⟩, c) = some w.2)) ∧
      -- Every newly assigned `p_w` bit is completely matched with an active predecessor `prv`.
      (∀ w t₀, a₀ (Sum.inr (true, w, t₀)) = none → (a_end (Sum.inr (true, w, t₀))).isSome →
        w.1.val ≤ cur.1.val ∧
        (w.1.val ≠ 0 ∨ w.2.val ≠ 0) ∧
        ∃ (hpos : 0 < w.1.val) (c : Fin N),
          a_end (Sum.inl w) = some true ∧
          (∀ t, (a_end (Sum.inr (true, w, t))).isSome) ∧
          (∀ x, q.Extends x → eoplStarPred x w = some c) ∧
          a_end (Sum.inl (⟨w.1.val - 1, by omega⟩, c)) = some true ∧
          (∀ t, (a_end (Sum.inr (false, (⟨w.1.val - 1, by omega⟩, c), t))).isSome) ∧
          (∀ x, q.Extends x → eoplStarSucc x (⟨w.1.val - 1, by omega⟩, c) = some w.2))
  | 0, cur, a₀, a_end, q, hle, hmem, hsubq, hnw => by
    simp only [eoplStarFollowUp, dtPartialLeavesAux, List.mem_singleton, Prod.mk.injEq] at hmem
    have hae : a_end = a₀ := hmem.1
    subst hae
    refine ⟨fun _ _ h => h, fun hact hne => ?_, fun w h0 h1 => (h0 h1).elim,
      fun w t₀ h0 h1 => by rw [h0] at h1; simp at h1,
      fun w t₀ h0 h1 => by rw [h0] at h1; simp at h1⟩
    exfalso
    exact hnw ⟨cur, fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hx _ true (hsubq _ _ hact), hne, Or.inl (by omega)⟩))))⟩
  | fuel + 1, cur, a₀, a_end, q, hle, hmem, hsubq, hnw => by
    have hsub0 := (dtPartialLeavesAux_eval (eoplStarFollowUp (fuel + 1) cur) a₀ hmem).1
    unfold eoplStarFollowUp at hmem
    by_cases h00 : cur.1.val = 0 ∧ cur.2.val = 0
    · rw [dite_eq_left h00] at hmem
      simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
        Prod.mk.injEq] at hmem
      have hae : a_end = a₀ := hmem.1
      subst hae
      exact ⟨fun _ _ h => h, fun _ hne => by rcases hne with h | h <;> omega,
        fun w h0 h1 => (h0 h1).elim,
        fun w t₀ h0 h1 => by rw [h0] at h1; simp at h1,
        fun w t₀ h0 h1 => by rw [h0] at h1; simp at h1⟩
    · rw [dite_eq_right h00] at hmem
      have hne00 : cur.1.val ≠ 0 ∨ cur.2.val ≠ 0 := by
        by_cases h1 : cur.1.val = 0
        · exact Or.inr (fun h2 => h00 ⟨h1, h2⟩)
        · exact Or.inl h1
      obtain ⟨bc, a₁, h01, ht01, ha1c, haec, hq1⟩ :=
        dtPartialLeavesAux_node_step (Sum.inl cur) _ _ a₀ a_end hmem
      cases bc with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hq1
        simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
          Prod.mk.injEq] at hq1
        have hae : a_end = a₁ := hq1.1
        refine ⟨hsub0, (fun ht _ => by rw [haec] at ht; cases ht), fun w h0 h1 => ?_,
          fun w t₀ h0 h1 => ?_, fun w t₀ h0 h1 => ?_⟩
        · rw [hae] at h1
          rcases ht01 (Sum.inl w) true h1 with h' | heq
          · exact (h0 h').elim
          · injection heq with hwc; subst hwc; rw [ha1c] at h1; cases h1
        · cases hv : a_end (Sum.inr (false, w, t₀)) with
          | none => simp [hv] at h1
          | some b =>
            rw [hae] at hv
            rcases ht01 _ b hv with h' | heq
            · rw [h0] at h'; cases h'
            · cases heq
        · cases hv : a_end (Sum.inr (true, w, t₀)) with
          | none => simp [hv] at h1
          | some b =>
            rw [hae] at hv
            rcases ht01 _ b hv with h' | heq
            · rw [h0] at h'; cases h'
            · cases heq
      | true =>
        simp only [↓reduceIte] at hq1
        obtain ⟨optP, hqp_e, hxp_e, a₂, h12, ht12, _, _, hq2⟩ :=
          dtPartialLeavesAux_readPtrUnit true cur _ a₁ a_end hq1
        have hpos : 0 < cur.1.val := by
          by_contra h0; push Not at h0
          exact hnw ⟨cur, fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hx _ true (hsubq _ _ haec), hne00, Or.inl (by omega)⟩))))⟩
        cases hop : optP with
        | none =>
          exfalso
          exact hnw ⟨cur, fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hx _ true (hsubq _ _ haec), hne00,
              Or.inr (by simpa [hop] using hxp_e x (fun v b hv => hx v b (hsubq v b hv)))⟩))))⟩
        | some c =>
          rw [hop] at hq2; dsimp only at hq2; rw [dite_eq_left hpos] at hq2
          let prv : Fin N × Fin N := (⟨cur.1.val - 1, by omega⟩, c)
          obtain ⟨bp, a₃, h23, ht23, ha3p, haep, hq3⟩ :=
            dtPartialLeavesAux_node_step (Sum.inl prv) _ _ a₂ a_end hq2
          cases bp with
          | false =>
            exfalso
            exact hnw ⟨cur, fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hpos, c, hx _ true (hsubq _ _ haec),
                by simpa [hop] using hxp_e x (fun v b hv => hx v b (hsubq v b hv)),
                Or.inl (hx _ false (hsubq _ _ haep))⟩)))))⟩
          | true =>
            simp only [↓reduceIte] at hq3
            obtain ⟨optSp, hqsp_e, hxsp_e, a₄, h34, ht34, _, _, hq4⟩ :=
              dtPartialLeavesAux_readPtrUnit false prv _ a₃ a_end hq3
            have hsp_eq : optSp = some cur.2 := by
              by_contra hne_s
              exact hnw ⟨cur, fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hpos, c, hx _ true (hsubq _ _ haec),
                  by simpa [hop] using hxp_e x (fun v b hv => hx v b (hsubq v b hv)),
                  Or.inr (by
                    have h1 : eoplStarSucc x prv = optSp := by
                      simpa using hxsp_e x (fun v b hv => hx v b (hsubq v b hv))
                    rw [h1]; exact hne_s)⟩)))))⟩
            have hrec_le : prv.1.val ≤ fuel := by dsimp [prv]; omega
            obtain ⟨h4e, hprv_p, hnew_a, hnew_s, hnew_p⟩ :=
              eoplStarFollowUp_spec fuel prv a₄ a_end q hrec_le hq4 hsubq hnw
            have hcur_eq : (⟨prv.1.val + 1, by dsimp [prv]; omega⟩, cur.2) = cur :=
              Prod.ext (Fin.ext (by dsimp [prv]; omega)) rfl
            refine ⟨hsub0, fun _ _ => hqp_e, fun w h0 h1 => ?_,
              fun w t₀ h0 h1 => ?_, fun w t₀ h0 h1 => ?_⟩
            · by_cases h4t : a₄ (Sum.inl w) = some true
              · rcases ht34 (Sum.inl w) true h4t with h3 | ⟨_, hbad⟩
                · rcases ht23 (Sum.inl w) true h3 with h2 | heq
                  · rcases ht12 (Sum.inl w) true h2 with h1' | ⟨_, hbad⟩
                    · rcases ht01 (Sum.inl w) true h1' with h0' | heq'
                      · exact (h0 h0').elim
                      · injection heq' with hwc; subst hwc
                        exact ⟨le_rfl, fun _ => hqp_e⟩
                    · cases hbad
                  · injection heq with hwp; subst hwp
                    exact ⟨by dsimp [prv]; omega, hprv_p haep⟩
                · cases hbad
              · obtain ⟨hrow, hpw⟩ := hnew_a w h4t h1
                exact ⟨by dsimp [prv] at hrow; omega, hpw⟩
            · by_cases h4s : a₄ (Sum.inr (false, w, t₀)) = none
              · exact hnew_s w t₀ h4s h1
              · cases h4v : a₄ (Sum.inr (false, w, t₀)) with
                | none => exact (h4s h4v).elim
                | some b =>
                  rcases ht34 _ b h4v with h3 | ⟨t', heq⟩
                  · rcases ht23 _ b h3 with h2 | hbad
                    · rcases ht12 _ b h2 with h1' | ⟨_, hbad⟩
                      · rcases ht01 _ b h1' with h0' | hbad
                        · rw [h0] at h0'; cases h0'
                        · cases hbad
                      · cases hbad
                    · cases hbad
                  · injection heq with hpr; injection hpr with _ hpr2; injection hpr2 with hwp _
                    subst hwp
                    refine ⟨by dsimp [prv]; omega, cur.2, haep, hqsp_e,
                      fun x hx => by
                        have := hxsp_e x (fun v b hv => hx v b (hsubq v b hv))
                        simpa [hsp_eq] using this,
                      by rw [hcur_eq]; exact haec,
                      fun t => by rw [hcur_eq]; exact hqp_e t,
                      fun x hx => by
                        rw [hcur_eq]
                        have := hxp_e x (fun v b hv => hx v b (hsubq v b hv))
                        simpa [hop, prv] using this⟩
            · by_cases h4p : a₄ (Sum.inr (true, w, t₀)) = none
              · obtain ⟨hrow, hne', rest⟩ := hnew_p w t₀ h4p h1
                exact ⟨by dsimp [prv] at hrow; omega, hne', rest⟩
              · cases h4v : a₄ (Sum.inr (true, w, t₀)) with
                | none => exact (h4p h4v).elim
                | some b =>
                  rcases ht34 _ b h4v with h3 | ⟨_, hbad⟩
                  · rcases ht23 _ b h3 with h2 | hbad
                    · rcases ht12 _ b h2 with h1' | ⟨t', heq⟩
                      · rcases ht01 _ b h1' with h0' | hbad
                        · rw [h0] at h0'; cases h0'
                        · cases hbad
                      · injection heq with hpr; injection hpr with _ hpr2; injection hpr2 with hwc _
                        subst hwc
                        exact ⟨le_rfl, hne00, hpos, c, haec, hqp_e,
                          fun x hx => by
                            have := hxp_e x (fun v b hv => hx v b (hsubq v b hv))
                            simpa [hop] using this,
                          haep, hqsp_e,
                          fun x hx => by
                            have := hxsp_e x (fun v b hv => hx v b (hsubq v b hv))
                            simpa [hsp_eq, prv] using this⟩
                    · cases hbad
                  · cases hbad

/-- Stage 3 downward path-following tree from `cur` with fuel `fuel`: witnesses a solution if
`cur` is active and `N < cur.1 + fuel`, and does nothing if `cur` is inactive! -/
@[expose] public def eoplStarFollowDown {N : ℕ} :
    ℕ → Fin N × Fin N → DecisionTree (EoPLStarVar N) Unit
  | 0, _ => DecisionTree.leaf ()
  | fuel + 1, cur =>
    DecisionTree.node (Sum.inl cur)
      (DecisionTree.leaf ())
      (if h : cur.1.val + 1 < N then
        dtReadPtrUnit false cur fun optS =>
          match optS with
          | none => DecisionTree.leaf ()
          | some c => eoplStarFollowDown fuel (⟨cur.1.val + 1, h⟩, c)
      else DecisionTree.leaf ())

public theorem depth_eoplStarFollowDown_le {N : ℕ} :
    ∀ (fuel : ℕ) (cur : Fin N × Fin N),
      (eoplStarFollowDown fuel cur).depth ≤ fuel * (ptrBits N + 1)
  | 0, _ => by simp [eoplStarFollowDown, DecisionTree.depth_leaf]
  | fuel + 1, cur => by
    unfold eoplStarFollowDown
    rw [DecisionTree.depth_node, DecisionTree.depth_leaf]
    by_cases h : cur.1.val + 1 < N
    · rw [dite_eq_left h]
      have h1 := depth_dtReadPtrUnit_le false cur
        (fun optS => match optS with
          | none => DecisionTree.leaf ()
          | some c => eoplStarFollowDown fuel (⟨cur.1.val + 1, h⟩, c))
        (fuel * (ptrBits N + 1))
        (fun optS => by
          cases optS with
          | none => simp [DecisionTree.depth_leaf]
          | some c => exact depth_eoplStarFollowDown_le fuel (⟨cur.1.val + 1, h⟩, c))
      have : (fuel + 1) * (ptrBits N + 1) = ptrBits N + 1 + fuel * (ptrBits N + 1) := by ring
      omega
    · rw [dite_eq_right h]; simp only [DecisionTree.depth_leaf]
      have : (fuel + 1) * (ptrBits N + 1) = ptrBits N + 1 + fuel * (ptrBits N + 1) := by ring
      omega

public theorem eoplStarFollowDown_of_false {N : ℕ} :
    ∀ (fuel : ℕ) (cur : Fin N × Fin N) (a₀ a_end : PartialAssign (EoPLStarVar N)),
      a₀ (Sum.inl cur) = some false →
      (a_end, ()) ∈ dtPartialLeavesAux a₀ (eoplStarFollowDown fuel cur) →
      a_end = a₀
  | 0, _, _, _, _, h => by
    simp only [eoplStarFollowDown, dtPartialLeavesAux, List.mem_singleton, Prod.mk.injEq] at h
    exact h.1
  | fuel + 1, cur, a₀, a_end, hf, h => by
    simp only [eoplStarFollowDown, dtPartialLeavesAux, hf, List.mem_singleton, Prod.mk.injEq] at h
    exact h.1

public theorem eoplStarFollowDown_witnessing {N : ℕ} [NeZero N] :
    ∀ (fuel : ℕ) (cur : Fin N × Fin N) (a₀ a_end : PartialAssign (EoPLStarVar N)),
      N ≤ cur.1.val + fuel →
      (a_end, ()) ∈ dtPartialLeavesAux a₀ (eoplStarFollowDown fuel cur) →
      a_end (Sum.inl cur) = some true →
      a_end.Witnessing (eoplStarProblem N)
  | 0, cur, _, _, hreach, _, _ => by
    have := cur.1.isLt; omega
  | fuel + 1, cur, a₀, a_end, hreach, hmem, hact => by
    obtain ⟨bc, a₁, _, _, _, haec, hq1⟩ :=
      dtPartialLeavesAux_node_step (Sum.inl cur) _ _ a₀ a_end hmem
    have hbc : bc = true := Option.some.inj (haec.symm.trans hact)
    subst hbc
    simp only [↓reduceIte] at hq1
    by_cases hlt : cur.1.val + 1 < N
    · rw [dite_eq_left hlt] at hq1
      obtain ⟨optS, _, hxs, a₂, _, _, _, _, hq2⟩ :=
        dtPartialLeavesAux_readPtrUnit false cur _ a₁ a_end hq1
      cases hos : optS with
      | none =>
        refine ⟨cur, fun x hx => Or.inr (Or.inr (Or.inl ⟨hlt, hx _ true hact, ?_⟩))⟩
        simpa [hos] using hxs x hx
      | some c =>
        rw [hos] at hq2
        let nxt : Fin N × Fin N := (⟨cur.1.val + 1, hlt⟩, c)
        cases hfuel : fuel with
        | zero =>
          exfalso; subst hfuel; omega
        | succ fuel' =>
          subst hfuel
          obtain ⟨bn, _, _, _, _, haen, _⟩ :=
            dtPartialLeavesAux_node_step (Sum.inl nxt) _ _ a₂ a_end hq2
          cases bn with
          | false =>
            refine ⟨cur, fun x hx => Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hlt, c, hx _ true hact, by simpa [hos] using hxs x hx,
                Or.inl (hx _ false haen)⟩)))⟩
          | true =>
            exact eoplStarFollowDown_witnessing (fuel' + 1) nxt a₂ a_end (by dsimp [nxt]; omega)
              hq2 haen
    · exact ⟨cur, fun x hx => Or.inr (Or.inl ⟨by have := cur.1.isLt; omega, hx _ true hact⟩)⟩

end

end Papers.arxiv_2205_02168
