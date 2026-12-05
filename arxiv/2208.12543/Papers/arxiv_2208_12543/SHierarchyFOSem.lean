module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.SHierarchyFO
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Equivalence of `buildSigmaFO` (`arXiv:2208.12543`, Section 5)

Proves `buildSigmaFO_mem_iff`: whenever `T.IsValidFor I.graph d k` (`d ≥ 1`, `k ≤ |V(G)|`),
`I ∈ BinCSP ↔ buildSigmaFO d I k T ∈ SigmaFOMC sig5 (2 * d - 1)`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

/-- **Full semantic equivalence for `buildSigmaFO`** (`arXiv:2208.12543` Section 5, line 884):
whenever `T.IsValidFor I.graph d k` (with `d ≥ 1` and `k ≤ I.graph.vertices.length`),
`I ∈ BinCSP ↔ buildSigmaFO d I k T ∈ SigmaFOMC sig5 (2 * d - 1)`. -/
public theorem buildSigmaFO_mem_iff {d : ℕ} (hd : 1 ≤ d) {I : BinCSPInstance} {k : ℕ}
    {T : FatElimData} (hk : k ≤ I.graph.vertices.length) (hT : T.IsValidFor I.graph d k) :
    I ∈ BinCSP ↔ buildSigmaFO d I k T ∈ SigmaFOMC sig5 (2 * d - 1) := by
  set G := I.graph
  set doms := I.domains.filter fun p => G.vertices.any (· == p.1)
  set T₀ : FatElimData := if T.isEmpty then [(0, [])] else T
  set k' := max (min k G.vertices.length) 1
  set M := domValBound I
  set A := buildSigmaStruct d I k T
  have hk_le_k' : k ≤ k' := by dsimp only [k']; omega
  have hk'_pos : 1 ≤ k' := by dsimp only [k']; omega
  have hT₀_pos : 0 < T₀.length := by
    dsimp only [T₀]; split_ifs with hemp
    · simp
    · cases T with | nil => simp at hemp | cons _ _ => simp
  have hT₀_par0 : T₀.parentOf 0 = 0 := by
    dsimp only [T₀, FatElimData.parentOf_unfold_eq]
    split_ifs with hemp
    · rfl
    · have hpos : 0 < T.length := by
        cases T with | nil => simp at hemp | cons _ _ => simp
      rw [List.getD_eq_getElem _ _ hpos]
      exact (hT.2.1 0 hpos).1 rfl
  have hT₀_par : ∀ i < T₀.length, 0 < i → T₀.parentOf i < i := by
    intro i hi hipos
    dsimp only [T₀] at hi ⊢
    split_ifs at hi ⊢ with hemp
    · have hi0 : i = 0 := by simpa using hi
      omega
    · rw [FatElimData.parentOf_unfold_eq, List.getD_eq_getElem _ _ hi]
      exact (hT.2.1 i hi).2.1 hipos
  have hT₀_nodup : ∀ i < T₀.length, (T₀.getD i (0, [])).2.Nodup := by
    intro i hi
    dsimp only [T₀] at hi ⊢
    split_ifs at hi ⊢ with hemp
    · have hi0 : i = 0 := by simpa using hi
      subst hi0; simp
    · rw [List.getD_eq_getElem _ _ hi]; exact (hT.2.1 i hi).2.2.1
  have hT₀_blen : ∀ i < T₀.length, (T₀.getD i (0, [])).2.length ≤ k' := by
    intro i hi
    dsimp only [T₀] at hi ⊢
    split_ifs at hi ⊢ with hemp
    · have hi0 : i = 0 := by simpa using hi
      subst hi0; simp
    · rw [List.getD_eq_getElem _ _ hi]; exact (hT.2.1 i hi).2.2.2.1.trans hk_le_k'
  have hT₀_sub : ∀ i < T₀.length, ∀ u ∈ (T₀.getD i (0, [])).2, u ∈ G.vertices := by
    intro i hi u hu
    dsimp only [T₀] at hi hu
    split_ifs at hi hu with hemp
    · have hi0 : i = 0 := by simpa using hi
      subst hi0; simp at hu
    · rw [List.getD_eq_getElem _ _ hi] at hu; exact (hT.2.1 i hi).2.2.2.2.1 u hu
  have hT₀_depth : ∀ i < T₀.length, ∃ m < d, (T₀.parentOf)^[m] i = 0 := by
    intro i hi
    dsimp only [T₀] at hi ⊢
    split_ifs at hi ⊢ with hemp
    · have hi0 : i = 0 := by simpa using hi
      subst hi0; exact ⟨0, by omega, rfl⟩
    · exact (hT.2.1 i hi).2.2.2.2.2
  -- Basic relation-membership characterizations for `A`
  have hmem_tree : ∀ i < T₀.length, ∀ s < d, codeTree d i s ∈ A.univ := fun i hi s hs => by
    simp only [A, buildSigmaStruct_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; left; exact ⟨i, hi, s, hs, rfl⟩
  have hmem_ov : ∀ u ∈ G.vertices, codeOrigVert u ∈ A.univ := fun u hu => by
    simp only [A, buildSigmaStruct_eq, List.mem_append, List.mem_map]
    left; left; left; right; exact ⟨u, hu, rfl⟩
  have hmem_dv : ∀ i < T₀.length, ∀ s < d,
      ∀ p < k' - (if s == 0 then (T₀.getD i (0, [])).2 else []).length,
      codeDummyVert d k' i s p ∈ A.univ := fun i hi s hs p hp => by
    simp only [A, buildSigmaStruct_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; right; exact ⟨i, hi, s, hs, p, hp, rfl⟩
  have hmem_oval : ∀ u a, u ∈ G.vertices → (u, a) ∈ I.domains →
      codeOrigVal M u a ∈ A.univ := fun u a hu hua => by
    simp only [A, buildSigmaStruct_eq, List.mem_append, List.mem_map, List.mem_filter,
      List.any_eq_true, beq_iff_eq]
    left; right; exact ⟨(u, a), ⟨hua, u, hu, rfl⟩, rfl⟩
  have hmem_dval : ∀ i < T₀.length, ∀ s < d,
      ∀ p < k' - (if s == 0 then (T₀.getD i (0, [])).2 else []).length,
      codeDummyVal d k' i s p ∈ A.univ := fun i hi s hs p hp => by
    simp only [A, buildSigmaStruct_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    right; exact ⟨i, hi, s, hs, p, hp, rfl⟩
  have hrt_iff : ∀ x, A.holds 0 [x] ↔ x = codeTree d 0 0 := fun x => by
    simp [FinRelStruct.holds_eq, A, buildSigmaStruct_eq]
  have hpr_iff : ∀ x y, A.holds 1 [x, y] ↔
      (∃ j < T₀.length, 0 < j ∧ x = codeTree d (T₀.parentOf j) 0 ∧ y = codeTree d j 0) ∨
      (∃ i < T₀.length, ∃ s < d - 1, x = codeTree d i s ∧ y = codeTree d i (s + 1)) := by
    intro x y
    simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
      List.getD_cons_zero,
      List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_flatMap,
      decide_eq_true_eq, List.cons.injEq, and_true]
    constructor
    · rintro (⟨j, ⟨hj1, hj2⟩, h1, h2⟩ | ⟨i, hi, s, hs, h1, h2⟩)
      · exact Or.inl ⟨j, hj1, hj2, h1.symm, h2.symm⟩
      · exact Or.inr ⟨i, hi, s, hs, h1.symm, h2.symm⟩
    · rintro (⟨j, hj1, hj2, rfl, rfl⟩ | ⟨i, hi, s, hs, rfl, rfl⟩)
      · exact Or.inl ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩
      · exact Or.inr ⟨i, hi, s, hs, rfl, rfl⟩
  -- Valid structure + formula syntax boilerplate
  have hvalid : A.IsValidFor sig5 := buildSigmaStruct_isValidFor hd hT
  have hsig : (mkSigmaFormula d k').UsesSig sig5 := mkSigmaFormula_usesSig d k'
  have hsent : (mkSigmaFormula d k').IsSentence := mkSigmaFormula_isSentence hd k'
  have hblen : (mkSigmaFormula d k').blocks.length ≤ 2 * d - 1 := (mkSigmaBlocks_length hd k').le
  change I ∈ BinCSP ↔
    A.IsValidFor sig5 ∧ (mkSigmaFormula d k').UsesSig sig5 ∧
      (mkSigmaFormula d k').IsSentence ∧ (mkSigmaFormula d k').blocks.length ≤ 2 * d - 1 ∧
      (mkSigmaFormula d k').eval A
  have hrhs_iff : (A.IsValidFor sig5 ∧ (mkSigmaFormula d k').UsesSig sig5 ∧
      (mkSigmaFormula d k').IsSentence ∧ (mkSigmaFormula d k').blocks.length ≤ 2 * d - 1 ∧
      (mkSigmaFormula d k').eval A) ↔ (mkSigmaFormula d k').eval A :=
    ⟨fun h => h.2.2.2.2, fun h => ⟨hvalid, hsig, hsent, hblen, h⟩⟩
  rw [hrhs_iff, eval_mkSigmaFormula_iff A hd k']
  -- Helper: canonical `k'`-element bag list for tree node `(i, s)`
  let fullBag (i s : ℕ) : List ℕ :=
    let orig := if s == 0 then (T₀.getD i (0, [])).2 else []
    orig.map codeOrigVert ++
      (List.range (k' - orig.length)).map (fun p => codeDummyVert d k' i s p)
  have hfullBag_len : ∀ i < T₀.length, ∀ s < d, (fullBag i s).length = k' := by
    intro i hi s hs
    dsimp only [fullBag]
    rw [List.length_append, List.length_map, List.length_map, List.length_range]
    split_ifs
    · have := hT₀_blen i hi; omega
    · simp
  have hfullBag_nodup : ∀ i < T₀.length, ∀ s < d, (fullBag i s).Nodup := by
    intro i hi s hs
    dsimp only [fullBag]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · apply List.Nodup.map (fun _ _ h => codeOrigVert_inj h)
      split_ifs
      · exact hT₀_nodup i hi
      · exact List.nodup_nil
    · apply List.Nodup.map_on _ List.nodup_range
      intro p₁ hp₁ p₂ hp₂ heq
      rw [List.mem_range] at hp₁ hp₂
      exact (codeDummyVert_inj hs hs (by omega) (by omega) heq).2.2
    · intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨u, _, rfl⟩ := hx
      obtain ⟨p, _, rfl⟩ := hy
      exact codeOrigVert_ne_codeDummyVert u d k' i s p
  constructor
  · -- Forward direction: `I ∈ BinCSP → (mkSigmaFormula d k').eval A`
    rintro ⟨η, hdom, hcon⟩
    let bagY (x : ℕ) (r : ℕ) : ℕ :=
      if x % 5 = 0 ∧ (x / 5) / d < T₀.length then
        let i := (x / 5) / d
        let s := (x / 5) % d
        (fullBag i s).getD r (codeTree d 0 0)
      else codeTree d 0 0
    let bagZ (x : ℕ) (r : ℕ) : ℕ :=
      if x % 5 = 0 ∧ (x / 5) / d < T₀.length then
        let i := (x / 5) / d
        let s := (x / 5) % d
        let orig := if s == 0 then (T₀.getD i (0, [])).2 else []
        if r < orig.length then
          let u := orig.getD r 0
          codeOrigVal M u (η u)
        else
          codeDummyVal d k' i s (r - orig.length)
      else codeTree d 0 0
    have hbag_code : ∀ i < T₀.length, ∀ s < d, ∀ r < k',
        bagY (codeTree d i s) r = (fullBag i s).getD r (codeTree d 0 0) ∧
        bagY (codeTree d i s) r ∈ A.univ ∧
        bagZ (codeTree d i s) r ∈ A.univ ∧
        A.holds 2 [codeTree d i s, bagY (codeTree d i s) r] ∧
        A.holds 3 [bagY (codeTree d i s) r, bagZ (codeTree d i s) r] ∧
        (∀ u, bagY (codeTree d i s) r = codeOrigVert u →
          u ∈ G.vertices ∧ bagZ (codeTree d i s) r = codeOrigVal M u (η u)) ∧
        (∀ p < k', bagY (codeTree d i s) r = codeDummyVert d k' i s p →
          bagZ (codeTree d i s) r = codeDummyVal d k' i s p) := by
      intro i hi s hs r hr
      have hmod5 : codeTree d i s % 5 = 0 := by dsimp only [codeTree_eq]; omega
      have hdiv5 : codeTree d i s / 5 = i * d + s := by dsimp only [codeTree_eq]; omega
      have hdivd : (i * d + s) / d = i := by
        rw [show i * d + s = d * i + s by ring, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hs, Nat.add_zero]
      have hmodd : (i * d + s) % d = s := by
        rw [show i * d + s = d * i + s by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      set orig := if s == 0 then (T₀.getD i (0, [])).2 else []
      have horig_le : orig.length ≤ k' := by
        dsimp only [orig]; split_ifs
        · exact hT₀_blen i hi
        · simp
      have hYeq : bagY (codeTree d i s) r = (fullBag i s).getD r (codeTree d 0 0) := by
        dsimp only [bagY]; rw [hmod5, hdiv5, hdivd, hmodd]; simp [hi]
      have hZeq : bagZ (codeTree d i s) r =
          if r < orig.length then codeOrigVal M (orig.getD r 0) (η (orig.getD r 0))
          else codeDummyVal d k' i s (r - orig.length) := by
        dsimp only [bagZ]; rw [hmod5, hdiv5, hdivd, hmodd]; simp [hi, orig]
      have hfb_len := hfullBag_len i hi s hs
      rw [hYeq, hZeq]
      by_cases hro : r < orig.length
      · have hs0 : s = 0 := by
          by_contra hne
          have hb : (s == 0) = false := beq_false_of_ne hne
          simp [orig, hb] at hro
        subst hs0
        have horig_eq : orig = (T₀.getD i (0, [])).2 := by simp [orig]
        have hu_mem : orig.getD r 0 ∈ (T₀.getD i (0, [])).2 := by
          rw [horig_eq] at hro ⊢
          rw [List.getD_eq_getElem _ _ hro]; exact List.getElem_mem hro
        have hu_G : orig.getD r 0 ∈ G.vertices := hT₀_sub i hi _ hu_mem
        have hfb_at : (fullBag i 0).getD r (codeTree d 0 0) = codeOrigVert (orig.getD r 0) := by
          have hfb_eq : fullBag i 0 =
              orig.map codeOrigVert ++
                (List.range (k' - orig.length)).map (fun p => codeDummyVert d k' i 0 p) := rfl
          rw [hfb_eq, List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; omega),
            List.getElem_append_left (by rw [List.length_map]; exact hro),
            List.getElem_map, List.getD_eq_getElem _ _ hro]
        rw [hfb_at]; simp only [hro, ↓reduceIte]
        refine ⟨trivial, hmem_ov _ hu_G, hmem_oval _ _ hu_G (hdom _ hu_G), ?_, ?_, ?_, ?_⟩
        · simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
            List.getD_cons_zero, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          left; exact ⟨i, hi, orig.getD r 0, hu_mem, rfl⟩
        · simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
            List.getD_cons_zero, List.mem_append, List.mem_map, List.mem_filter,
            List.any_eq_true, beq_iff_eq]
          left; exact ⟨(orig.getD r 0, η (orig.getD r 0)), ⟨hdom _ hu_G, _, hu_G, rfl⟩, rfl⟩
        · intro u hu; have := codeOrigVert_inj hu; subst this; exact ⟨hu_G, rfl⟩
        · intro p _ hp; exact absurd hp (codeOrigVert_ne_codeDummyVert _ _ _ _ _ _)
      · have hp_lt : r - orig.length < k' - orig.length := by omega
        have hfb_at : (fullBag i s).getD r (codeTree d 0 0) =
            codeDummyVert d k' i s (r - orig.length) := by
          have hfb_eq : fullBag i s =
              orig.map codeOrigVert ++
                (List.range (k' - orig.length)).map (fun p => codeDummyVert d k' i s p) := rfl
          rw [hfb_eq, List.getD_eq_getElem _ _ (by
            rw [List.length_append, List.length_map, List.length_map, List.length_range]; omega),
            List.getElem_append_right (by rw [List.length_map]; omega),
            List.getElem_map, List.getElem_range, List.length_map]
        rw [hfb_at]; simp only [hro, ↓reduceIte]
        refine ⟨trivial, hmem_dv i hi s hs _ hp_lt, hmem_dval i hi s hs _ hp_lt, ?_, ?_, ?_, ?_⟩
        · simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
            List.getD_cons_zero, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          right; exact ⟨i, hi, s, hs, r - orig.length, hp_lt, rfl⟩
        · simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
            List.getD_cons_zero, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          right; exact ⟨i, hi, s, hs, r - orig.length, hp_lt, rfl⟩
        · intro u hu; exact absurd hu.symm (codeOrigVert_ne_codeDummyVert _ _ _ _ _ _)
        · intro p hp_k' hp
          have hpeq := (codeDummyVert_inj hs hs (by omega) hp_k' hp).2.2
          rw [hpeq]
    have hbag_inU : ∀ x r, r < k' → bagY x r ∈ A.univ ∧ bagZ x r ∈ A.univ := by
      intro x r hr
      by_cases hcond : x % 5 = 0 ∧ (x / 5) / d < T₀.length
      · have hs : (x / 5) % d < d := Nat.mod_lt _ (by omega)
        have hxeq : x = codeTree d ((x / 5) / d) ((x / 5) % d) := by
          dsimp only [codeTree_eq]
          have hdm := Nat.div_add_mod (x / 5) d
          have hdm5 := Nat.div_add_mod x 5
          linarith
        rw [hxeq]
        have hc := hbag_code ((x / 5) / d) hcond.2 ((x / 5) % d) hs r hr
        exact ⟨hc.2.1, hc.2.2.1⟩
      · dsimp only [bagY, bagZ]
        simp only [hcond, ↓reduceIte]
        exact ⟨hmem_tree 0 hT₀_pos 0 (by omega), hmem_tree 0 hT₀_pos 0 (by omega)⟩
    refine ⟨codeTree d 0 0, bagY (codeTree d 0 0), bagZ (codeTree d 0 0),
      fun path => bagY (path.getLastD (codeTree d 0 0)),
      fun path => bagZ (path.getLastD (codeTree d 0 0)), hmem_tree 0 hT₀_pos 0 (by omega),
      fun i hi => hbag_inU (codeTree d 0 0) i hi, fun p _ _ _ i hi => hbag_inU _ i hi,
      fun xs hlen hall => ?_⟩
    set val := applyStrat d k' (fun path => bagY (path.getLastD (codeTree d 0 0)))
      (fun path => bagZ (path.getLastD (codeTree d 0 0))) 1 [codeTree d 0 0] xs
      (applyLevel d k' 0 (codeTree d 0 0) (bagY (codeTree d 0 0))
        (bagZ (codeTree d 0 0)) (fun _ => 0))
    have hvalX0 : val (sVarX 0) = codeTree d 0 0 := by
      dsimp only [val]
      rw [applyStrat_sVarX_lt _ _ xs 1 0 _ _ (by omega) (by omega), applyLevel_sVarX_self]
    have hvalXs : ∀ r (hr : r < d - 1), val (sVarX (r + 1)) = xs[r]'(by omega) := fun r hr => by
      dsimp only [val]
      have h1 : r + 1 = 1 + r := by omega
      rw [h1]
      exact applyStrat_sVarX_at _ _ xs 1 r [codeTree d 0 0] _ (by omega) (by omega)
    have hgetLastD_take : ∀ r (hr : r < d - 1),
        ([codeTree d 0 0] ++ xs.take (r + 1)).getLastD (codeTree d 0 0) = xs[r]'(by omega) := by
      intro r hr
      have hne : xs.take (r + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen] at this; omega
      have hld : ∀ (l : List ℕ) (a : ℕ) (hl : l ≠ []), l.getLastD a =
            l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl) (by omega)) := by
        intro l a hl
        induction l generalizing a with
        | nil => exact absurd rfl hl
        | cons b bs ih =>
          cases bs with
          | nil => rfl
          | cons c cs =>
            change (c :: cs).getLastD b = _
            rw [ih b (List.cons_ne_nil c cs)]
            rfl
      rw [List.singleton_append, List.getLastD_cons, hld _ _ hne, List.getElem_take]
      congr 1; simp [hlen]; omega
    have hvalY : ∀ j < d, ∀ i < k', val (sVarY d k' j i) = bagY (val (sVarX j)) i := by
      intro j hj i hi
      cases j with
      | zero =>
        rw [hvalX0]; dsimp only [val]
        rw [applyStrat_sVarY_lt _ _ xs 1 0 i _ _ (by omega) (by omega) hi,
          applyLevel_sVarY_self (by omega) hi]
      | succ r =>
        rw [hvalXs r (by omega)]; dsimp only [val]
        have h1 : r + 1 = 1 + r := by omega
        rw [h1, applyStrat_sVarY_at _ _ xs 1 r i [codeTree d 0 0] _ (by omega) (by omega) hi,
          hgetLastD_take r (by omega)]
    have hvalZ : ∀ j < d, ∀ i < k', val (sVarZ d k' j i) = bagZ (val (sVarX j)) i := by
      intro j hj i hi
      cases j with
      | zero =>
        rw [hvalX0]; dsimp only [val]
        rw [applyStrat_sVarZ_lt _ _ xs 1 0 i _ _ (by omega) (by omega) hi,
          applyLevel_sVarZ_self (by omega) hi]
      | succ r =>
        rw [hvalXs r (by omega)]; dsimp only [val]
        have h1 : r + 1 = 1 + r := by omega
        rw [h1, applyStrat_sVarZ_at _ _ xs 1 r i [codeTree d 0 0] _ (by omega) (by omega) hi,
          hgetLastD_take r (by omega)]
    refine ⟨?_, ?_⟩
    · simp only [QFFormula.eval_rel, List.map_cons, List.map_nil, hvalX0, hrt_iff]
    · rw [QFFormula.eval_bigOr]
      by_cases hpath : ∀ r < d - 1, A.holds 1 [val (sVarX r), val (sVarX (r + 1))]
      · refine ⟨mkSigmaPsi d k', List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        -- Every `val (sVarX j)` is a valid tree node `codeTree d i_j s_j` with `i_j < T₀.length`
        have hnode : ∀ j < d, ∃ i < T₀.length, ∃ s < d, val (sVarX j) = codeTree d i s := by
          intro j hj
          cases j with
          | zero => exact ⟨0, hT₀_pos, 0, by omega, hvalX0⟩
          | succ r =>
            rcases (hpr_iff _ _).mp (hpath r (by omega)) with
              ⟨j', hj', _, _, h2⟩ | ⟨i', hi', s', hs', _, h2⟩
            · exact ⟨j', hj', 0, by omega, h2⟩
            · exact ⟨i', hi', s' + 1, by omega, h2⟩
        rw [mkSigmaPsi_eq, QFFormula.eval_bigAnd]
        intro φ hφ
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
          List.mem_filter, decide_eq_true_eq] at hφ
        rcases hφ with (((⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, i, hi, i', ⟨hi', hlt⟩, rfl⟩) |
            ⟨j, hj, i, hi, rfl⟩) | ⟨j, hj, i, hi, j', hj', i', hi', rfl⟩)
        · obtain ⟨ti, hti, ts, hts, hx⟩ := hnode j hj
          simp only [QFFormula.eval_rel, List.map_cons, List.map_nil, hvalY j hj i hi, hx]
          exact (hbag_code ti hti ts hts i hi).2.2.2.1
        · obtain ⟨ti, hti, ts, hts, hx⟩ := hnode j hj
          simp only [QFFormula.eval_eq, QFFormula.eval_neg, hvalY j hj i hi, hvalY j hj i' hi', hx]
          rw [(hbag_code ti hti ts hts i hi).1, (hbag_code ti hti ts hts i' hi').1]
          have hfl := hfullBag_len ti hti ts hts
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          intro heq
          have := (List.Nodup.getElem_inj_iff (hfullBag_nodup ti hti ts hts)).mp heq
          omega
        · obtain ⟨ti, hti, ts, hts, hx⟩ := hnode j hj
          simp only [QFFormula.eval_rel, List.map_cons, List.map_nil,
            hvalY j hj i hi, hvalZ j hj i hi, hx]
          exact (hbag_code ti hti ts hts i hi).2.2.2.2.1
        · obtain ⟨ti, hti, ts, hts, hx⟩ := hnode j hj
          obtain ⟨ti', hti', ts', hts', hx'⟩ := hnode j' hj'
          simp only [QFFormula.eval_rel, QFFormula.eval_neg, List.map_cons, List.map_nil,
            hvalZ j hj i hi, hvalZ j' hj' i' hi', hx, hx']
          intro hforb
          simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
            List.getD_cons_zero, List.mem_flatMap, List.mem_map, List.mem_filter,
            Bool.and_eq_true, Bool.not_eq_true', List.cons.injEq, and_true] at hforb
          obtain ⟨p, hp, q, ⟨hq, hadj, hnall⟩, hp_eq, hq_eq⟩ := hforb
          have hp_dom : p ∈ I.domains := hp.1
          have hq_dom : q ∈ I.domains := hq.1
          have hY1 := hbag_code ti hti ts hts i hi
          have hY2 := hbag_code ti' hti' ts' hts' i' hi'
          have hZ1_orig : ∃ u ∈ G.vertices, bagZ (codeTree d ti ts) i = codeOrigVal M u (η u) := by
            have hfb_mem : (fullBag ti ts).getD i (codeTree d 0 0) ∈ fullBag ti ts := by
              rw [List.getD_eq_getElem _ _ (by rw [hfullBag_len ti hti ts hts]; omega)]
              exact List.getElem_mem _
            rw [← hY1.1] at hfb_mem
            simp only [fullBag, List.mem_append, List.mem_map, List.mem_range] at hfb_mem
            rcases hfb_mem with ⟨u, _, hu⟩ | ⟨pv, hpv_lt, hpv⟩
            · obtain ⟨huG, hzeq⟩ := hY1.2.2.2.2.2.1 u hu.symm
              exact ⟨u, huG, hzeq⟩
            · have hzd := hY1.2.2.2.2.2.2 pv (by omega) hpv.symm
              rw [hzd] at hp_eq
              exact absurd hp_eq (codeOrigVal_ne_codeDummyVal M p.1 p.2 d k' ti ts pv)
          have hZ2_orig : ∃ v ∈ G.vertices,
              bagZ (codeTree d ti' ts') i' = codeOrigVal M v (η v) := by
            have hfb_mem : (fullBag ti' ts').getD i' (codeTree d 0 0) ∈ fullBag ti' ts' := by
              rw [List.getD_eq_getElem _ _ (by rw [hfullBag_len ti' hti' ts' hts']; omega)]
              exact List.getElem_mem _
            rw [← hY2.1] at hfb_mem
            simp only [fullBag, List.mem_append, List.mem_map, List.mem_range] at hfb_mem
            rcases hfb_mem with ⟨v, _, hv⟩ | ⟨pv, hpv_lt, hpv⟩
            · obtain ⟨hvG, hzeq⟩ := hY2.2.2.2.2.2.1 v hv.symm
              exact ⟨v, hvG, hzeq⟩
            · have hzd := hY2.2.2.2.2.2.2 pv (by omega) hpv.symm
              rw [hzd] at hq_eq
              exact absurd hq_eq (codeOrigVal_ne_codeDummyVal M q.1 q.2 d k' ti' ts' pv)
          obtain ⟨u, huG, hz1⟩ := hZ1_orig
          obtain ⟨v, hvG, hz2⟩ := hZ2_orig
          rw [hz1] at hp_eq
          rw [hz2] at hq_eq
          obtain ⟨hp1, hp2⟩ := codeOrigVal_inj (domValBound_gt hp_dom) (domValBound_gt (hdom u huG))
            hp_eq
          obtain ⟨hq1, hq2⟩ := codeOrigVal_inj (domValBound_gt hq_dom) (domValBound_gt (hdom v hvG))
            hq_eq
          subst hp1; subst hq1
          have hadj' : G.toSimpleGraph.Adj p.1 q.1 := (isAdjB_eq_true_iff G p.1 q.1).mp hadj
          have hall' : allowsB I p.1 q.1 (η p.1) (η q.1) = true :=
            (allowsB_eq_true_iff I p.1 q.1 (η p.1) (η q.1)).mpr (hcon p.1 huG q.1 hvG hadj')
          rw [hp2, hq2, hall'] at hnall; simp at hnall
      · push Not at hpath
        obtain ⟨r, hr, hnr⟩ := hpath
        refine ⟨.neg (.rel 1 [sVarX r, sVarX (r + 1)]),
          List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩), ?_⟩
        simpa [QFFormula.eval_top, QFFormula.eval_bot, QFFormula.eval_eq, QFFormula.eval_rel,
          QFFormula.eval_neg, QFFormula.eval_and, QFFormula.eval_or] using hnr
  · -- Backward direction: `(mkSigmaFormula d k').eval A → I ∈ BinCSP`
    rintro ⟨x0, y0, z0, stratY, stratZ, hx0, hyz0, hsm, hse⟩
    -- First deduce `x0 = codeTree d 0 0` by instantiating `xs` with dummy tail `(0, 1), ...`
    have hx0_eq : x0 = codeTree d 0 0 := by
      let xs0 : List ℕ := (List.range (d - 1)).map fun r => codeTree d 0 (r + 1)
      have h0 := hse xs0 (by simp [xs0]) (fun a ha => by
        simp only [xs0, List.mem_map, List.mem_range] at ha
        obtain ⟨r, hr, rfl⟩ := ha
        exact hmem_tree 0 hT₀_pos (r + 1) (by omega))
      have hrt0 := h0.1
      simp only [QFFormula.eval_rel, List.map_cons, List.map_nil] at hrt0
      rw [applyStrat_sVarX_lt _ _ xs0 1 0 _ _ (by omega) (by omega),
        applyLevel_sVarX_self, hrt_iff] at hrt0
      exact hrt0
    subst hx0_eq
    -- For every original node `i < T₀.length`, construct its canonical `d`-node root path
    have hpath_ex : ∀ i < T₀.length, ∃ (P : List ℕ),
          P.length ≤ d ∧ P.head? = some 0 ∧ P.getLast? = some i ∧
          (∀ x ∈ P, x < T₀.length) ∧
          (∀ t (ht : t + 1 < P.length), 0 < P[t + 1] ∧ T₀.parentOf (P[t + 1]) = P[t]) ∧
          P = rootPathNodes T₀ d i := by
      intro i hi
      obtain ⟨m, hm, hm0⟩ := hT₀_depth i hi
      have hm_d : (T₀.parentOf)^[d] i = 0 := by
        have hstep0 : ∀ r, (T₀.parentOf)^[r] 0 = 0 := fun r => by
          induction r with
          | zero => rfl
          | succ r ih => rw [Function.iterate_succ_apply', ih, hT₀_par0]
        have hsplit : d = (d - m) + m := by omega
        rw [hsplit, Function.iterate_add_apply, hm0, hstep0]
      have hindep : rootPathNodes T₀ m i = rootPathNodes T₀ d i := by
        -- Prove `rootPathNodes` only depends on reaching `0`
        have hgen : ∀ (a b v : ℕ), v < T₀.length →
            (T₀.parentOf)^[a] v = 0 → (T₀.parentOf)^[b] v = 0 →
            rootPathNodes T₀ a v = rootPathNodes T₀ b v := by
          intro a
          induction a with
          | zero =>
            intro b v _ ha hb
            simp only [Function.iterate_zero, id_eq] at ha; subst ha
            cases b <;> simp [rootPathNodes_zero, rootPathNodes_succ]
          | succ a iha =>
            intro b v hv ha hb
            by_cases hv0 : v = 0
            · subst hv0; cases b <;> simp [rootPathNodes_zero, rootPathNodes_succ]
            · cases b with
              | zero => simp only [Function.iterate_zero, id_eq] at hb; exact absurd hb hv0
              | succ b =>
                have hbeq : (v == 0) = false := beq_false_of_ne hv0
                simp only [rootPathNodes_succ, hbeq, Bool.false_eq_true, ↓reduceIte]
                congr 1
                exact iha b (T₀.parentOf v) ((hT₀_par v hv (Nat.pos_of_ne_zero hv0)).trans hv)
                  (by simpa [Function.iterate_succ_apply] using ha)
                  (by simpa [Function.iterate_succ_apply] using hb)
        exact hgen m d i hi hm0 hm_d
      obtain ⟨hlen, hhd, hlast, hall, hstep⟩ := rootPathNodes_spec hT₀_pos hT₀_par m i hi hm0
      exact ⟨rootPathNodes T₀ m i, by omega, hhd, hlast, hall, hstep, hindep⟩
    -- Build full `d`-step tree path `fullPath i` (starting at `codeTree d 0 0`, length `d`)
    let fullPath (i : ℕ) : List ℕ :=
      let P := rootPathNodes T₀ d i
      P.map (fun v => codeTree d v 0) ++
        (List.range (d - P.length)).map (fun r => codeTree d i (r + 1))
    -- Along `fullPath i`, `pr` holds at every step, so `mkSigmaPsi d k'` holds!
    have hpsi_at : ∀ i < T₀.length, let xs := (fullPath i).tail
        xs.length = d - 1 ∧
        (mkSigmaPsi d k').eval A
          (applyStrat d k' stratY stratZ 1 [codeTree d 0 0] xs
            (applyLevel d k' 0 (codeTree d 0 0) y0 z0 (fun _ => 0))) := by
      intro i hi
      obtain ⟨P, hPlen, hPhd, hPlast, hPall, hPstep, hPeq⟩ := hpath_ex i hi
      have hPpos : 0 < P.length := by cases P with | nil => simp at hPhd | cons _ _ => simp
      have hFP_len : (fullPath i).length = d := by
        dsimp only [fullPath]; rw [← hPeq, List.length_append, List.length_map, List.length_map,
          List.length_range]; omega
      have hFP_hd : (fullPath i).head? = some (codeTree d 0 0) := by
        dsimp only [fullPath]; rw [← hPeq]
        cases P with
        | nil => simp at hPhd
        | cons a as =>
          simp only [List.head?_cons, Option.some.injEq] at hPhd; subst hPhd; rfl
      have hFP_all : ∀ a ∈ fullPath i, a ∈ A.univ := by
        intro a ha
        dsimp only [fullPath] at ha; rw [← hPeq] at ha
        simp only [List.mem_append, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩
        · exact hmem_tree v (hPall v hv) 0 (by omega)
        · exact hmem_tree i hi (r + 1) (by omega)
      set xs := (fullPath i).tail
      have hFP_cons : fullPath i = codeTree d 0 0 :: xs := by
        cases hfp : fullPath i with
        | nil => rw [hfp] at hFP_hd; simp at hFP_hd
        | cons a as =>
          rw [hfp] at hFP_hd; simp only [List.head?_cons, Option.some.injEq] at hFP_hd
          subst hFP_hd; simp [xs, hfp]
      have hxs_len : xs.length = d - 1 := by
        have := congrArg List.length hFP_cons; simp [hFP_len] at this; omega
      have hxs_all : ∀ a ∈ xs, a ∈ A.univ := fun a ha =>
        hFP_all a (by rw [hFP_cons]; exact List.mem_cons_of_mem _ ha)
      refine ⟨hxs_len, ?_⟩
      have hmat := (hse xs hxs_len hxs_all).2
      rw [QFFormula.eval_bigOr] at hmat
      rcases hmat with ⟨φ, hφ, hφ_ev⟩
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hφ
      rcases hφ with ⟨r, hr, rfl⟩ | rfl
      · exfalso
        -- Show `A.holds 1 [val (sVarX r), val (sVarX (r + 1))]`!
        set val := applyStrat d k' stratY stratZ 1 [codeTree d 0 0] xs
          (applyLevel d k' 0 (codeTree d 0 0) y0 z0 (fun _ => 0))
        have hvalX : ∀ t (ht : t < d), val (sVarX t) = (fullPath i)[t]'(by omega) := fun t ht => by
          cases t with
          | zero =>
            dsimp only [val]
            rw [applyStrat_sVarX_lt _ _ xs 1 0 _ _ (by omega) (by omega), applyLevel_sVarX_self]
            simp [hFP_cons]
          | succ t' =>
            dsimp only [val]
            have h1 : t' + 1 = 1 + t' := by omega
            conv_lhs => rw [h1]
            rw [applyStrat_sVarX_at _ _ xs 1 t' [codeTree d 0 0] _ (by omega) (by omega)]
            simp [hFP_cons]
        have hpr_r : A.holds 1 [val (sVarX r), val (sVarX (r + 1))] := by
          rw [hvalX r (by omega), hvalX (r + 1) (by omega), hpr_iff]
          dsimp only [fullPath]
          simp only [← hPeq]
          by_cases hrp : r + 1 < P.length
          · left
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_map]
            obtain ⟨hpos, hpar_eq⟩ := hPstep r hrp
            exact ⟨P[r + 1], hPall _ (List.getElem_mem _), hpos, by rw [hpar_eq], rfl⟩
          · right
            by_cases hreq : r + 1 = P.length
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_map, List.getElem_map, List.getElem_range]
              have hlast_eq : P[r]'(by omega) = i := by
                have hgl : P.getLast? = P[P.length - 1]? := List.getLast?_eq_getElem?
                rw [hPlast, List.getElem?_eq_getElem (by omega)] at hgl
                have hri : r = P.length - 1 := by omega
                subst hri; exact Option.some.inj hgl.symm
              refine ⟨i, hi, 0, by omega, by rw [hlast_eq], ?_⟩
              have hz : r + 1 - (P.map (fun v => codeTree d v 0)).length = 0 := by simp; omega
              rw [hz]
            · rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
              have hidx : r + 1 - (P.map (fun v => codeTree d v 0)).length =
                  (r - (P.map (fun v => codeTree d v 0)).length) + 1 := by simp; omega
              rw [hidx]
              exact ⟨i, hi, r - (P.map (fun v => codeTree d v 0)).length + 1, by simp; omega,
                rfl, rfl⟩
        exact hφ_ev hpr_r
      · exact hφ_ev
    -- Helper: value chosen by `(y0, z0, stratY, stratZ)` at the end of prefix `Q` (`ℓ + 1 ≤ d`)
    let chosenY (Q : List ℕ) (r : ℕ) : ℕ :=
      if Q.length ≤ 1 then y0 r else stratY Q r
    let chosenZ (Q : List ℕ) (r : ℕ) : ℕ :=
      if Q.length ≤ 1 then z0 r else stratZ Q r
    have hval_chosen : ∀ i < T₀.length, ∀ t (ht : t < (rootPathNodes T₀ d i).length), ∀ r < k',
        let xs := (fullPath i).tail
        let val := applyStrat d k' stratY stratZ 1 [codeTree d 0 0] xs
          (applyLevel d k' 0 (codeTree d 0 0) y0 z0 (fun _ => 0))
        let pref := ((rootPathNodes T₀ d i).take (t + 1)).map (fun v => codeTree d v 0)
        val (sVarX t) = codeTree d ((rootPathNodes T₀ d i)[t]'ht) 0 ∧
        val (sVarY d k' t r) = chosenY pref r ∧
        val (sVarZ d k' t r) = chosenZ pref r := by
      intro i hi t ht r hr
      obtain ⟨P, hPlen, hPhd, _, _, _, hPeq⟩ := hpath_ex i hi
      have hPpos : 0 < P.length := by cases P with | nil => simp at hPhd | cons _ _ => simp
      have hFP_cons : fullPath i = codeTree d 0 0 :: (fullPath i).tail := by
        have hFP_hd : (fullPath i).head? = some (codeTree d 0 0) := by
          dsimp only [fullPath]; rw [← hPeq]
          cases P with
          | nil => simp at hPhd
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq] at hPhd; subst hPhd; rfl
        cases hfp : fullPath i with
        | nil => rw [hfp] at hFP_hd; simp at hFP_hd
        | cons a as =>
          rw [hfp] at hFP_hd; simp only [List.head?_cons, Option.some.injEq] at hFP_hd
          subst hFP_hd; simp
      have hxs_len : (fullPath i).tail.length = d - 1 := (hpsi_at i hi).1
      simp only [← hPeq] at ht ⊢
      cases t with
      | zero =>
        have hP0 : P[0]'hPpos = 0 := by
          cases P with
          | nil => simp at hPpos
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq] at hPhd; exact hPhd
        refine ⟨?_, ?_, ?_⟩
        · rw [applyStrat_sVarX_lt _ _ _ 1 0 _ _ (by omega) (by omega), applyLevel_sVarX_self, hP0]
        · rw [applyStrat_sVarY_lt _ _ _ 1 0 r _ _ (by omega) (by omega) hr,
            applyLevel_sVarY_self (by omega) hr]
          simp [chosenY]
        · rw [applyStrat_sVarZ_lt _ _ _ 1 0 r _ _ (by omega) (by omega) hr,
            applyLevel_sVarZ_self (by omega) hr]
          simp [chosenZ]
      | succ t' =>
        have hadd : t' + 1 = 1 + t' := by omega
        have hptake : (codeTree d 0 0 :: ((fullPath i).tail).take (t' + 1)) =
            (P.take (t' + 2)).map (fun v => codeTree d v 0) := by
          have h1 : codeTree d 0 0 :: (fullPath i).tail.take (t' + 1) =
              (fullPath i).take (t' + 2) := by
            conv_rhs => rw [hFP_cons]
            rfl
          rw [h1]; dsimp only [fullPath]; rw [← hPeq]
          rw [List.take_append_of_le_length (by simp; omega), List.map_take]
        have hplen : ¬ ((P.take (t' + 2)).map (fun v => codeTree d v 0)).length ≤ 1 := by
          simp; omega
        refine ⟨?_, ?_, ?_⟩
        · conv_lhs => rw [hadd]
          rw [applyStrat_sVarX_at _ _ _ 1 t' [codeTree d 0 0] _ (by omega) (by omega)]
          have hFP_len : (fullPath i).length = d := by
            rw [hFP_cons, List.length_cons, hxs_len]; omega
          have hget : (fullPath i).tail[t']'(by omega) = (fullPath i)[t' + 1]'(by omega) :=
            List.getElem_tail (by omega)
          rw [hget]; dsimp only [fullPath]; simp only [← hPeq]
          rw [List.getElem_append_left (by simp; omega), List.getElem_map]
        · conv_lhs => rw [hadd]
          rw [applyStrat_sVarY_at _ _ _ 1 t' r [codeTree d 0 0] _ (by omega) (by omega) hr]
          dsimp only [chosenY]
          rw [List.singleton_append, hptake]; simp only [hplen, ↓reduceIte]
        · conv_lhs => rw [hadd]
          rw [applyStrat_sVarZ_at _ _ _ 1 t' r [codeTree d 0 0] _ (by omega) (by omega) hr]
          dsimp only [chosenZ]
          rw [List.singleton_append, hptake]; simp only [hplen, ↓reduceIte]
    -- For every original node `i < T₀.length`, the `k'` chosen `y`-values at the last node of `P_i`
    -- cover the entire `k'`-element bag `fullBag i 0` (by pigeonhole!).
    have hcover : ∀ i < T₀.length, ∀ u ∈ (T₀.getD i (0, [])).2,
        let pref := (rootPathNodes T₀ d i).map (fun v => codeTree d v 0)
        ∃ r < k', chosenY pref r = codeOrigVert u ∧
          ∃ a, (u, a) ∈ I.domains ∧ chosenZ pref r = codeOrigVal M u a := by
      intro i hi u hu
      obtain ⟨P, hPlen, hPhd, hPlast, _, _, hPeq⟩ := hpath_ex i hi
      have hPpos : 0 < P.length := by cases P with | nil => simp at hPhd | cons _ _ => simp
      set t := P.length - 1
      have ht_lt : t < (rootPathNodes T₀ d i).length := by rw [← hPeq]; omega
      have hPt_eq : (rootPathNodes T₀ d i)[t]'ht_lt = i := by
        simp only [← hPeq]
        have hgl : P.getLast? = P[P.length - 1]? := List.getLast?_eq_getElem?
        rw [hPlast, List.getElem?_eq_getElem (by omega)] at hgl
        exact Option.some.inj hgl.symm
      have hpref_eq : ((rootPathNodes T₀ d i).take (t + 1)).map (fun v => codeTree d v 0) =
          (rootPathNodes T₀ d i).map (fun v => codeTree d v 0) := by
        rw [← hPeq, show t + 1 = P.length by omega, List.take_length]
      set pref := (rootPathNodes T₀ d i).map (fun v => codeTree d v 0)
      set xs := (fullPath i).tail
      set val := applyStrat d k' stratY stratZ 1 [codeTree d 0 0] xs
        (applyLevel d k' 0 (codeTree d 0 0) y0 z0 (fun _ => 0))
      have hpsi := (hpsi_at i hi).2
      rw [mkSigmaPsi_eq, QFFormula.eval_bigAnd] at hpsi
      -- Extract bag membership, pairwise distinctness, and dm membership at level `t`
      have hbag_r : ∀ r < k', chosenY pref r ∈ fullBag i 0 := by
        intro r hr
        have hvc := hval_chosen i hi t ht_lt r hr
        rw [hPt_eq, hpref_eq] at hvc
        have h2 := hpsi (.rel 2 [sVarX t, sVarY d k' t r]) (by
          simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          left; left; left; exact ⟨t, by omega, r, hr, rfl⟩)
        simp only [QFFormula.eval_rel, List.map_cons, List.map_nil, hvc.1, hvc.2.1,
          FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ, List.getD_cons_zero,
          List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
          List.cons.injEq, and_true] at h2
        rcases h2 with ⟨i', hi', u', hu', ht_eq, hy_eq⟩ | ⟨i', hi', s', hs', p', hp', ht_eq, hy_eq⟩
        · obtain ⟨rfl, _⟩ := codeTree_inj (by omega) (by omega) ht_eq
          rw [← hy_eq]; dsimp only [fullBag]; simp only [beq_self_eq_true, ↓reduceIte]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨u', hu', rfl⟩)
        · obtain ⟨rfl, rfl⟩ := codeTree_inj hs' (by omega) ht_eq
          rw [← hy_eq]; dsimp only [fullBag]; simp only [beq_self_eq_true, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨p', List.mem_range.mpr hp', rfl⟩)
      have hinj_r : ∀ r₁ < k', ∀ r₂ < k', chosenY pref r₁ = chosenY pref r₂ → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        have hord : r₁ < r₂ ∨ r₂ < r₁ := lt_or_gt_of_ne hne
        rcases hord with hlt | hlt
        · have hvc1 := hval_chosen i hi t ht_lt r₁ hr₁
          have hvc2 := hval_chosen i hi t ht_lt r₂ hr₂
          dsimp only at hvc1 hvc2
          rw [hpref_eq] at hvc1 hvc2
          have hneq := hpsi (.neg (.eq (sVarY d k' t r₁) (sVarY d k' t r₂))) (by
            simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
              List.mem_filter, decide_eq_true_eq]
            left; left; right; exact ⟨t, by omega, r₁, hr₁, r₂, ⟨hr₂, hlt⟩, rfl⟩)
          simp only [QFFormula.eval_eq, QFFormula.eval_neg] at hneq
          rw [hvc1.2.1, hvc2.2.1] at hneq
          exact hneq heq
        · have hvc1 := hval_chosen i hi t ht_lt r₂ hr₂
          have hvc2 := hval_chosen i hi t ht_lt r₁ hr₁
          dsimp only at hvc1 hvc2
          rw [hpref_eq] at hvc1 hvc2
          have hneq := hpsi (.neg (.eq (sVarY d k' t r₂) (sVarY d k' t r₁))) (by
            simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
              List.mem_filter, decide_eq_true_eq]
            left; left; right; exact ⟨t, by omega, r₂, hr₂, r₁, ⟨hr₁, hlt⟩, rfl⟩)
          simp only [QFFormula.eval_eq, QFFormula.eval_neg] at hneq
          rw [hvc1.2.1, hvc2.2.1] at hneq
          exact hneq heq.symm
      -- Pigeonhole via `Finset.eq_of_subset_of_card_le`!
      let S_img : Finset ℕ := (Finset.range k').image (chosenY pref)
      let S_bag : Finset ℕ := (fullBag i 0).toFinset
      have hsub : S_img ⊆ S_bag := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        exact List.mem_toFinset.mpr (hbag_r r (Finset.mem_range.mp hr))
      have hcard_img : S_img.card = k' := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h =>
          hinj_r a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h), Finset.card_range]
      have hcard_bag : S_bag.card = k' := by
        rw [List.toFinset_card_of_nodup (hfullBag_nodup i hi 0 (by omega)),
          hfullBag_len i hi 0 (by omega)]
      have hS_eq : S_img = S_bag := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_in_bag : codeOrigVert u ∈ S_bag := by
        rw [List.mem_toFinset]; dsimp only [fullBag]; simp only [beq_self_eq_true, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
      rw [← hS_eq] at hu_in_bag
      obtain ⟨r, hr, hYr⟩ := Finset.mem_image.mp hu_in_bag
      have hr' : r < k' := Finset.mem_range.mp hr
      -- Now extract `a` from `dm(chosenY pref r, chosenZ pref r)`!
      have hvc := hval_chosen i hi t ht_lt r hr'
      dsimp only at hvc
      rw [hpref_eq] at hvc
      have h3 := hpsi (.rel 3 [sVarY d k' t r, sVarZ d k' t r]) (by
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        left; right; exact ⟨t, by omega, r, hr', rfl⟩)
      simp only [QFFormula.eval_rel, List.map_cons, List.map_nil] at h3
      rw [hvc.2.1, hvc.2.2, hYr] at h3
      simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
        List.getD_cons_zero,
        List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter,
        List.cons.injEq, and_true] at h3
      rcases h3 with ⟨p, ⟨hp_dom, _⟩, hp_v, hp_val⟩ | ⟨i', _, s', _, p', _, hv_eq, _⟩
      · have hpu : p.1 = u := codeOrigVert_inj hp_v
        refine ⟨r, hr', hYr, p.2, by rwa [← hpu], by rw [← hp_val, hpu]⟩
      · exact absurd hv_eq.symm (codeOrigVert_ne_codeDummyVert _ _ _ _ _ _)
    -- Build the satisfying assignment `η : ℕ → ℕ` using `Classical.choose`
    have hdom_all : ∀ u ∈ G.vertices, ∃ i < T₀.length, u ∈ (T₀.getD i (0, [])).2 := by
      intro u hu
      have hTne : T.isEmpty = false := by
        cases hTcase : T with
        | nil =>
          rcases hT.1 with hemp | hpos
          · rw [hemp] at hu; exact nomatch hu
          · rw [hTcase] at hpos; simp at hpos
        | cons _ _ => rfl
      obtain ⟨i, hi, hui⟩ := hT.2.2.1 u hu
      refine ⟨i, by simp [T₀, hTne, hi], ?_⟩
      simp only [T₀, hTne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem _ _ hi]
      exact hui
    -- For each `u ∈ G.vertices`, choose its unique bag `i`, slot `r < k'`, and domain value `a`
    classical
    have hex_u : ∀ u : {v // v ∈ G.vertices},
        ∃ (i r a : ℕ), i < T₀.length ∧ u.1 ∈ (T₀.getD i (0, [])).2 ∧ r < k' ∧
          chosenY ((rootPathNodes T₀ d i).map (fun v => codeTree d v 0)) r = codeOrigVert u.1 ∧
          (u.1, a) ∈ I.domains ∧
          chosenZ ((rootPathNodes T₀ d i).map (fun v => codeTree d v 0)) r =
            codeOrigVal M u.1 a := by
      intro u
      obtain ⟨i, hi, hui⟩ := hdom_all u.1 u.2
      obtain ⟨r, hr, hYr, a, hua, hZr⟩ := hcover i hi u.1 hui
      exact ⟨i, r, a, hi, hui, hr, hYr, hua, hZr⟩
    choose bagOf slotOf valOf hbagLt hbagMem hslotLt hslotY hvalDom hslotZ using hex_u
    let η : ℕ → ℕ := fun u => if hu : u ∈ G.vertices then valOf ⟨u, hu⟩ else 0
    have hη : ∀ w (hw : w ∈ G.vertices), η w = valOf ⟨w, hw⟩ := fun w hw => by
      dsimp only [η]; split_ifs; rfl
    refine ⟨η, fun u hu => by rw [hη u hu]; exact hvalDom ⟨u, hu⟩, fun u hu v hv huv => ?_⟩
    -- Edge constraint check using ancestor comparability in `T₀`!
    set iu := bagOf ⟨u, hu⟩
    set iv := bagOf ⟨v, hv⟩
    have hTne : T.isEmpty = false := by
      cases hTcase : T with
      | nil =>
        rcases hT.1 with hemp | hpos
        · rw [hemp] at hu; exact nomatch hu
        · rw [hTcase] at hpos; simp at hpos
      | cons _ _ => rfl
    have hT₀_eq : T₀ = T := by simp [T₀, hTne]
    have hiu_T : iu < T.length := by simpa [hT₀_eq] using hbagLt ⟨u, hu⟩
    have hiv_T : iv < T.length := by simpa [hT₀_eq] using hbagLt ⟨v, hv⟩
    have hu_T : u ∈ T[iu].2 := by
      have h := hbagMem ⟨u, hu⟩
      rw [hT₀_eq] at h
      rwa [List.getD_eq_getElem _ _ hiu_T] at h
    have hv_T : v ∈ T[iv].2 := by
      have h := hbagMem ⟨v, hv⟩
      rw [hT₀_eq] at h
      rwa [List.getD_eq_getElem _ _ hiv_T] at h
    have hanc : T₀.IsAncestor iu iv ∨ T₀.IsAncestor iv iu := by
      rw [hT₀_eq]; exact hT.2.2.2.2 iu hiu_T iv hiv_T u hu_T v hv_T huv
    -- Helper: if `i₁` is an ancestor of `i₂`, `rootPathNodes T₀ d i₁ <+: rootPathNodes T₀ d i₂`
    have hpref_anc : ∀ i₁ i₂, i₁ < T₀.length → i₂ < T₀.length → T₀.IsAncestor i₁ i₂ →
        rootPathNodes T₀ d i₁ <+: rootPathNodes T₀ d i₂ := by
      intro i₁ i₂ hi₁ hi₂ ⟨r, hr⟩
      -- Both reach 0 in `≤ d` steps, and `rootPathNodes` is independent of fuel
      have hreach_d : ∀ w < T₀.length, (T₀.parentOf)^[d] w = 0 := fun w hw => by
        obtain ⟨m, hm, hm0⟩ := hT₀_depth w hw
        have hstep0 : ∀ s, (T₀.parentOf)^[s] 0 = 0 := fun s => by
          induction s with
          | zero => rfl
          | succ s ih => rw [Function.iterate_succ_apply', ih, hT₀_par0]
        rw [show d = (d - m) + m by omega, Function.iterate_add_apply, hm0, hstep0]
      have hgen : ∀ (a b w : ℕ), w < T₀.length →
          (T₀.parentOf)^[a] w = 0 → (T₀.parentOf)^[b] w = 0 →
          rootPathNodes T₀ a w = rootPathNodes T₀ b w := by
        intro a
        induction a with
        | zero =>
          intro b w _ ha hb
          simp only [Function.iterate_zero, id_eq] at ha; subst ha
          cases b <;> simp [rootPathNodes_zero, rootPathNodes_succ]
        | succ a iha =>
          intro b w hw ha hb
          by_cases hw0 : w = 0
          · subst hw0; cases b <;> simp [rootPathNodes_zero, rootPathNodes_succ]
          · cases b with
            | zero => simp only [Function.iterate_zero, id_eq] at hb; exact absurd hb hw0
            | succ b =>
              have hbeq : (w == 0) = false := beq_false_of_ne hw0
              simp only [rootPathNodes_succ, hbeq, Bool.false_eq_true, ↓reduceIte]
              congr 1
              exact iha b (T₀.parentOf w) ((hT₀_par w hw (Nat.pos_of_ne_zero hw0)).trans hw)
                (by simpa [Function.iterate_succ_apply] using ha)
                (by simpa [Function.iterate_succ_apply] using hb)
      have hstep_anc : ∀ (s w : ℕ), w < T₀.length → (T₀.parentOf)^[s] w = i₁ →
          rootPathNodes T₀ d i₁ <+: rootPathNodes T₀ d w := by
        intro s
        induction s with
        | zero =>
          intro w _ hw; simp only [Function.iterate_zero, id_eq] at hw; subst hw
          exact List.prefix_refl _
        | succ s ihs =>
          intro w hw hsw
          by_cases hw0 : w = 0
          · subst hw0
            have hstep0 : ∀ q, (T₀.parentOf)^[q] 0 = 0 := fun q => by
              induction q with
              | zero => rfl
              | succ q ih => rw [Function.iterate_succ_apply', ih, hT₀_par0]
            rw [hstep0] at hsw; subst hsw; exact List.prefix_refl _
          · have hp_lt : T₀.parentOf w < T₀.length :=
              (hT₀_par w hw (Nat.pos_of_ne_zero hw0)).trans hw
            have hsub :=
              ihs (T₀.parentOf w) hp_lt (by simpa [Function.iterate_succ_apply] using hsw)
            have hbeq : (w == 0) = false := beq_false_of_ne hw0
            have hpw : rootPathNodes T₀ (d + 1) w =
                rootPathNodes T₀ d (T₀.parentOf w) ++ [w] := by
              simp [rootPathNodes_succ, hbeq]
            have hreach_d1 : (T₀.parentOf)^[d + 1] w = 0 := by
              rw [Function.iterate_succ_apply', hreach_d w hw, hT₀_par0]
            rw [hgen d (d + 1) w hw (hreach_d w hw) hreach_d1, hpw]
            exact hsub.trans (List.prefix_append _ _)
      exact hstep_anc r i₂ hi₂ hr
    -- Use the deeper node `jmax` whose root path contains both `iu` and `iv`!
    have hnot_forb : ∀ (a b : {x // x ∈ G.vertices}), T₀.IsAncestor (bagOf a) (bagOf b) →
        ¬ A.holds 4 [codeOrigVal M a.1 (valOf a), codeOrigVal M b.1 (valOf b)] := by
      intro a b hab
      have hpr := hpref_anc (bagOf a) (bagOf b) (hbagLt a) (hbagLt b) hab
      obtain ⟨Pa, hPalen, hPahd, _, _, _, hPaeq⟩ := hpath_ex (bagOf a) (hbagLt a)
      obtain ⟨Pb, hPblen, hPbhd, _, _, _, hPbeq⟩ := hpath_ex (bagOf b) (hbagLt b)
      have hPapos : 0 < Pa.length := by cases Pa with | nil => simp at hPahd | cons _ _ => simp
      have hPbpos : 0 < Pb.length := by cases Pb with | nil => simp at hPbhd | cons _ _ => simp
      have hPa_le_Pb : Pa.length ≤ Pb.length := by
        rw [← hPaeq, ← hPbeq] at hpr; exact hpr.length_le
      have htake_a :
          (rootPathNodes T₀ d (bagOf b)).take Pa.length = rootPathNodes T₀ d (bagOf a) := by
        rw [← hPaeq, ← hPbeq] at hpr ⊢
        obtain ⟨tail, rfl⟩ := hpr
        simp
      have htake_b :
          (rootPathNodes T₀ d (bagOf b)).take Pb.length = rootPathNodes T₀ d (bagOf b) := by
        rw [← hPbeq, List.take_length]
      set ta := Pa.length - 1
      set tb := Pb.length - 1
      have hvc_a := hval_chosen (bagOf b) (hbagLt b) ta (by rw [← hPbeq]; omega)
        (slotOf a) (hslotLt a)
      have hvc_b := hval_chosen (bagOf b) (hbagLt b) tb (by rw [← hPbeq]; omega)
        (slotOf b) (hslotLt b)
      dsimp only at hvc_a hvc_b
      rw [show ta + 1 = Pa.length by omega, htake_a] at hvc_a
      rw [show tb + 1 = Pb.length by omega, htake_b] at hvc_b
      have hpsi := (hpsi_at (bagOf b) (hbagLt b)).2
      rw [mkSigmaPsi_eq, QFFormula.eval_bigAnd] at hpsi
      have h4 := hpsi (.neg (.rel 4 [sVarZ d k' ta (slotOf a), sVarZ d k' tb (slotOf b)])) (by
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        right; exact ⟨ta, by omega, slotOf a, hslotLt a, tb, by omega, slotOf b, hslotLt b, rfl⟩)
      simp only [QFFormula.eval_rel, QFFormula.eval_neg, List.map_cons, List.map_nil] at h4
      rw [hvc_a.2.2, hvc_b.2.2, hslotZ a, hslotZ b] at h4
      exact h4
    have hnot_forb_uv : ¬ A.holds 4 [codeOrigVal M u (valOf ⟨u, hu⟩),
        codeOrigVal M v (valOf ⟨v, hv⟩)] := by
      rcases hanc with h1 | h2
      · exact hnot_forb ⟨u, hu⟩ ⟨v, hv⟩ h1
      · intro hforb
        apply hnot_forb ⟨v, hv⟩ ⟨u, hu⟩ h2
        -- Symmetry of `forb`!
        simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
          List.getD_cons_zero, List.mem_flatMap, List.mem_map, List.mem_filter,
          Bool.and_eq_true, Bool.not_eq_true', List.cons.injEq, and_true] at hforb ⊢
        obtain ⟨p, hp, q, ⟨hq, hadj, hnall⟩, hp_eq, hq_eq⟩ := hforb
        refine ⟨q, hq, p, ⟨hp, ?_, ?_⟩, hq_eq, hp_eq⟩
        · rw [isAdjB_eq_true_iff] at hadj ⊢; exact hadj.symm
        · cases hall : allowsB I q.1 p.1 q.2 p.2
          · rfl
          · exfalso
            have h1 := (allowsB_eq_true_iff I q.1 p.1 q.2 p.2).mp hall
            have h2 := (allowsB_eq_true_iff I p.1 q.1 p.2 q.2).mpr (I.allows_symm.mp h1)
            rw [h2] at hnall; simp at hnall
    by_contra hnall
    apply hnot_forb_uv
    simp only [FinRelStruct.holds_eq, A, buildSigmaStruct_eq, List.getD_cons_succ,
      List.getD_cons_zero,
      List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_true, beq_iff_eq]
    refine ⟨(u, valOf ⟨u, hu⟩), ⟨hvalDom ⟨u, hu⟩, u, hu, rfl⟩,
      (v, valOf ⟨v, hv⟩), ⟨⟨hvalDom ⟨v, hv⟩, v, hv, rfl⟩,
        (isAdjB_eq_true_iff G u v).mpr huv, ?_⟩, rfl⟩
    cases hall : allowsB I u v (valOf ⟨u, hu⟩) (valOf ⟨v, hv⟩)
    · rfl
    · exfalso
      have h1 := (allowsB_eq_true_iff I u v (valOf ⟨u, hu⟩) (valOf ⟨v, hv⟩)).mp hall
      exact hnall (by rw [hη u hu, hη v hv]; exact h1)

end Papers.arxiv_2208_12543
