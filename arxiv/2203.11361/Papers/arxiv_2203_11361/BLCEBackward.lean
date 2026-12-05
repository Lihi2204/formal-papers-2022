module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Aracena, Florian Bridoux, Luis Gómez,
   Lilian Salinas, "Complexity of limit cycles with block-sequential update schedules in
   conjunctive networks", arXiv:2203.11361, https://arxiv.org/abs/2203.11361. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11361.BLCEConstruction

/-!
# Structural Properties and Backward Direction for `D^{ψ, k}`

Strong connectivity, non-triviality, looplessness, and backward correctness
(`G ∈ kBLCE k → φ.compact.Satisfiable`) of the `D^{ψ, k}` reduction digraph (`k ≥ 2`).

## Main results

* `Papers.arxiv_2203_11361.blceDigraph_props_and_back`: `D^{ψ, k}` is strongly connected,
  non-trivial, and loopless, and any `k`-BLCE schedule yields a satisfying assignment for `ψ`.
-/

public section

namespace Papers.arxiv_2203_11361

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private theorem getElem_eq {α : Type*} {l : List α} {i j : ℕ} {hi : i < l.length}
    {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

/-- Any `k`-labeling on a strongly connected digraph admits a `ℤ/kℤ` potential anchored at `v₀`. -/
private theorem exists_potential_of_isKLabeling {V : Type*}
    (D : Digraph V) (hSC : IsStronglyConnected D) (lab : V → V → Bool)
    {k : ℕ} (hk : 2 ≤ k) (hklab : IsKLabeling D lab k) (v₀ : V) :
    ∃ pot : V → Fin k, (pot v₀).val = 0 ∧
      ∀ u v : V, D.Adj u v → (pot v).val = ((pot u).val + if lab u v then 1 else 0) % k := by
  let Step : (V × ℕ) → (V × ℕ) → Prop :=
    fun x y => D.Adj x.1 y.1 ∧ y.2 = x.2 + if lab x.1 y.1 then 1 else 0
  have hreach_any : ∀ x y : V, Relation.ReflTransGen D.Adj x y →
      ∃ q : ℕ, Relation.ReflTransGen Step (x, 0) (y, q) := by
    intro x y h
    induction h with
    | refl => exact ⟨0, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q + if lab a b then 1 else 0, hq.tail ⟨hab, rfl⟩⟩
  have hreach_step : ∀ v : V, ∃ q : ℕ, Relation.ReflTransGen Step (v₀, 0) (v, q) :=
    fun v => hreach_any v₀ v (hSC v₀ v)
  have hstep_closed : ∀ {a b : V} {p q : ℕ},
      Relation.ReflTransGen Step (a, 0) (b, p) →
      Relation.ReflTransGen Step (b, 0) (a, q) → k ∣ p + q := by
    have hshift : ∀ {x y : V × ℕ}, Relation.ReflTransGen Step x y →
        ∀ t : ℕ, Relation.ReflTransGen Step (x.1, x.2 + t) (y.1, y.2 + t) := by
      intro x y h t; induction h with
      | refl => exact .refl
      | @tail u v _ huv ih => refine ih.tail ⟨huv.1, ?_⟩; dsimp; rw [huv.2]; omega
    intro a b p q hp hq
    have hloop : Relation.ReflTransGen Step (a, 0) (a, p + q) := by
      have hq' := hshift hq p; simp only [Nat.zero_add] at hq'
      rw [Nat.add_comm q p] at hq'; exact hp.trans hq'
    have hstep_list : ∀ {x y : V × ℕ}, Relation.ReflTransGen Step x y →
        x.2 ≤ y.2 ∧ (x = y ∨ ∃ l : List V, l ≠ [] ∧
          (∀ h : l ≠ [], l.head h = x.1) ∧
          (∀ i : ℕ, (hi : i + 1 < l.length) → D.Adj l[i] l[i + 1]) ∧
          (∀ h : l ≠ [], D.Adj (l[l.length - 1]'(by
            have := List.length_pos_of_ne_nil h; omega)) y.1) ∧
          (List.finRange l.length).countP (fun i =>
            if hi : i.val + 1 < l.length then lab l[i] l[i.val + 1]
            else lab l[i] y.1) = y.2 - x.2) := by
      intro x y h; induction h with
      | refl => exact ⟨le_rfl, Or.inl rfl⟩
      | @tail u v _ h2 ih =>
        obtain ⟨hle, hcase⟩ := ih
        refine ⟨by have := h2.2; omega, Or.inr ?_⟩
        rcases hcase with rfl | ⟨l, hlne, hlh, hla, hllast, hlcnt⟩
        · refine ⟨[x.1], List.cons_ne_nil _ _, fun _ => rfl, fun _ hi => by simp at hi,
            fun _ => by simpa using h2.1, ?_⟩
          have hv2 : v.2 - x.2 = if lab x.1 v.1 then 1 else 0 := by have := h2.2; omega
          rw [hv2]; cases hl : lab x.1 v.1 <;> simp [List.finRange_succ, hl]
        · refine ⟨l ++ [u.1], List.append_ne_nil_of_left_ne_nil hlne _,
            fun _ => by rw [List.head_append_of_ne_nil hlne, hlh hlne], ?_, ?_, ?_⟩
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hilt : i + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
              exact hla i hilt
            · have hieq : i = l.length - 1 := by omega
              have hzero : i + 1 - l.length = 0 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                getElem_eq (hj := by simp) hzero, List.getElem_singleton]
              have hget : l[i]'(by omega) = l[l.length - 1]'(by omega) := by
                subst hieq; rfl
              rw [hget]; exact hllast hlne
          · intro _
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
            rw [List.getElem_append_right le_rfl]; simp [h2.1]
          · have hsplit : List.finRange (l ++ [u.1]).length =
                (List.finRange l.length).map (fun i => ⟨i.val, by
                  simp only [List.length_append, List.length_singleton]; omega⟩) ++
                [⟨l.length, by simp⟩] := by
              apply List.ext_getElem; · simp
              · intro i hi1 hi2
                simp only [List.length_finRange, List.length_append,
                  List.length_singleton] at hi1
                rw [List.getElem_finRange]
                by_cases hil : i < l.length
                · rw [List.getElem_append_left (by simp [hil]), List.getElem_map,
                    List.getElem_finRange]; rfl
                · rw [List.getElem_append_right (by simp; omega)]
                  simp only [List.length_map, List.length_finRange,
                    show i - l.length = 0 by omega, List.getElem_singleton]
                  apply Fin.ext; dsimp; omega
            rw [hsplit, List.countP_append, List.countP_map, List.countP_singleton]
            have hleft : (List.finRange l.length).countP ((fun i : Fin (l ++ [u.1]).length =>
                if hi : i.val + 1 < (l ++ [u.1]).length then
                  lab (l ++ [u.1])[i] (l ++ [u.1])[i.val + 1]
                else lab (l ++ [u.1])[i] v.1) ∘ fun i => ⟨i.val, by
                  simp only [List.length_append, List.length_singleton]; omega⟩) =
                u.2 - x.2 := by
              rw [← hlcnt]; congr 1; funext ⟨i, hi⟩
              simp only [Function.comp_def, Fin.getElem_fin]
              have hilt : i + 1 < (l ++ [u.1]).length := by simp; omega
              simp only [hilt, ↓reduceDIte]
              rw [List.getElem_append_left hi]
              split_ifs with hlt
              · rw [List.getElem_append_left hlt]
              · have hzero : i + 1 - l.length = 0 := by omega
                rw [List.getElem_append_right (by omega),
                  getElem_eq (hj := by simp) hzero, List.getElem_singleton]
            rw [hleft]
            dsimp only
            have hnot : ¬(l.length + 1 < (l ++ [u.1]).length) := by simp
            simp only [Fin.getElem_fin, hnot, ↓reduceDIte, List.getElem_append_right le_rfl,
              Nat.sub_self, List.getElem_singleton]
            have hv2 := h2.2
            cases hl : lab u.1 v.1 <;> simp only [hl, Bool.false_eq_true, ↓reduceIte] at hv2 ⊢ <;>
              omega
    obtain ⟨-, hcase⟩ := hstep_list hloop
    rcases hcase with h0 | ⟨c, hcne, hch, hca, hclast, hccnt⟩
    · have : p + q = 0 := by have := congrArg Prod.snd h0; simp at this; omega
      simp [this]
    · have hc : IsClosedWalk D c := by
        refine ⟨hcne, fun ⟨i, hi⟩ => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hi1 : i + 1 < c.length
        · rw [getElem_eq (hj := hi1) (Nat.mod_eq_of_lt hi1)]; exact hca i hi1
        · have hieq : i = c.length - 1 := by omega
          have hmod : (i + 1) % c.length = 0 := by
            rw [show i + 1 = c.length by omega, Nat.mod_self]
          rw [getElem_eq (hj := List.length_pos_of_ne_nil hcne) hmod,
            ← List.head_eq_getElem hcne, hch hcne]
          have hget : c[i]'hi = c[c.length - 1]'(by omega) := by subst hieq; rfl
          rw [hget]; exact hclast hcne
      have hdvd := dvd_posArcCount_of_isClosedWalk hklab c hc
      have hcnt_eq : posArcCount lab c = p + q := by
        rw [show p + q = (p + q) - 0 from (Nat.sub_zero _).symm, ← hccnt]
        exact posArcCount_eq_countP_of_eq _ fun ⟨i, hi⟩ => by
          simp only [Fin.getElem_fin]
          by_cases hi1 : i + 1 < c.length
          · simp only [hi1, ↓reduceDIte]; rw [getElem_eq (hj := hi1) (Nat.mod_eq_of_lt hi1)]
          · have hmod : (i + 1) % c.length = 0 := by
              rw [show i + 1 = c.length by omega, Nat.mod_self]
            simp only [hi1, ↓reduceDIte]
            rw [getElem_eq (hj := List.length_pos_of_ne_nil hcne) hmod,
              ← List.head_eq_getElem hcne, hch hcne]
      rwa [← hcnt_eq]
  have hmod_uniq : ∀ {v : V} {p₁ p₂ : ℕ},
      Relation.ReflTransGen Step (v₀, 0) (v, p₁) →
      Relation.ReflTransGen Step (v₀, 0) (v, p₂) → p₁ % k = p₂ % k := by
    intro v p₁ p₂ h1 h2
    obtain ⟨q, hq⟩ := hreach_any v v₀ (hSC v v₀)
    have hm1 : (p₁ + q) % k = 0 := Nat.mod_eq_zero_of_dvd (hstep_closed h1 hq)
    have hm2 : (p₂ + q) % k = 0 := Nat.mod_eq_zero_of_dvd (hstep_closed h2 hq)
    have hsum : (p₁ % k + q % k) % k = (p₂ % k + q % k) % k := by
      rw [← Nat.add_mod, ← Nat.add_mod, hm1, hm2]
    have h1lt := Nat.mod_lt p₁ (by omega : 0 < k)
    have h2lt := Nat.mod_lt p₂ (by omega : 0 < k)
    have hqlt := Nat.mod_lt q (by omega : 0 < k)
    set a₁ := p₁ % k
    set a₂ := p₂ % k
    set b := q % k
    by_cases ha : a₁ + b < k <;> by_cases hb : a₂ + b < k
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hsum; omega
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hsum; omega
    · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hsum; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
  let pot : V → Fin k := fun v =>
    ⟨(Classical.choose (hreach_step v)) % k, Nat.mod_lt _ (by omega)⟩
  refine ⟨pot, ?_, ?_⟩
  · have := hmod_uniq (Classical.choose_spec (hreach_step v₀)) .refl
    simpa [pot] using this
  · intro u v huv
    have hu := Classical.choose_spec (hreach_step u)
    have hv := Classical.choose_spec (hreach_step v)
    have hstep_uv : Step (u, Classical.choose (hreach_step u))
        (v, Classical.choose (hreach_step u) + if lab u v then 1 else 0) := ⟨huv, rfl⟩
    have := hmod_uniq hv (hu.tail hstep_uv)
    simp only [pot]; rw [this, Nat.mod_add_mod]

/-- Along any `(k - 1)`-edge walk `l` from `src` to `dst`, equal potentials force every arc to be
`⊖` (giving a reverse path plus a concrete `⊖`-arc witness), while `pot src = 1, pot dst = 0`
forces every arc to be `⊕`. -/
private theorem path_dir_of_potential {V : Type*} (D : Digraph V) (lab : V → V → Bool)
    {k : ℕ} (hk : 2 ≤ k) (pot : V → Fin k)
    (hpot_arc : ∀ u v : V, D.Adj u v →
      (pot v).val = ((pot u).val + if lab u v then 1 else 0) % k)
    {src dst : V} (l : List V) (hlen : l.length = k)
    (hl0 : l[0]'(by omega) = src) (hllast : l[k - 1]'(by omega) = dst)
    (hlstep : ∀ r (hr : r + 1 < k), D.Adj (l[r]'(by omega)) (l[r + 1]'(by omega))) :
    ((pot src).val = (pot dst).val →
      Relation.ReflTransGen (reverseDigraph D lab).Adj dst src ∧
      ∃ w : V, D.Adj w dst ∧ lab w dst = false ∧
        Relation.ReflTransGen (reverseDigraph D lab).Adj w src) ∧
    ((pot src).val = 1 → (pot dst).val = 0 →
      Relation.ReflTransGen (reverseDigraph D lab).Adj src dst) := by
  let cnt := (List.finRange (k - 1)).countP (fun r =>
    lab (l[r.val]'(by omega)) (l[r.val + 1]'(by omega)))
  have hcnt_le : cnt ≤ k - 1 := (List.countP_le_length).trans (by simp)
  have htele : ∀ t (ht : t < k),
      (pot (l[t]'(by omega))).val =
        ((pot (l[0]'(by omega))).val +
          (List.finRange t).countP (fun r =>
            lab (l[r.val]'(by omega)) (l[r.val + 1]'(by omega)))) % k := by
    intro t
    induction t with
    | zero =>
      intro _; simp only [List.finRange_zero, List.countP_nil, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (pot _).isLt).symm
    | succ t ih =>
      intro ht
      rw [hpot_arc _ _ (hlstep t ht), ih (by omega), Nat.mod_add_mod]
      have hfr : List.finRange (t + 1) =
          (List.finRange t).map (fun i => ⟨i.val, by omega⟩) ++
          [⟨t, Nat.lt_succ_self t⟩] := by
        apply List.ext_getElem; · simp
        · intro i hi1 hi2
          simp only [List.length_finRange] at hi1; rw [List.getElem_finRange]
          by_cases hit : i < t
          · rw [List.getElem_append_left (by simp [hit]), List.getElem_map,
              List.getElem_finRange]; rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, show i - t = 0 by omega,
              List.getElem_singleton]
            apply Fin.ext; dsimp; omega
      rw [hfr, List.countP_append, List.countP_map, List.countP_singleton]
      congr 1
      cases lab (l[t]'(by omega)) (l[t + 1]'(by omega)) <;>
        simp [Nat.add_assoc, Function.comp_def]
  have hend := htele (k - 1) (by omega)
  rw [hl0, hllast] at hend
  have hneg_path : cnt = 0 →
      Relation.ReflTransGen (reverseDigraph D lab).Adj dst src ∧
      ∃ w : V, D.Adj w dst ∧ lab w dst = false ∧
        Relation.ReflTransGen (reverseDigraph D lab).Adj w src := by
    intro h0
    have hall : ∀ r (hr : r + 1 < k),
        lab (l[r]'(by omega)) (l[r + 1]'(by omega)) = false := by
      intro r hr
      rw [Bool.eq_false_iff]; intro ht
      have hmem : (⟨r, by omega⟩ : Fin (k - 1)) ∈ List.finRange (k - 1) :=
        List.mem_finRange _
      simp only [cnt, List.countP_eq_zero] at h0
      exact h0 ⟨r, by omega⟩ hmem ht
    have hto_src : ∀ t (ht : t < k),
        Relation.ReflTransGen (reverseDigraph D lab).Adj (l[t]'(by omega)) src := by
      intro t
      induction t with
      | zero => intro _; rw [hl0]
      | succ t ih =>
        intro ht
        exact Relation.ReflTransGen.head
          (Or.inr ⟨hlstep t ht, hall t ht⟩) (ih (by omega))
    refine ⟨by have := hto_src (k - 1) (by omega); rwa [hllast] at this,
      ⟨l[k - 2]'(by omega), ?_, ?_, hto_src (k - 2) (by omega)⟩⟩
    · have := hlstep (k - 2) (by omega)
      rwa [getElem_eq (hj := by omega) (show k - 2 + 1 = k - 1 by omega), hllast] at this
    · have := hall (k - 2) (by omega)
      rwa [getElem_eq (hj := by omega) (show k - 2 + 1 = k - 1 by omega), hllast] at this
  have hpos_path : cnt = k - 1 →
      Relation.ReflTransGen (reverseDigraph D lab).Adj src dst := by
    intro hk1
    have hall : ∀ r (hr : r + 1 < k),
        lab (l[r]'(by omega)) (l[r + 1]'(by omega)) = true := by
      intro r hr
      have hcnt' : (List.finRange (k - 1)).countP (fun r =>
          lab (l[r.val]'(by omega)) (l[r.val + 1]'(by omega))) =
          (List.finRange (k - 1)).length := by
        rw [List.length_finRange]; exact hk1
      exact (List.countP_eq_length.mp hcnt') ⟨r, by omega⟩ (List.mem_finRange _)
    suffices ∀ t (ht : t < k),
        Relation.ReflTransGen (reverseDigraph D lab).Adj src (l[t]'(by omega)) by
      have := this (k - 1) (by omega); rwa [hllast] at this
    intro t
    induction t with
    | zero => intro _; rw [hl0]
    | succ t ih =>
      intro ht
      exact (ih (by omega)).tail (Or.inl ⟨hlstep t ht, hall t ht⟩)
  refine ⟨fun heq => hneg_path ?_, fun h1 h0 => hpos_path ?_⟩
  · rw [heq] at hend
    have ha := (pot dst).isLt
    set a := (pot dst).val
    by_cases hsum : a + cnt < k
    · rw [Nat.mod_eq_of_lt hsum] at hend; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hend; omega
  · rw [h1, h0] at hend
    by_cases hsum : 1 + cnt < k
    · rw [Nat.mod_eq_of_lt hsum] at hend; omega
    · omega

/-- Step A of the backward proof: no vertex distinct from `a_k` can lie in the same SCC of the
reversed update digraph as `a_k`. -/
private theorem blce_ak_no_pos {k n m : ℕ} (hk : 2 ≤ k) {ψ : CNF ℕ}
    (hψ_len : ψ.length = m)
    (hψ_var_lt : ∀ j < m, ∀ p < 3, ((ψ.getD j []).getD p (0, true)).1 < n)
    {G : DigraphInstance}
    (hGadj : ∀ u v : Fin G.n, (toDigraph G).Adj u v ↔ blceAdj k n ψ u.val v.val = true)
    (ha1_lt : 0 < G.n) (hak_lt : 1 < G.n)
    (s' : BlockSchedule (Fin G.n)) (hklab' : IsKLabeling (toDigraph G) (updateLabel s') k)
    (l : List (Fin G.n)) (hlen : l.length = k)
    (hl0 : l[0]'(by omega) = ⟨0, ha1_lt⟩) (hllast : l[k - 1]'(by omega) = ⟨1, hak_lt⟩)
    (hlstep : ∀ r (hr : r + 1 < k), (toDigraph G).Adj (l[r]'(by omega)) (l[r + 1]'(by omega)))
    (hlmid : ∀ (r : ℕ), 0 < r → (hr : r + 1 < k) →
      (l[r]'(by omega)).val = (2 + 4 * n + 7 * m) + 0 * (k - 2) + (r - 1)) :
    ∀ u : Fin G.n,
      Relation.TransGen (reverseDigraph (toDigraph G) (updateLabel s')).Adj ⟨1, hak_lt⟩ u →
      Relation.TransGen (reverseDigraph (toDigraph G) (updateLabel s')).Adj u ⟨1, hak_lt⟩ →
      u = ⟨1, hak_lt⟩ := by
  let D := toDigraph G
  let base := 2 + 4 * n + 7 * m
  let d := k - 2
  have hbase_eq : base = 2 + 4 * n + 7 * m := rfl
  have hd_eq : d = k - 2 := rfl
  intro u h1u hu1
  have hno_forb : ¬HasForbiddenCycle D (updateLabel s') :=
    (lemma_car_updateDigraph D (updateLabel s')).mp ⟨s', fun _ _ _ => rfl⟩
  have hall_pos : ∀ {a b : Fin G.n},
      (reverseDigraph D (updateLabel s')).Adj a b →
      Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj b a →
      D.Adj a b ∧ updateLabel s' a b = true := by
    intro a b hab hba
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso; exact hno_forb ⟨a, b, h1, h2, hba⟩
  have hconst : ∀ {a b : Fin G.n},
      Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj a b →
      Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj b a →
      s'.block a = s'.block b := by
    have hle : ∀ {p q : Fin G.n},
        Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj p q →
        Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj q p →
        s'.block q ≤ s'.block p := by
      intro p q hpq
      induction hpq with
      | refl => intro _; exact le_rfl
      | @tail x y hpx hxy ih =>
        intro hyp
        have hpos_xy := (hall_pos hxy (hyp.trans hpx)).2
        rw [updateLabel_eq_true_iff] at hpos_xy
        exact hpos_xy.trans (ih ((Relation.ReflTransGen.single hxy).trans hyp))
    intro a b hab hba
    exact le_antisymm (hle hba hab) (hle hab hba)
  by_contra hne
  have hfirst : ∃ v : Fin G.n,
      (reverseDigraph D (updateLabel s')).Adj ⟨1, hak_lt⟩ v ∧
      Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj v ⟨1, hak_lt⟩ := by
    cases h1u using Relation.TransGen.head_induction_on with
    | single h => exact ⟨u, h, hu1.to_reflTransGen⟩
    | @head a b h1 h2 _ =>
      exact ⟨b, h1, h2.to_reflTransGen.trans hu1.to_reflTransGen⟩
  obtain ⟨v, hak_v, hv_ak⟩ := hfirst
  have hpos_ak_v := hall_pos hak_v hv_ak
  have hv_a1 : D.Adj v ⟨0, ha1_lt⟩ := by
    have h' : blceAdj k n ψ 1 v.val = true := (hGadj _ _).mp hpos_ak_v.1
    rw [hGadj]
    rw [blceAdj_eq_true_iff, hψ_len] at h' ⊢
    rcases h' with (((h0 | h1) | h2) | ⟨i, hi, h3⟩) | ⟨j, hj, h4⟩
    · rw [subPathArc_iff] at h0
      rcases h0 with ⟨_, h1, _⟩ | ⟨hd, h1 | h2 | h3⟩ <;> omega
    · rcases h1 with ⟨hxc, _⟩
      rcases hxc with ⟨i, _, hi | hi⟩ | ⟨j, _, p, _, hp⟩ <;> omega
    · left; left; left; right; exact ⟨h2.2, rfl⟩
    · rcases h3 with (((⟨h1, _⟩ | ⟨h1, _⟩) | h3) | h4) | h5
      · omega
      · omega
      · rw [subPathArc_iff] at h3
        rcases h3 with ⟨_, h1, _⟩ | ⟨hd, h1 | h2 | h3⟩ <;> omega
      · rw [subPathArc_iff] at h4
        rcases h4 with ⟨_, h1, _⟩ | ⟨hd, h1 | h2 | h3⟩ <;> omega
      · rw [subPathArc_iff] at h5
        rcases h5 with ⟨_, h1, _⟩ | ⟨hd, h1 | h2 | h3⟩ <;> omega
    · rcases h4 with ⟨h1, _⟩ | ⟨p, hp, ((⟨h1, _⟩ | ⟨h1, _⟩) | h3) | h4⟩
      · omega
      · omega
      · have := hψ_var_lt j hj p hp; split_ifs at h1 <;> omega
      · rw [subPathArc_iff] at h3
        rcases h3 with ⟨_, h1, _⟩ | ⟨hd, h1 | h2 | h3⟩ <;> omega
      · rw [subPathArc_iff] at h4
        rcases h4 with ⟨_, h1, _⟩ | ⟨hd, h1 | h2 | h3⟩ <;> omega
  have hl_in_scc : ∀ r (hr : r < k),
      Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj
        ⟨1, hak_lt⟩ (l[r]'(by omega)) ∧
      Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj
        (l[r]'(by omega)) ⟨1, hak_lt⟩ := by
    have huniq_in : ∀ (r : ℕ) (hr : r + 1 < k) (w : Fin G.n),
        D.Adj w (l[r + 1]'(by omega)) → w = l[r]'(by omega) := by
      intro r hr w hw
      have hw' : blceAdj k n ψ w.val (l[r + 1]'(by omega)).val = true := (hGadj _ _).mp hw
      have hval_r1 : (l[r + 1]'(by omega)).val =
          if r + 1 = k - 1 then 1 else base + r := by
        split_ifs with hlast
        · rw [getElem_eq (hj := by omega) hlast, hllast]
        · simpa [base, d] using hlmid (r + 1) (by omega) (by omega)
      have hval_r : (l[r]'(by omega)).val =
          if r = 0 then 0 else base + (r - 1) := by
        split_ifs with hr0
        · rw [getElem_eq (hj := by omega) hr0, hl0]
        · simpa [base, d] using hlmid r (by omega) (by omega)
      have hsub_no : ∀ (e src dst u : ℕ), 1 ≤ e → src < base → 2 ≤ dst → dst < base →
          subPathArc base e d src dst u (if r + 1 = k - 1 then 1 else base + r) = true →
          False := by
        intro e src dst u he hsrc hdst2 hdst hs
        rw [subPathArc_iff] at hs
        have hed : d ≤ e * d := Nat.le_mul_of_pos_left d (by omega)
        rcases hs with ⟨_, _, h1eq⟩ | ⟨_, ⟨_, h1eq⟩ | ⟨hge, hlt, h1eq⟩ | ⟨_, h1eq⟩⟩ <;>
          split_ifs at h1eq <;> omega
      apply Fin.ext; rw [hval_r]
      rw [hval_r1] at hw'
      rw [blceAdj_eq_true_iff, hψ_len] at hw'
      rcases hw' with (((h0 | h1) | h2) | ⟨i, hi, h3⟩) | ⟨j, hj, h4⟩
      · rw [subPathArc_iff] at h0
        rcases h0 with ⟨_, _, h1eq⟩ |
          ⟨_, ⟨_, h1eq⟩ | ⟨_, _, h1eq⟩ | ⟨_, h1eq⟩⟩ <;>
          split_ifs at h1eq ⊢ <;> omega
      · rcases h1 with ⟨_, h1⟩; split_ifs at h1; omega
      · rcases h2 with ⟨_, hxc⟩
        split_ifs at hxc
        · rcases hxc with ⟨i, _, hi | hi⟩ | ⟨j, _, p, _, hp⟩ <;> omega
        · rcases hxc with ⟨i, _, hi | hi⟩ | ⟨j, _, p, _, hp⟩ <;> omega
      · rcases h3 with (((⟨_, h2⟩ | ⟨_, h2⟩) | h3) | h4) | h5
        · split_ifs at h2 <;> omega
        · split_ifs at h2 <;> omega
        · exact (hsub_no _ _ _ _ (by omega) (by omega) (by omega) (by omega) h3).elim
        · exact (hsub_no _ _ _ _ (by omega) (by omega) (by omega) (by omega) h4).elim
        · exact (hsub_no _ _ _ _ (by omega) (by omega) (by omega) (by omega) h5).elim
      · rcases h4 with ⟨_, h2⟩ | ⟨p, hp, ((⟨_, h2⟩ | ⟨_, h2⟩) | h3) | h4⟩
        · split_ifs at h2 <;> omega
        · split_ifs at h2 <;> omega
        · split_ifs at h2 <;> omega
        · exact (hsub_no _ _ _ _ (by omega) (by omega) (by omega) (by omega) h3).elim
        · have := hψ_var_lt j hj p hp
          exact (hsub_no _ _ _ _ (by omega) (by omega) (by split_ifs <;> omega)
            (by split_ifs <;> omega) h4).elim
    suffices ∀ s (hs : s < k),
        let r := k - 1 - s
        Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj ⟨1, hak_lt⟩
          (l[r]'(by omega)) ∧
        Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj
          (l[r]'(by omega)) ⟨1, hak_lt⟩ ∧
        (∃ w, (reverseDigraph D (updateLabel s')).Adj w (l[r]'(by omega)) ∧
          Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj
            (l[r]'(by omega)) w) by
      intro r hr
      have h := this (k - 1 - r) (by omega)
      dsimp only at h
      rw [getElem_eq (hj := by omega) (show k - 1 - (k - 1 - r) = r by omega)] at h
      exact ⟨h.1, h.2.1⟩
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [hllast]
      refine ⟨.refl, .refl, ?_⟩
      have htr : Relation.TransGen (reverseDigraph D (updateLabel s')).Adj
          ⟨1, hak_lt⟩ ⟨1, hak_lt⟩ := Relation.TransGen.head' hak_v hv_ak
      cases htr with
      | single h => exact ⟨⟨1, hak_lt⟩, h, .refl⟩
      | tail h1 h2 => exact ⟨_, h2, h1.to_reflTransGen⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1, h2, w, hw_in, h_to_w⟩ := ih (by omega)
      have hpos_w := hall_pos hw_in h_to_w
      have hweq : w = l[k - 1 - (s + 1)]'(by omega) :=
        huniq_in (k - 1 - (s + 1)) (by omega) w (by
          rw [getElem_eq (hj := by omega) (show k - 1 - (s + 1) + 1 = k - 1 - s by omega)]
          exact hpos_w.1)
      subst hweq
      have h1' : Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj
          ⟨1, hak_lt⟩ (l[k - 1 - (s + 1)]'(by omega)) := h1.trans h_to_w
      have h2' : Relation.ReflTransGen (reverseDigraph D (updateLabel s')).Adj
          (l[k - 1 - (s + 1)]'(by omega)) ⟨1, hak_lt⟩ :=
        (Relation.ReflTransGen.single hw_in).trans h2
      have htr : Relation.TransGen (reverseDigraph D (updateLabel s')).Adj
          (l[k - 1 - (s + 1)]'(by omega)) (l[k - 1 - (s + 1)]'(by omega)) :=
        Relation.TransGen.head' hw_in (h2.trans h1')
      refine ⟨h1', h2', ?_⟩
      cases htr with
      | single h => exact ⟨_, h, .refl⟩
      | tail hz1 hz2 => exact ⟨_, hz2, hz1.to_reflTransGen⟩
  have hblock_l : ∀ r (hr : r < k), s'.block (l[r]'(by omega)) = s'.block ⟨1, hak_lt⟩ :=
    fun r hr => hconst (hl_in_scc r hr).2 (hl_in_scc r hr).1
  have hblock_v : s'.block v = s'.block ⟨1, hak_lt⟩ :=
    hconst hv_ak (Relation.ReflTransGen.single hak_v)
  let c : List (Fin G.n) := l ++ [v]
  have hclen : c.length = k + 1 := by simp [c, hlen]
  have hlen_lv : (l ++ [v]).length = k + 1 := hclen
  have hcwalk : IsClosedWalk D c := by
    refine ⟨by simp [c], fun ⟨r, hr⟩ => ?_⟩
    simp only [c, hlen, List.length_append, List.length_singleton] at hr
    simp only [Fin.getElem_fin, c]
    by_cases hr1 : r + 1 < k
    · rw [getElem_eq (hj := by omega) (Nat.mod_eq_of_lt (by omega : r + 1 < (l ++ [v]).length)),
        List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact hlstep r hr1
    · by_cases hrk : r = k - 1
      · rw [getElem_eq (hj := by omega) (Nat.mod_eq_of_lt (by omega : r + 1 < (l ++ [v]).length)),
          List.getElem_append_left (by omega),
          List.getElem_append_right (by omega),
          getElem_eq (hj := by simp) (show r + 1 - l.length = 0 by omega),
          List.getElem_singleton,
          getElem_eq (hj := by omega) (show r = k - 1 by omega), hllast]
        exact hpos_ak_v.1
      · have hmod : (r + 1) % (l ++ [v]).length = 0 := by
          rw [show r + 1 = (l ++ [v]).length by simp [hlen]; omega, Nat.mod_self]
        rw [getElem_eq (hj := by omega) hmod,
          List.getElem_append_right (by omega),
          getElem_eq (hj := by simp) (show r - l.length = 0 by omega),
          List.getElem_singleton,
          List.getElem_append_left (by omega), hl0]
        exact hv_a1
  have hcpos : posArcCount (updateLabel s') c = k + 1 := by
    have hall : ∀ i : Fin c.length,
        updateLabel s' c[i]
          (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = true := by
      intro ⟨r, hr⟩
      rw [updateLabel_eq_true_iff]
      simp only [Fin.getElem_fin]
      have hblk : ∀ (idx : ℕ) (hidx : idx < c.length),
          s'.block (c[idx]'hidx) = s'.block ⟨1, hak_lt⟩ := by
        intro idx hidx
        by_cases hlt : idx < k
        · have hlt' : idx < l.length := by omega
          rw [show c[idx]'hidx = l[idx]'hlt' by simp [c, hlt']]
          exact hblock_l idx hlt
        · have hge' : l.length ≤ idx := by omega
          have h0 : idx - l.length = 0 := by omega
          rw [show c[idx]'hidx = v by simp [c, hge', h0]]
          exact hblock_v
      rw [hblk r hr, hblk ((r + 1) % c.length) (Nat.mod_lt _ (by omega))]
    rw [posArcCount_eq_length_of_forall_true hall, hclen]
  have hdvd := dvd_posArcCount_of_isClosedWalk hklab' c hcwalk
  rw [hcpos] at hdvd
  have h1dvd : k ∣ 1 := (Nat.dvd_add_right (dvd_refl k)).mp hdvd
  have := Nat.le_of_dvd Nat.one_pos h1dvd
  omega

/-- Final stage of the backward proof: given a `ℤ/kℤ` potential on `D^{ψ, k}` vanishing on
`X ∪ C` and with no forbidden cycles, extract a satisfying assignment for `ψ`. -/
private theorem blce_sat_of_potential {V : Type*} {k n m : ℕ} (hk : 2 ≤ k) {ψ : CNF ℕ}
    (hψ_len : ψ.length = m) (hψ_cl3 : ∀ c ∈ ψ, c.length = 3)
    (hψ_var_lt : ∀ j < m, ∀ p < 3, ((ψ.getD j []).getD p (0, true)).1 < n)
    (D : Digraph V) (lab : V → V → Bool) (pot : V → Fin k)
    (vx vxb vt vf : Fin n → V) (vc : Fin m → Fin 4 → V) (vl : Fin m → Fin 3 → V)
    (hpot_arc : ∀ u v : V, D.Adj u v →
      (pot v).val = ((pot u).val + if lab u v then 1 else 0) % k)
    (hno_forb : ¬HasForbiddenCycle D lab)
    (hpot_var : ∀ i : Fin n, (pot (vx i)).val = 0 ∧ (pot (vxb i)).val = 0)
    (hpot_cl : ∀ (j : Fin m) (p : Fin 4), (pot (vc j p)).val = 0)
    (hvar_dir : ∀ i : Fin n, D.Adj (vx i) (vt i) ∧ D.Adj (vxb i) (vf i))
    (hvar_sub : ∀ i : Fin n,
      (((pot (vt i)).val = (pot (vxb i)).val →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vxb i) (vt i)) ∧
        ((pot (vt i)).val = 1 → (pot (vxb i)).val = 0 →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vt i) (vxb i))) ∧
      (((pot (vt i)).val = (pot (vf i)).val →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vf i) (vt i) ∧
          ∃ w : V, D.Adj w (vf i) ∧ lab w (vf i) = false ∧
            Relation.ReflTransGen (reverseDigraph D lab).Adj w (vt i))) ∧
      (((pot (vf i)).val = (pot (vx i)).val →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vx i) (vf i)) ∧
        ((pot (vf i)).val = 1 → (pot (vx i)).val = 0 →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vf i) (vx i))))
    (hcl_dir : ∀ (j : Fin m) (p : Fin 3),
      let lit := (ψ.getD j.val []).getD p.val (0, true)
      let vi : Fin n := ⟨lit.1, hψ_var_lt j.val j.isLt p.val p.isLt⟩
      D.Adj (vc j ⟨p.val, by omega⟩) (vl j p) ∧
      (lit.2 = true → D.Adj (vx vi) (vl j p)) ∧
      (lit.2 = false → D.Adj (vxb vi) (vl j p)))
    (hcl_sub : ∀ (j : Fin m) (p : Fin 3),
      let lit := (ψ.getD j.val []).getD p.val (0, true)
      let vi : Fin n := ⟨lit.1, hψ_var_lt j.val j.isLt p.val p.isLt⟩
      ((pot (vl j p)).val = (pot (vc j ⟨p.val + 1, by omega⟩)).val →
        Relation.ReflTransGen (reverseDigraph D lab).Adj
          (vc j ⟨p.val + 1, by omega⟩) (vl j p)) ∧
      (lit.2 = true →
        ((pot (vl j p)).val = (pot (vxb vi)).val →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vxb vi) (vl j p)) ∧
        ((pot (vl j p)).val = 1 → (pot (vxb vi)).val = 0 →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vl j p) (vxb vi))) ∧
      (lit.2 = false →
        ((pot (vl j p)).val = (pot (vx vi)).val →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vx vi) (vl j p)) ∧
        ((pot (vl j p)).val = 1 → (pot (vx vi)).val = 0 →
          Relation.ReflTransGen (reverseDigraph D lab).Adj (vl j p) (vx vi))))
    (hcl_back : ∀ j : Fin m, D.Adj (vc j 3) (vc j 0)) :
    ψ.Satisfiable := by
  have hpot_01 : ∀ u v : V, D.Adj u v → (pot u).val = 0 →
      (pot v).val = 0 ∨ (pot v).val = 1 := by
    intro u v huv hu0
    have h := hpot_arc u v huv; rw [hu0] at h
    cases hl : lab u v with
    | false => left; simpa [hl] using h
    | true => right; simpa [hl, Nat.mod_eq_of_lt (by omega : 1 < k)] using h
  have hlab_of_pot : ∀ u v : V, D.Adj u v →
      ((pot u).val = (pot v).val → lab u v = false) ∧
      ((pot u).val = 0 → (pot v).val = 1 → lab u v = true) := by
    intro u v huv
    have h := hpot_arc u v huv
    have hu := (pot u).isLt
    refine ⟨fun heq => ?_, fun h0 h1 => ?_⟩
    · cases hl : lab u v with
      | false => rfl
      | true =>
        rw [hl, heq] at h; simp only [↓reduceIte] at h
        by_cases hlt : (pot v).val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · have hk1 : (pot v).val + 1 = k := by omega
          rw [hk1, Nat.mod_self] at h; omega
    · cases hl : lab u v with
      | true => rfl
      | false =>
        rw [hl, h0, h1] at h
        simp [Nat.mod_eq_of_lt (by omega : 0 < k)] at h
  have hTF_ne : ∀ i : Fin n, (pot (vt i)).val ≠ (pot (vf i)).val := by
    intro i heq
    have hx0 := (hpot_var i).1
    have hxb0 := (hpot_var i).2
    have ht01 := hpot_01 _ _ (hvar_dir i).1 hx0
    have htf_rev := (hvar_sub i).2.1 heq
    rcases ht01 with ht0 | ht1
    · have hfx_rev := (hvar_sub i).2.2.1 (heq.symm.trans (ht0.trans hx0.symm))
      have hxt_fl := (hlab_of_pot _ _ (hvar_dir i).1).1 (hx0.trans ht0.symm)
      exact hno_forb ⟨_, _, (hvar_dir i).1, hxt_fl, hfx_rev.trans htf_rev.1⟩
    · have htxb_pos := (hvar_sub i).1.2 ht1 hxb0
      have hxbf_tr := (hlab_of_pot _ _ (hvar_dir i).2).2 hxb0 (heq.symm.trans ht1)
      have htf_cycle := htxb_pos.tail (Or.inl ⟨(hvar_dir i).2, hxbf_tr⟩)
      obtain ⟨w, hw_adj, hw_fl, hw_to_t⟩ := htf_rev.2
      exact hno_forb ⟨_, w, hw_adj, hw_fl, hw_to_t.trans htf_cycle⟩
  let g : ℕ → Bool := fun i =>
    if hi : i < n then decide ((pot (vt ⟨i, hi⟩)).val = 1) else false
  have hlit_pot : ∀ (j : Fin m) (p : Fin 3),
      (pot (vl j p)).val =
        if Literal.eval g ((ψ.getD j.val []).getD p.val (0, true)) then 1 else 0 := by
    intro j p
    set lit := (ψ.getD j.val []).getD p.val (0, true)
    have hi : lit.1 < n := hψ_var_lt j.val j.isLt p.val p.isLt
    let vi : Fin n := ⟨lit.1, hi⟩
    have hx0 := (hpot_var vi).1
    have hxb0 := (hpot_var vi).2
    have hc0 := hpot_cl j ⟨p.val, by omega⟩
    have ht01 := hpot_01 _ _ (hvar_dir vi).1 hx0
    have hf01 := hpot_01 _ _ (hvar_dir vi).2 hxb0
    have htf := hTF_ne vi
    have hl01 := hpot_01 _ _ (hcl_dir j p).1 hc0
    cases hpol : lit.2 with
    | true =>
      have hcl_in_t := (hcl_dir j p).2.1 hpol
      have hcl_out_t := (hcl_sub j p).2.1 hpol
      have heval : Literal.eval g lit = decide ((pot (vt vi)).val = 1) := by
        simp [Literal.eval, g, vi, hi, hpol]
      rw [heval]
      have hgoal : (pot (vl j p)).val = (pot (vt vi)).val := by
        by_contra hne
        rcases ht01 with ht0 | ht1 <;> rcases hl01 with hl0 | hl1
        · exact hne (hl0.trans ht0.symm)
        · have hxl_tr := (hlab_of_pot _ _ hcl_in_t).2 hx0 hl1
          have hlxb_pos := hcl_out_t.2 hl1 hxb0
          have htxb_rev := (hvar_sub vi).1.1 (ht0.trans hxb0.symm)
          have hxt_fl := (hlab_of_pot _ _ (hvar_dir vi).1).1 (hx0.trans ht0.symm)
          exact hno_forb ⟨_, _, (hvar_dir vi).1, hxt_fl,
            (Relation.ReflTransGen.head (r := (reverseDigraph D lab).Adj)
              (Or.inl ⟨hcl_in_t, hxl_tr⟩) hlxb_pos).trans htxb_rev⟩
        · have hxt_tr := (hlab_of_pot _ _ (hvar_dir vi).1).2 hx0 ht1
          have htxb_pos := (hvar_sub vi).1.2 ht1 hxb0
          have hlxb_rev := hcl_out_t.1 (hl0.trans hxb0.symm)
          have hxl_fl := (hlab_of_pot _ _ hcl_in_t).1 (hx0.trans hl0.symm)
          exact hno_forb ⟨_, _, hcl_in_t, hxl_fl,
            (Relation.ReflTransGen.head (r := (reverseDigraph D lab).Adj)
              (Or.inl ⟨(hvar_dir vi).1, hxt_tr⟩) htxb_pos).trans hlxb_rev⟩
        · exact hne (hl1.trans ht1.symm)
      rw [hgoal]
      rcases ht01 with ht0 | ht1
      · simp [ht0]
      · simp [ht1]
    | false =>
      have hcl_in_f := (hcl_dir j p).2.2 hpol
      have hcl_out_f := (hcl_sub j p).2.2 hpol
      have heval : Literal.eval g lit = decide ((pot (vf vi)).val = 1) := by
        have hgt : g lit.1 = decide ((pot (vt vi)).val = 1) := by simp [g, vi, hi]
        rcases ht01 with ht0 | ht1 <;> rcases hf01 with hf0 | hf1
        · exact absurd (ht0.trans hf0.symm) htf
        · simp [Literal.eval, hgt, hpol, ht0, hf1]
        · simp [Literal.eval, hgt, hpol, ht1, hf0]
        · exact absurd (ht1.trans hf1.symm) htf
      rw [heval]
      have hgoal : (pot (vl j p)).val = (pot (vf vi)).val := by
        by_contra hne
        rcases hf01 with hf0 | hf1 <;> rcases hl01 with hl0 | hl1
        · exact hne (hl0.trans hf0.symm)
        · have hxl_tr := (hlab_of_pot _ _ hcl_in_f).2 hxb0 hl1
          have hlx_pos := hcl_out_f.2 hl1 hx0
          have hfx_rev := (hvar_sub vi).2.2.1 (hf0.trans hx0.symm)
          have hxbf_fl := (hlab_of_pot _ _ (hvar_dir vi).2).1 (hxb0.trans hf0.symm)
          exact hno_forb ⟨_, _, (hvar_dir vi).2, hxbf_fl,
            (Relation.ReflTransGen.head (r := (reverseDigraph D lab).Adj)
              (Or.inl ⟨hcl_in_f, hxl_tr⟩) hlx_pos).trans hfx_rev⟩
        · have hxbf_tr := (hlab_of_pot _ _ (hvar_dir vi).2).2 hxb0 hf1
          have hfx_pos := (hvar_sub vi).2.2.2 hf1 hx0
          have hlx_rev := hcl_out_f.1 (hl0.trans hx0.symm)
          have hxl_fl := (hlab_of_pot _ _ hcl_in_f).1 (hxb0.trans hl0.symm)
          exact hno_forb ⟨_, _, hcl_in_f, hxl_fl,
            (Relation.ReflTransGen.head (r := (reverseDigraph D lab).Adj)
              (Or.inl ⟨(hvar_dir vi).2, hxbf_tr⟩) hfx_pos).trans hlx_rev⟩
        · exact hne (hl1.trans hf1.symm)
      rw [hgoal]
      rcases hf01 with hf0 | hf1
      · simp [hf0]
      · simp [hf1]
  refine ⟨g, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hjm, rfl⟩ := List.mem_iff_getElem.mp hc
  let jf : Fin m := ⟨j, by omega⟩
  have hcj : ψ[j].length = 3 := hψ_cl3 _ (List.getElem_mem hjm)
  by_contra hnot
  have hfalse : ∀ p : Fin 3, (pot (vl jf p)).val = 0 := by
    intro p
    have hlit_fl : Literal.eval g ((ψ.getD j []).getD p.val (0, true)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      apply hnot
      rw [Clause.eval_eq_true_iff]
      refine ⟨(ψ.getD j []).getD p.val (0, true), ?_, by simpa [Literal.eval] using ht⟩
      rw [List.getD_eq_getElem ψ [] hjm, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega)
    rw [hlit_pot jf p]
    simp only [jf, hlit_fl, Bool.false_eq_true, ↓reduceIte]
  have hstep_cl : ∀ p : Fin 3,
      Relation.ReflTransGen (reverseDigraph D lab).Adj
        (vc jf ⟨p.val + 1, by omega⟩) (vc jf ⟨p.val, by omega⟩) := by
    intro p
    have h1 := (hcl_sub jf p).1 ((hfalse p).trans (hpot_cl jf ⟨p.val + 1, by omega⟩).symm)
    have h2 := (hlab_of_pot _ _ (hcl_dir jf p).1).1
      ((hpot_cl jf ⟨p.val, by omega⟩).trans (hfalse p).symm)
    exact h1.tail (Or.inr ⟨(hcl_dir jf p).1, h2⟩)
  have hrev_30 : Relation.ReflTransGen (reverseDigraph D lab).Adj (vc jf 3) (vc jf 0) :=
    ((hstep_cl 2).trans (hstep_cl 1)).trans (hstep_cl 0)
  have hback_fl := (hlab_of_pot _ _ (hcl_back jf)).1
    ((hpot_cl jf 3).trans (hpot_cl jf 0).symm)
  exact hno_forb ⟨_, _, hcl_back jf, hback_fl, hrev_30⟩

/-- Extract a `(k - 1)`-edge walk from `src` to `dst` along subdivided arc `e`. -/
private theorem blce_sub_walk {k n m N : ℕ} (hk : 2 ≤ k)
    (hN : N = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2))
    (D : Digraph (Fin N)) (e src dst : ℕ) (hsrc : src < N) (hdst : dst < N)
    (he : e < 1 + 3 * n + 6 * m)
    (hinc : ∀ u v : Fin N,
      subPathArc (2 + 4 * n + 7 * m) e (k - 2) src dst u.val v.val = true → D.Adj u v) :
    ∃ (l : List (Fin N)) (hlen : l.length = k),
      l[0]'(by omega) = ⟨src, hsrc⟩ ∧ l[k - 1]'(by omega) = ⟨dst, hdst⟩ ∧
      (∀ r : ℕ, (hr : r + 1 < k) → D.Adj (l[r]'(by omega)) (l[r + 1]'(by omega))) ∧
      (∀ (r : ℕ), 0 < r → (hr : r + 1 < k) →
        (l[r]'(by omega)).val = (2 + 4 * n + 7 * m) + e * (k - 2) + (r - 1)) := by
  let base := 2 + 4 * n + 7 * m
  let d := k - 2
  have hbase_eq : base = 2 + 4 * n + 7 * m := rfl
  have hd_eq : d = k - 2 := rfl
  rw [← hbase_eq, ← hd_eq] at hN hinc ⊢
  cases hd : d with
  | zero =>
    have hk2 : k = 2 := by omega
    subst hk2
    refine ⟨[⟨src, hsrc⟩, ⟨dst, hdst⟩], rfl, rfl, rfl, fun r hr => ?_,
      fun r hr1 hr2 => by omega⟩
    have hr0 : r = 0 := by omega
    subst hr0
    exact hinc _ _ (subPathArc_iff.mpr (Or.inl ⟨rfl, rfl, rfl⟩))
  | succ d' =>
    have hsub_lt : ∀ t < d, base + e * d + t < N := by
      intro t ht
      have hmul : (e + 1) * d ≤ (1 + 3 * n + 6 * m) * d :=
        Nat.mul_le_mul_right d (by omega)
      rw [Nat.succ_mul] at hmul; omega
    let l : List (Fin N) :=
      [⟨src, hsrc⟩] ++
      ((List.finRange d).map fun t => ⟨base + e * d + t.val, hsub_lt t.val t.isLt⟩) ++
      [⟨dst, hdst⟩]
    have hlen : l.length = k := by simp [l, hd]; omega
    have hget_mid : ∀ t (ht : t < d),
        l[t + 1]'(by omega) = ⟨base + e * d + t, hsub_lt t ht⟩ := by
      intro t ht
      simp only [l, List.append_assoc, List.singleton_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [ht])]
      simp
    have hget_last : l[k - 1]'(by omega) = ⟨dst, hdst⟩ := by
      simp only [l, List.append_assoc, List.singleton_append]
      rw [getElem_eq (hj := by simp [hd]) (show k - 1 = d + 1 by omega),
        List.getElem_cons_succ]
      simp [List.getElem_append_right]
    refine ⟨l, hlen, by simp [l], hget_last, ?_, ?_⟩
    · intro r hr
      have hget0 : l[0]'(by omega) = ⟨src, hsrc⟩ := by simp [l]
      by_cases hr0 : r = 0
      · subst hr0
        rw [hget0, hget_mid 0 (by omega)]
        exact hinc _ _ (subPathArc_iff.mpr (Or.inr ⟨by omega, Or.inl ⟨rfl, by simp⟩⟩))
      · by_cases hrlast : r + 1 = k - 1
        · have h1 : l[r]'(by omega) = l[(d - 1) + 1]'(by omega) := getElem_eq (by omega)
          have h2 : l[r + 1]'(by omega) = l[k - 1]'(by omega) := getElem_eq (by omega)
          rw [h1, hget_mid (d - 1) (by omega), h2, hget_last]
          exact hinc _ _ (subPathArc_iff.mpr
            (Or.inr ⟨by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
        · have h1 : l[r]'(by omega) = l[(r - 1) + 1]'(by omega) := getElem_eq (by omega)
          rw [h1, hget_mid (r - 1) (by omega), hget_mid r (by omega)]
          exact hinc _ _ (subPathArc_iff.mpr
            (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega,
              by dsimp; omega⟩)⟩))
    · intro r hr1 hr2
      have h1 : l[r]'(by omega) = l[(r - 1) + 1]'(by omega) := getElem_eq (by omega)
      rw [h1, hget_mid (r - 1) (by omega)]; dsimp; rw [hd]

/-- `D^{ψ, k}` has no self-loops. -/
private theorem blce_loopless {k n m : ℕ} {ψ : CNF ℕ} (hψ_len : ψ.length = m)
    (hψ_var_lt : ∀ j < m, ∀ p < 3, ((ψ.getD j []).getD p (0, true)).1 < n)
    {G : DigraphInstance}
    (hGadj : ∀ u v : Fin G.n, (toDigraph G).Adj u v ↔ blceAdj k n ψ u.val v.val = true) :
    ∀ v : Fin G.n, ¬(toDigraph G).Adj v v := by
  let base := 2 + 4 * n + 7 * m
  let d := k - 2
  intro v hvv
  have h : blceAdj k n ψ v.val v.val = true := (hGadj v v).mp hvv
  have hsub_ne : ∀ {e src dst : ℕ}, src ≠ dst →
      (0 < d → src < base ∧ dst < base) →
      subPathArc base e d src dst v.val v.val = false := by
    intro e src dst hne hlt
    rw [Bool.eq_false_iff, ne_eq, subPathArc_iff]
    rintro (⟨_, h1, h2⟩ | ⟨hd, h1 | h2 | h3⟩)
    · exact hne (h1.symm.trans h2)
    · have := (hlt hd).1; omega
    · omega
    · have := (hlt hd).2; omega
  rw [blceAdj_eq_true_iff, hψ_len] at h
  rcases h with (((h0 | h1) | h2) | ⟨i, hi, h3⟩) | ⟨j, hj, h4⟩
  · exact absurd h0 (by rw [hsub_ne (by omega) (fun _ => ⟨by omega, by omega⟩)]; decide)
  · rcases h1 with ⟨hxc, hv0⟩
    rcases hxc with ⟨i, _, hi | hi⟩ | ⟨j, _, p, _, hp⟩ <;> omega
  · rcases h2 with ⟨hv1, hxc⟩
    rcases hxc with ⟨i, _, hi | hi⟩ | ⟨j, _, p, _, hp⟩ <;> omega
  · rcases h3 with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | h3) | h4) | h5
    · omega
    · omega
    · exact absurd h3 (by rw [hsub_ne (by omega) (fun _ => ⟨by omega, by omega⟩)]; decide)
    · exact absurd h4 (by rw [hsub_ne (by omega) (fun _ => ⟨by omega, by omega⟩)]; decide)
    · exact absurd h5 (by rw [hsub_ne (by omega) (fun _ => ⟨by omega, by omega⟩)]; decide)
  · rcases h4 with ⟨h1, h2⟩ | ⟨p, hp, ((⟨h1, h2⟩ | ⟨h1, h2⟩) | h3) | h4⟩
    · omega
    · omega
    · have := hψ_var_lt j hj p hp; split_ifs at h1 <;> omega
    · exact absurd h3 (by rw [hsub_ne (by omega) (fun _ => ⟨by omega, by omega⟩)]; decide)
    · have := hψ_var_lt j hj p hp
      exact absurd h4 (by rw [hsub_ne (by split_ifs <;> omega)
        (fun _ => ⟨by omega, by split_ifs <;> omega⟩)]; decide)

/-- Structural properties (`IsStronglyConnected`, `IsNonTrivial`, looplessness) and backward
correctness (`G ∈ kBLCE k → φ.compact.Satisfiable`) of `D^{ψ, k}` for non-empty 3-CNF `φ`. -/
theorem blceDigraph_props_and_back {k : ℕ} (hk : 2 ≤ k) {φ : CNF ℕ}
    (hvalid : ∀ c ∈ φ, c.length = 3) (hempty : φ.length ≠ 0) :
    let ψ := CNF.compact φ
    let n := φ.vars.length
    let m := φ.length
    let G : DigraphInstance :=
      { n := blceNumVerts k n m
        adj := fun u v => blceAdj k n ψ u.val v.val }
    IsStronglyConnected (toDigraph G) ∧
    IsNonTrivial (toDigraph G) ∧
    (∀ v : Fin G.n, ¬(toDigraph G).Adj v v) ∧
    (G ∈ kBLCE k → ψ.Satisfiable) := by
  intro ψ n m G
  let d := k - 2
  let base := 2 + 4 * n + 7 * m
  let D := toDigraph G
  have hGn_eq : G.n = base + (1 + 3 * n + 6 * m) * d := rfl
  have hbase_eq : base = 2 + 4 * n + 7 * m := rfl
  have hd_eq : d = k - 2 := rfl
  have hψ_len : ψ.length = m := CNF.length_compact φ
  have hψ_cl3 : ∀ c ∈ ψ, c.length = 3 := by
    intro c hc
    have hmap := CNF.map_length_compact φ
    have hmem : c.length ∈ ψ.map List.length := List.mem_map_of_mem hc
    rw [hmap] at hmem
    obtain ⟨c₀, hc₀, hlen⟩ := List.mem_map.mp hmem
    exact hlen.symm.trans (hvalid c₀ hc₀)
  have hψ_var_lt : ∀ j < m, ∀ p < 3, ((ψ.getD j []).getD p (0, true)).1 < n := by
    intro j hj p hp
    have hjm : j < ψ.length := by omega
    have hcj : ψ[j].length = 3 := hψ_cl3 _ (List.getElem_mem hjm)
    rw [List.getD_eq_getElem ψ [] hjm, List.getD_eq_getElem _ _ (by omega)]
    apply CNF.mem_vars_compact_lt φ
    simp only [CNF.vars, List.mem_map, List.mem_flatten]
    exact ⟨_, ⟨ψ[j], List.getElem_mem hjm, List.getElem_mem (by omega)⟩, rfl⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hempty
  have hn_pos : 0 < n := by
    obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_length_pos hm_pos
    have hc3 := hvalid c₀ hc₀
    obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_length_pos (by omega : 0 < c₀.length)
    have hmem : l₀.1 ∈ φ.vars := by
      simp only [CNF.vars, List.mem_map, List.mem_flatten]
      exact ⟨l₀, ⟨c₀, hc₀, hl₀⟩, rfl⟩
    exact List.length_pos_of_mem hmem
  have hsub_walk : ∀ (e src dst : ℕ) (hsrc : src < G.n) (hdst : dst < G.n),
      e < 1 + 3 * n + 6 * m →
      (∀ u v : Fin G.n, subPathArc base e d src dst u.val v.val = true → D.Adj u v) →
      ∃ (l : List (Fin G.n)) (hlen : l.length = k),
        l[0]'(by omega) = ⟨src, hsrc⟩ ∧ l[k - 1]'(by omega) = ⟨dst, hdst⟩ ∧
        (∀ r : ℕ, (hr : r + 1 < k) → D.Adj (l[r]'(by omega)) (l[r + 1]'(by omega))) ∧
        (∀ (r : ℕ), 0 < r → (hr : r + 1 < k) →
          (l[r]'(by omega)).val = base + e * d + (r - 1)) :=
    fun e src dst hsrc hdst he hinc =>
      blce_sub_walk hk hGn_eq D e src dst hsrc hdst he hinc
  have hinc0 : ∀ u v : Fin G.n,
      subPathArc base 0 d 0 1 u.val v.val = true → D.Adj u v := by
    intro u v h; change blceAdj k n ψ u.val v.val = true
    rw [blceAdj_eq_true_iff, hψ_len]
    exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  have hbase_le : base ≤ G.n := by change base ≤ base + _; omega
  have hsub_reach : ∀ {e src dst : ℕ} {hsrc : src < G.n} {hdst : dst < G.n},
      e < 1 + 3 * n + 6 * m →
      (∀ u v : Fin G.n, subPathArc base e d src dst u.val v.val = true → D.Adj u v) →
      Relation.TransGen D.Adj ⟨src, hsrc⟩ ⟨dst, hdst⟩ ∧
      ∀ t < d, ∀ (ht : base + e * d + t < G.n),
        Relation.ReflTransGen D.Adj ⟨src, hsrc⟩ ⟨base + e * d + t, ht⟩ ∧
        Relation.ReflTransGen D.Adj ⟨base + e * d + t, ht⟩ ⟨dst, hdst⟩ := by
    intro e src dst hsrc hdst he hinc
    obtain ⟨l, hlen, hl0, hllast, hstep, hmid⟩ := hsub_walk e src dst hsrc hdst he hinc
    have hpref : ∀ r (hr : r < k),
        Relation.ReflTransGen D.Adj ⟨src, hsrc⟩ (l[r]'(by omega)) := by
      intro r
      induction r with
      | zero => intro _; rw [hl0]
      | succ r ih => intro hr; exact (ih (by omega)).tail (hstep r hr)
    have hsuff : ∀ r (hr : r < k),
        Relation.ReflTransGen D.Adj (l[r]'(by omega)) ⟨dst, hdst⟩ := by
      intro r hr
      suffices ∀ s (hs : r + s < k),
          Relation.ReflTransGen D.Adj (l[r]'(by omega)) (l[r + s]'(by omega)) by
        have := this (k - 1 - r) (by omega)
        rwa [getElem_eq (hj := by omega) (show r + (k - 1 - r) = k - 1 by omega),
          hllast] at this
      intro s
      induction s with
      | zero => intro _; rw [getElem_eq (hj := by omega) (Nat.add_zero r)]
      | succ s ih =>
        intro hs
        exact (ih (by omega)).tail (by
          have := hstep (r + s) (by omega)
          simpa only [Nat.add_assoc] using this)
    refine ⟨?_, fun t ht hlt => ?_⟩
    · have h1 := hstep 0 (by omega)
      rw [hl0] at h1
      exact Relation.TransGen.head' h1 (hsuff 1 (by omega))
    · have h1 := hpref (t + 1) (by omega)
      have h2 := hsuff (t + 1) (by omega)
      have hmt : l[t + 1]'(by omega) = ⟨base + e * d + t, hlt⟩ :=
        Fin.ext (by simpa using hmid (t + 1) (by omega) (by omega))
      rw [hmt] at h1 h2
      exact ⟨h1, h2⟩
  have ha1_lt : 0 < G.n := by omega
  have hak_lt : 1 < G.n := by omega
  have hX_adj : ∀ v : Fin G.n,
      ((List.range n).any (fun i => (v.val == 2 + 4 * i) || (v.val == 2 + 4 * i + 1)) ||
       (List.range m).any (fun j =>
         (List.range 4).any (fun p => v.val == 2 + 4 * n + 7 * j + p))) = true →
      D.Adj v ⟨0, ha1_lt⟩ ∧ D.Adj ⟨1, hak_lt⟩ v := by
    intro v hv
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hv
    constructor
    · change blceAdj k n ψ _ _ = true
      rw [blceAdj_eq_true_iff, hψ_len]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hv, rfl⟩)))
    · change blceAdj k n ψ _ _ = true
      rw [blceAdj_eq_true_iff, hψ_len]
      exact Or.inl (Or.inl (Or.inr ⟨rfl, hv⟩))
  have hXC_mem_var : ∀ (i : ℕ) (hi : i < n),
      (D.Adj ⟨2 + 4 * i, by omega⟩ ⟨0, ha1_lt⟩ ∧ D.Adj ⟨1, hak_lt⟩ ⟨2 + 4 * i, by omega⟩) ∧
      (D.Adj ⟨2 + 4 * i + 1, by omega⟩ ⟨0, ha1_lt⟩ ∧
        D.Adj ⟨1, hak_lt⟩ ⟨2 + 4 * i + 1, by omega⟩) := by
    intro i hi
    refine ⟨hX_adj ⟨2 + 4 * i, by omega⟩ ?_, hX_adj ⟨2 + 4 * i + 1, by omega⟩ ?_⟩
    · simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      left; exact ⟨i, hi, Or.inl rfl⟩
    · simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      left; exact ⟨i, hi, Or.inr rfl⟩
  have hXC_mem_cl : ∀ (j : ℕ) (hj : j < m) (p : ℕ) (hp : p < 4),
      D.Adj ⟨2 + 4 * n + 7 * j + p, by omega⟩ ⟨0, ha1_lt⟩ ∧
      D.Adj ⟨1, hak_lt⟩ ⟨2 + 4 * n + 7 * j + p, by omega⟩ := by
    intro j hj p hp
    apply hX_adj ⟨2 + 4 * n + 7 * j + p, by omega⟩
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
    right; exact ⟨j, by omega, p, hp, rfl⟩
  have hinc_var : ∀ (i : ℕ) (hi : i < n),
      (∀ u v : Fin G.n,
        subPathArc base (1 + 3 * i) d (2 + 4 * i + 2) (2 + 4 * i + 1) u.val v.val = true →
          D.Adj u v) ∧
      (∀ u v : Fin G.n,
        subPathArc base (1 + 3 * i + 1) d (2 + 4 * i + 2) (2 + 4 * i + 3) u.val v.val =
          true → D.Adj u v) ∧
      (∀ u v : Fin G.n,
        subPathArc base (1 + 3 * i + 2) d (2 + 4 * i + 3) (2 + 4 * i) u.val v.val = true →
          D.Adj u v) := by
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intro u v h
      change blceAdj k n ψ u.val v.val = true
      rw [blceAdj_eq_true_iff, hψ_len]
      left; right; exact ⟨i, hi, by simp [base, d, h]⟩
  have hinc_cl : ∀ (j : ℕ) (hj : j < m) (p : ℕ) (hp : p < 3),
      let lit := (ψ.getD j []).getD p (0, true)
      let xOut := if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1
      (∀ u v : Fin G.n,
        subPathArc base (1 + 3 * n + 6 * j + 2 * p) d (2 + 4 * n + 7 * j + 4 + p)
          (2 + 4 * n + 7 * j + p + 1) u.val v.val = true → D.Adj u v) ∧
      (∀ u v : Fin G.n,
        subPathArc base (1 + 3 * n + 6 * j + 2 * p + 1) d (2 + 4 * n + 7 * j + 4 + p)
          xOut u.val v.val = true → D.Adj u v) := by
    intro j hj p hp lit xOut
    refine ⟨?_, ?_⟩
    · intro u v h
      change blceAdj k n ψ u.val v.val = true
      rw [blceAdj_eq_true_iff, hψ_len]
      right; refine ⟨j, hj, Or.inr ⟨p, hp, ?_⟩⟩
      exact Or.inl (Or.inr h)
    · intro u v h
      change blceAdj k n ψ u.val v.val = true
      rw [blceAdj_eq_true_iff, hψ_len]
      right; refine ⟨j, hj, Or.inr ⟨p, hp, ?_⟩⟩
      exact Or.inr h
  have hvar_dir : ∀ (i : ℕ) (hi : i < n),
      D.Adj ⟨2 + 4 * i, by omega⟩ ⟨2 + 4 * i + 2, by omega⟩ ∧
      D.Adj ⟨2 + 4 * i + 1, by omega⟩ ⟨2 + 4 * i + 3, by omega⟩ := by
    intro i hi
    constructor
    all_goals
      change blceAdj k n ψ _ _ = true
      rw [blceAdj_eq_true_iff]
      left; right; exact ⟨i, hi, by simp⟩
  have hcl_dir : ∀ (j : ℕ) (hj : j < m) (p : ℕ) (hp : p < 3),
      let lit := (ψ.getD j []).getD p (0, true)
      let xIn := if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1
      have hlit_lt : lit.1 < n := hψ_var_lt j hj p hp
      D.Adj ⟨2 + 4 * n + 7 * j + p, by omega⟩ ⟨2 + 4 * n + 7 * j + 4 + p, by omega⟩ ∧
      D.Adj ⟨xIn, by dsimp only [xIn]; split_ifs <;> omega⟩
        ⟨2 + 4 * n + 7 * j + 4 + p, by omega⟩ := by
    intro j hj p hp lit xIn hlit_lt
    constructor
    all_goals
      change blceAdj k n ψ _ _ = true
      rw [blceAdj_eq_true_iff]
      right; refine ⟨j, by omega, Or.inr ⟨p, hp, ?_⟩⟩; simp [lit, xIn]
  have hcl_back : ∀ (j : ℕ) (hj : j < m),
      D.Adj ⟨2 + 4 * n + 7 * j + 3, by omega⟩ ⟨2 + 4 * n + 7 * j, by omega⟩ := by
    intro j hj; change blceAdj k n ψ _ _ = true
    rw [blceAdj_eq_true_iff]
    right; exact ⟨j, by omega, Or.inl (by simp)⟩
  have ha1_ak : Relation.TransGen D.Adj ⟨0, ha1_lt⟩ ⟨1, hak_lt⟩ :=
    (hsub_reach (by omega) hinc0).1
  have hbase_conn : ∀ u : Fin G.n, u.val < base →
      Relation.ReflTransGen D.Adj u ⟨0, ha1_lt⟩ ∧
      Relation.ReflTransGen D.Adj ⟨1, hak_lt⟩ u := by
    intro u hu
    by_cases hu0 : u.val = 0
    · have heq : u = ⟨0, ha1_lt⟩ := Fin.ext hu0; subst heq
      have hx0 := (hXC_mem_var 0 hn_pos).1
      exact ⟨.refl, .head hx0.2 (.single hx0.1)⟩
    · by_cases hu1 : u.val = 1
      · have heq : u = ⟨1, hak_lt⟩ := Fin.ext hu1; subst heq
        have hx0 := (hXC_mem_var 0 hn_pos).1
        exact ⟨.head hx0.2 (.single hx0.1), .refl⟩
      · by_cases huvar : u.val < 2 + 4 * n
        · let i := (u.val - 2) / 4
          have hi : i < n := by omega
          have hrem : u.val = 2 + 4 * i ∨ u.val = 2 + 4 * i + 1 ∨
              u.val = 2 + 4 * i + 2 ∨ u.val = 2 + 4 * i + 3 := by omega
          rcases hrem with h0 | h1 | h2 | h3
          · have heq : u = ⟨2 + 4 * i, by omega⟩ := Fin.ext h0; rw [heq]
            have hx := (hXC_mem_var i hi).1
            exact ⟨.single hx.1, .single hx.2⟩
          · have heq : u = ⟨2 + 4 * i + 1, by omega⟩ := Fin.ext h1; rw [heq]
            have hx := (hXC_mem_var i hi).2
            exact ⟨.single hx.1, .single hx.2⟩
          · have heq : u = ⟨2 + 4 * i + 2, by omega⟩ := Fin.ext h2; rw [heq]
            have hto := (hsub_reach (e := 1 + 3 * i) (hsrc := by omega) (hdst := by omega)
              (by omega) (hinc_var i hi).1).1
            have hx1 := (hXC_mem_var i hi).2
            have hx0 := (hXC_mem_var i hi).1
            exact ⟨hto.to_reflTransGen.tail hx1.1, .head hx0.2 (.single (hvar_dir i hi).1)⟩
          · have heq : u = ⟨2 + 4 * i + 3, by omega⟩ := Fin.ext h3; rw [heq]
            have hto := (hsub_reach (e := 1 + 3 * i + 2) (hsrc := by omega) (hdst := by omega)
              (by omega) (hinc_var i hi).2.2).1
            have hx0 := (hXC_mem_var i hi).1
            have hx1 := (hXC_mem_var i hi).2
            exact ⟨hto.to_reflTransGen.tail hx0.1, .head hx1.2 (.single (hvar_dir i hi).2)⟩
        · let j := (u.val - (2 + 4 * n)) / 7
          have hj : j < m := by omega
          let r := (u.val - (2 + 4 * n)) % 7
          by_cases hr4 : r < 4
          · have heq : u = ⟨2 + 4 * n + 7 * j + r, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]
            have hc := hXC_mem_cl j hj r hr4
            exact ⟨.single hc.1, .single hc.2⟩
          · let p := r - 4
            have hp : p < 3 := by omega
            have heq : u = ⟨2 + 4 * n + 7 * j + 4 + p, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]
            have hto := (hsub_reach (e := 1 + 3 * n + 6 * j + 2 * p)
              (hsrc := by omega) (hdst := by omega) (by omega) (hinc_cl j hj p hp).1).1
            have hc1 := hXC_mem_cl j hj (p + 1) (by omega)
            have hc0 := hXC_mem_cl j hj p (by omega)
            exact ⟨hto.to_reflTransGen.tail hc1.1,
              .head hc0.2 (.single (hcl_dir j hj p hp).1)⟩
  have hsub_conn : ∀ u : Fin G.n, base ≤ u.val →
      Relation.ReflTransGen D.Adj u ⟨0, ha1_lt⟩ ∧
      Relation.ReflTransGen D.Adj ⟨1, hak_lt⟩ u := by
    intro u hu
    have hdpos : 0 < d := by
      have : u.val < base + (1 + 3 * n + 6 * m) * d := u.isLt
      by_contra hd0; have hd_eq : d = 0 := by omega
      rw [hd_eq, mul_zero, add_zero] at this; omega
    let e := (u.val - base) / d
    let t := (u.val - base) % d
    have ht : t < d := Nat.mod_lt _ hdpos
    have he : e < 1 + 3 * n + 6 * m := by
      have hlt : u.val - base < (1 + 3 * n + 6 * m) * d := by
        have := u.isLt; change u.val - base < (1 + 3 * n + 6 * m) * d; omega
      exact (Nat.div_lt_iff_lt_mul hdpos).mpr hlt
    have hdm : e * d + t = u.val - base := by
      dsimp only [e, t]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hu_eq : u = ⟨base + e * d + t, by have := u.isLt; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hfin : ∀ {e' : ℕ} (he' : e = e') (hlt : base + e' * d + t < G.n),
        (⟨base + e * d + t, by have := u.isLt; omega⟩ : Fin G.n) = ⟨base + e' * d + t, hlt⟩ :=
      fun he' _ => Fin.ext (by dsimp; rw [he'])
    rw [hu_eq]
    by_cases he0 : e = 0
    · have hlt' : base + 0 * d + t < G.n := by rw [← he0]; have := u.isLt; omega
      rw [hfin he0 hlt']
      have h := (hsub_reach (hsrc := ha1_lt) (hdst := hak_lt) (by omega) hinc0).2 t ht hlt'
      exact ⟨h.2.trans (hbase_conn ⟨1, hak_lt⟩ (by dsimp; omega)).1,
        (hbase_conn ⟨0, ha1_lt⟩ (by dsimp; omega)).2.trans h.1⟩
    · by_cases hev : e < 1 + 3 * n
      · let i := (e - 1) / 3
        have hi : i < n := by omega
        have hrem : e = 1 + 3 * i ∨ e = 1 + 3 * i + 1 ∨ e = 1 + 3 * i + 2 := by
          have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
          generalize hr : (e - 1) % 3 = r
          have hi3 : 3 * i + r = e - 1 := hr ▸ Nat.div_add_mod (e - 1) 3
          have hmod : r < 3 := hr ▸ Nat.mod_lt (e - 1) (by decide)
          omega
        rcases hrem with h0 | h1 | h2
        · have hlt' : base + (1 + 3 * i) * d + t < G.n := by rw [← h0]; have := u.isLt; omega
          rw [hfin h0 hlt']
          have h := (hsub_reach (hsrc := by omega) (hdst := by omega)
            (by omega) (hinc_var i hi).1).2 t ht hlt'
          exact ⟨h.2.trans (hbase_conn _ (by dsimp; omega)).1,
            (hbase_conn _ (by dsimp; omega)).2.trans h.1⟩
        · have hlt' : base + (1 + 3 * i + 1) * d + t < G.n := by rw [← h1]; have := u.isLt; omega
          rw [hfin h1 hlt']
          have h := (hsub_reach (hsrc := by omega) (hdst := by omega)
            (by omega) (hinc_var i hi).2.1).2 t ht hlt'
          exact ⟨h.2.trans (hbase_conn _ (by dsimp; omega)).1,
            (hbase_conn _ (by dsimp; omega)).2.trans h.1⟩
        · have hlt' : base + (1 + 3 * i + 2) * d + t < G.n := by rw [← h2]; have := u.isLt; omega
          rw [hfin h2 hlt']
          have h := (hsub_reach (hsrc := by omega) (hdst := by omega)
            (by omega) (hinc_var i hi).2.2).2 t ht hlt'
          exact ⟨h.2.trans (hbase_conn _ (by dsimp; omega)).1,
            (hbase_conn _ (by dsimp; omega)).2.trans h.1⟩
      · let j := (e - (1 + 3 * n)) / 6
        have hj : j < m := by omega
        let q := (e - (1 + 3 * n)) % 6
        let p := q / 2
        have hp : p < 3 := by omega
        rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with hq0 | hq1
        · have he_eq : e = 1 + 3 * n + 6 * j + 2 * p := by
            have hj6 : 6 * j + q = e - (1 + 3 * n) := Nat.div_add_mod _ 6
            have hp2 : 2 * p + q % 2 = q := Nat.div_add_mod _ 2
            omega
          have hlt' : base + (1 + 3 * n + 6 * j + 2 * p) * d + t < G.n := by
            rw [← he_eq]; have := u.isLt; omega
          rw [hfin he_eq hlt']
          have h := (hsub_reach (hsrc := by omega) (hdst := by omega)
            (by omega) (hinc_cl j hj p hp).1).2 t ht hlt'
          exact ⟨h.2.trans (hbase_conn _ (by dsimp; omega)).1,
            (hbase_conn _ (by dsimp; omega)).2.trans h.1⟩
        · have he_eq : e = 1 + 3 * n + 6 * j + 2 * p + 1 := by
            have hj6 : 6 * j + q = e - (1 + 3 * n) := Nat.div_add_mod _ 6
            have hp2 : 2 * p + q % 2 = q := Nat.div_add_mod _ 2
            omega
          have hlt' : base + (1 + 3 * n + 6 * j + 2 * p + 1) * d + t < G.n := by
            rw [← he_eq]; have := u.isLt; omega
          rw [hfin he_eq hlt']
          have hlit_lt := hψ_var_lt j hj p hp
          have h := (hsub_reach (hsrc := by omega) (hdst := by split_ifs <;> omega)
            (by omega) (hinc_cl j hj p hp).2).2 t ht hlt'
          exact ⟨h.2.trans (hbase_conn _ (by dsimp only; split_ifs <;> omega)).1,
            (hbase_conn _ (by dsimp; omega)).2.trans h.1⟩
  have hSC : IsStronglyConnected D := by
    intro u v
    have hu := if h : u.val < base then (hbase_conn u h).1 else (hsub_conn u (by omega)).1
    have hv := if h : v.val < base then (hbase_conn v h).2 else (hsub_conn v (by omega)).2
    exact (hu.trans ha1_ak.to_reflTransGen).trans hv
  have hNT : IsNonTrivial D :=
    ⟨⟨2 + 4 * 0, by omega⟩, ⟨0, ha1_lt⟩, (hXC_mem_var 0 hn_pos).1.1⟩
  have hloopless : ∀ v : Fin G.n, ¬D.Adj v v :=
    blce_loopless hψ_len hψ_var_lt (fun _ _ => Iff.rfl)
  -- Backward direction: `G ∈ kBLCE k → ψ.Satisfiable`.
  have hback : G ∈ kBLCE k → ψ.Satisfiable := by
    rintro ⟨s', hs'⟩
    have hklab' : IsKLabeling D (updateLabel s') k :=
      (prop_klab D hSC hNT s' (by omega)).mp hs'
    have hak_no_pos : ∀ u : Fin G.n,
        Relation.TransGen (reverseDigraph D (updateLabel s')).Adj ⟨1, hak_lt⟩ u →
        Relation.TransGen (reverseDigraph D (updateLabel s')).Adj u ⟨1, hak_lt⟩ →
        u = ⟨1, hak_lt⟩ := by
      obtain ⟨l, hlen, hl0, hllast, hlstep, hlmid⟩ :=
        hsub_walk 0 0 1 ha1_lt hak_lt (by omega) hinc0
      exact blce_ak_no_pos hk hψ_len hψ_var_lt (fun _ _ => Iff.rfl)
        ha1_lt hak_lt s' hklab' l hlen hl0 hllast hlstep hlmid
    -- Step B: isolate `{a_k}` as first block `B_0`.
    have hno_forb' : ¬HasForbiddenCycle D (updateLabel s') :=
      (lemma_car_updateDigraph D (updateLabel s')).mp ⟨s', fun _ _ _ => rfl⟩
    obtain ⟨s₁, hs₁_lab, hs₁_scc⟩ :=
      exists_blockSchedule_scc_of_no_forbidden hno_forb'
    have hs₁_ne : (limitCycleSet (applySchedule (conjunctiveFun D) s₁) k).Nonempty := by
      rw [applySchedule_eq_of_updateLabel_eq D s₁ s' hs₁_lab]; exact hs'
    obtain ⟨s, -, hs_first, hs_ne⟩ := cor_perm_first_block (conjunctiveFun D) s₁ hs₁_ne
      (s₁.block ⟨1, hak_lt⟩)
    have hs_ak : ∀ u : Fin G.n, s.block u = ⟨0, Fin.pos (s.block ⟨1, hak_lt⟩)⟩ ↔
        u = ⟨1, hak_lt⟩ := by
      intro u
      rw [hs_first u]
      constructor
      · intro h
        have hsame := (hs₁_scc u ⟨1, hak_lt⟩).mp h
        rcases eq_or_ne u ⟨1, hak_lt⟩ with rfl | hne
        · rfl
        · have h1 : Relation.TransGen (reverseDigraph D (updateLabel s')).Adj
              ⟨1, hak_lt⟩ u := by
            cases hsame.2 with
            | refl => exact absurd rfl hne
            | tail h' hstep => exact Relation.TransGen.trans_right h' (.single hstep)
          have h2 : Relation.TransGen (reverseDigraph D (updateLabel s')).Adj
              u ⟨1, hak_lt⟩ := by
            cases hsame.1 with
            | refl => exact absurd rfl hne
            | tail h' hstep => exact Relation.TransGen.trans_right h' (.single hstep)
          exact hak_no_pos u h1 h2
      · rintro rfl; rfl
    -- Step C: construct potential `pot : Fin G.n → Fin k`.
    have hklab : IsKLabeling D (updateLabel s) k :=
      (prop_klab D hSC hNT s (by omega)).mp hs_ne
    let lab := updateLabel s
    obtain ⟨pot, hpot_ak, hpot_arc⟩ :=
      exists_potential_of_isKLabeling D hSC lab (by omega) hklab ⟨1, hak_lt⟩
    have hpot_XC : ∀ v : Fin G.n, D.Adj ⟨1, hak_lt⟩ v → (pot v).val = 0 := by
      intro v hv
      have hne : v ≠ ⟨1, hak_lt⟩ := fun h => hloopless v (h ▸ hv)
      have hlt_blk : s.block ⟨1, hak_lt⟩ < s.block v := by
        have h0 : s.block ⟨1, hak_lt⟩ = ⟨0, Fin.pos (s.block ⟨1, hak_lt⟩)⟩ :=
          (hs_ak _).mpr rfl
        have hnot0 : s.block v ≠ ⟨0, Fin.pos (s.block ⟨1, hak_lt⟩)⟩ :=
          fun h => hne ((hs_ak v).mp h)
        rw [h0]; exact lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hnot0)
      have hfl : lab ⟨1, hak_lt⟩ v = false :=
        (updateLabel_eq_false_iff s ⟨1, hak_lt⟩ v).mpr hlt_blk
      have ha := hpot_arc _ _ hv
      rw [hpot_ak, hfl] at ha; simpa using ha
    -- Path direction lemma along subdivided arcs `e` (including explicit `⊖`-arc witness).
    have hpath_dir : ∀ {e src dst : ℕ} {hsrc : src < G.n} {hdst : dst < G.n},
        e < 1 + 3 * n + 6 * m →
        (∀ u v : Fin G.n, subPathArc base e d src dst u.val v.val = true → D.Adj u v) →
        ((pot ⟨src, hsrc⟩).val = (pot ⟨dst, hdst⟩).val →
          Relation.ReflTransGen (reverseDigraph D lab).Adj ⟨dst, hdst⟩ ⟨src, hsrc⟩ ∧
          ∃ w : Fin G.n, D.Adj w ⟨dst, hdst⟩ ∧ lab w ⟨dst, hdst⟩ = false ∧
            Relation.ReflTransGen (reverseDigraph D lab).Adj w ⟨src, hsrc⟩) ∧
        ((pot ⟨src, hsrc⟩).val = 1 → (pot ⟨dst, hdst⟩).val = 0 →
          Relation.ReflTransGen (reverseDigraph D lab).Adj ⟨src, hsrc⟩ ⟨dst, hdst⟩) := by
      intro e src dst hsrc hdst he hinc
      obtain ⟨l, hlen, hl0, hllast, hlstep, _⟩ := hsub_walk e src dst hsrc hdst he hinc
      exact path_dir_of_potential D lab hk pot hpot_arc l hlen hl0 hllast hlstep
    have hno_forb : ¬HasForbiddenCycle D lab :=
      (lemma_car_updateDigraph D lab).mp ⟨s, fun _ _ _ => rfl⟩
    let vx : Fin n → Fin G.n := fun i => ⟨2 + 4 * i.val, by have := i.isLt; omega⟩
    let vxb : Fin n → Fin G.n := fun i => ⟨2 + 4 * i.val + 1, by have := i.isLt; omega⟩
    let vt : Fin n → Fin G.n := fun i => ⟨2 + 4 * i.val + 2, by have := i.isLt; omega⟩
    let vf : Fin n → Fin G.n := fun i => ⟨2 + 4 * i.val + 3, by have := i.isLt; omega⟩
    let vc : Fin m → Fin 4 → Fin G.n := fun j p =>
      ⟨2 + 4 * n + 7 * j.val + p.val, by have := j.isLt; have := p.isLt; omega⟩
    let vl : Fin m → Fin 3 → Fin G.n := fun j p =>
      ⟨2 + 4 * n + 7 * j.val + 4 + p.val, by have := j.isLt; have := p.isLt; omega⟩
    refine blce_sat_of_potential hk hψ_len hψ_cl3 hψ_var_lt D lab pot vx vxb vt vf vc vl
      hpot_arc hno_forb
      (fun i => ⟨hpot_XC _ (hXC_mem_var i.val i.isLt).1.2,
        hpot_XC _ (hXC_mem_var i.val i.isLt).2.2⟩)
      (fun j p => hpot_XC _ (hXC_mem_cl j.val j.isLt p.val p.isLt).2)
      (fun i => hvar_dir i.val i.isLt)
      (fun i => by
        have hi := i.isLt
        have hp1 := hpath_dir (hsrc := by omega) (hdst := by omega)
          (by omega) (hinc_var i.val hi).1
        have hp2 := hpath_dir (hsrc := by omega) (hdst := by omega)
          (by omega) (hinc_var i.val hi).2.1
        have hp3 := hpath_dir (hsrc := by omega) (hdst := by omega)
          (by omega) (hinc_var i.val hi).2.2
        exact ⟨⟨fun heq => (hp1.1 heq).1, hp1.2⟩, hp2.1, ⟨fun heq => (hp3.1 heq).1, hp3.2⟩⟩)
      (fun j p => by
        have hcd := hcl_dir j.val j.isLt p.val p.isLt
        refine ⟨hcd.1, fun hpol => ?_, fun hpol => ?_⟩
        · have h2 := hcd.2; simp only [hpol, ↓reduceIte] at h2; exact h2
        · have h2 := hcd.2; simp only [hpol, Bool.false_eq_true, ↓reduceIte] at h2; exact h2)
      (fun j p => by
        have hj := j.isLt; have hp := p.isLt
        have hlit_lt := hψ_var_lt j.val hj p.val hp
        have hc1 := (hinc_cl j.val hj p.val hp).1
        have hc2 := (hinc_cl j.val hj p.val hp).2
        have hpd1 := hpath_dir (hsrc := by omega) (hdst := by omega) (by omega) hc1
        refine ⟨fun heq => (hpd1.1 heq).1, fun hpol => ?_, fun hpol => ?_⟩
        · have hc2' : ∀ u v : Fin G.n,
              subPathArc base (1 + 3 * n + 6 * j.val + 2 * p.val + 1) d
                (2 + 4 * n + 7 * j.val + 4 + p.val)
                (2 + 4 * ((ψ.getD j.val []).getD p.val (0, true)).1 + 1) u.val v.val = true →
              D.Adj u v := fun u v h => hc2 u v (by rw [hpol]; exact h)
          have hpd2 := hpath_dir (hsrc := by omega) (hdst := by omega) (by omega) hc2'
          exact ⟨fun heq => (hpd2.1 heq).1, hpd2.2⟩
        · have hc2' : ∀ u v : Fin G.n,
              subPathArc base (1 + 3 * n + 6 * j.val + 2 * p.val + 1) d
                (2 + 4 * n + 7 * j.val + 4 + p.val)
                (2 + 4 * ((ψ.getD j.val []).getD p.val (0, true)).1) u.val v.val = true →
              D.Adj u v := fun u v h => hc2 u v (by rw [hpol]; exact h)
          have hpd2 := hpath_dir (hsrc := by omega) (hdst := by omega) (by omega) hc2'
          exact ⟨fun heq => (hpd2.1 heq).1, hpd2.2⟩)
      (fun j => hcl_back j.val j.isLt)
  exact ⟨hSC, hNT, hloopless, hback⟩

end Papers.arxiv_2203_11361
