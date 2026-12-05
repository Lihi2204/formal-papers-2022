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

public import Papers.arxiv_2203_11361.BlockSequential
import Mathlib.Data.Fintype.Perm

/-!
# Block-Sequential Schedule Theorems and Cyclic Permutation Lemma

Further block-sequential results for `arXiv:2203.11361`:

## Main definitions

* `Papers.arxiv_2203_11361.digraphBLCEnoSLCE`: the 5-vertex sharpness witness of Figure
  `figure:BLCEnoSLCE`.

## Main results

* `Papers.arxiv_2203_11361.thm_impl`: Theorem `thm:impl` (`k-BLCE → (k-1)-SLCE → (k-1)-BLCE` for
  `k ≥ 3`).
* `Papers.arxiv_2203_11361.example_BLCEnoSLCE`: sharpness of `k ≥ 3` (Figure `figure:BLCEnoSLCE`).
* `Papers.arxiv_2203_11361.lemma_perm`, `cor_perm_first_block`: Lemma `lem:perm` and its
  first-block corollary.
-/

public section

namespace Papers.arxiv_2203_11361

private theorem getElem_eq {α : Type*} {l : List α} {i j : ℕ} {hi : i < l.length}
    {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

/-! ### Theorem `thm:impl`: `k-BLCE → (k-1)-SLCE → (k-1)-BLCE` for `k ≥ 3` -/

/-- **Theorem (`thm:impl`)**: for any conjunctive network `f = conjunctiveFun D` with strongly
connected non-trivial `D` and any `k ≥ 3`:
`k-BLCE(f) → (k-1)-SLCE(f) → (k-1)-BLCE(f)`. -/
theorem thm_impl {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hSC : IsStronglyConnected D) (hNT : IsNonTrivial D) {k : ℕ} (hk : 3 ≤ k) :
    ((∃ s : BlockSchedule V,
        (limitCycleSet (applySchedule (conjunctiveFun D) s) k).Nonempty) →
      ∃ s' : BlockSchedule V, s'.IsSequential ∧
        (limitCycleSet (applySchedule (conjunctiveFun D) s') (k - 1)).Nonempty) ∧
    ((∃ s' : BlockSchedule V, s'.IsSequential ∧
        (limitCycleSet (applySchedule (conjunctiveFun D) s') (k - 1)).Nonempty) →
      ∃ s'' : BlockSchedule V,
        (limitCycleSet (applySchedule (conjunctiveFun D) s'') (k - 1)).Nonempty) := by
  refine ⟨?_, fun ⟨s', _, hs'⟩ => ⟨s', hs'⟩⟩
  rintro ⟨s, hs⟩
  have hklab : IsKLabeling D (updateLabel s) k := (prop_klab D hSC hNT s (by omega)).mp hs
  let lab := updateLabel s
  -- Build the `k`-partition `P : V → Fin k` directly from `⊕`-arc counts along walks from `u₀`.
  have ⟨u₀, _, _⟩ := hNT
  -- Define `Step` on `V × ℕ` tracking the number of `⊕`-arcs along walks!
  let Step : (V × ℕ) → (V × ℕ) → Prop :=
    fun x y => D.Adj x.1 y.1 ∧ y.2 = x.2 + if lab x.1 y.1 then 1 else 0
  have hreach_step : ∀ v : V, ∃ p : ℕ, Relation.ReflTransGen Step (u₀, 0) (v, p) := by
    intro v
    have h := hSC u₀ v
    induction h with
    | refl => exact ⟨0, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p + if lab a b then 1 else 0, hp.tail ⟨hab, rfl⟩⟩
  have hstep_to_closed : ∀ {a b : V} {p : ℕ},
      Relation.ReflTransGen Step (a, 0) (b, p) →
      ∀ {q : ℕ}, Relation.ReflTransGen Step (b, 0) (a, q) →
      k ∣ p + q := by
    -- Any `ReflTransGen Step (a, n) (b, n + p)` can be shifted by `n`; build a closed walk in `D`
    -- with `p + q` positive arcs and apply `dvd_posArcCount_of_isClosedWalk hklab`!
    have hshift : ∀ {x y : V × ℕ}, Relation.ReflTransGen Step x y →
        ∀ m : ℕ, Relation.ReflTransGen Step (x.1, x.2 + m) (y.1, y.2 + m) := by
      intro x y h m
      induction h with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        refine ih.tail ⟨huv.1, ?_⟩
        dsimp only; rw [huv.2]; omega
    intro a b p hp q hq
    have hloop : Relation.ReflTransGen Step (a, 0) (a, p + q) := by
      have hq' := hshift hq p
      simp only [Nat.zero_add] at hq'
      rw [Nat.add_comm q p] at hq'
      exact hp.trans hq'
    -- Convert `ReflTransGen Step (a, 0) (a, m)` to `k ∣ m` directly via `IsClosedWalk`!
    -- Even simpler: prove `∀ {x y : V × ℕ}, ReflTransGen Step x y → y.1 = x.1 → k ∣ (y.2 - x.2)`?
    -- Actually convert `ReflTransGen Step (a, m) (b, m + r)` into a list of vertices!
    have hstep_list : ∀ {x y : V × ℕ}, Relation.ReflTransGen Step x y →
        x.2 ≤ y.2 ∧
        (x = y ∨
          ∃ l : List V, l ≠ [] ∧ (∀ h : l ≠ [], l.head h = x.1) ∧
            (∀ i : ℕ, (hi : i + 1 < l.length) → D.Adj l[i] l[i + 1]) ∧
            (∀ h : l ≠ [], D.Adj (l[l.length - 1]'(by
              have := List.length_pos_of_ne_nil h; omega)) y.1) ∧
            (List.finRange l.length).countP (fun i =>
              if hi : i.val + 1 < l.length then lab l[i] l[i.val + 1]
              else lab l[i] y.1) = y.2 - x.2) := by
      intro x y h
      induction h with
      | refl => exact ⟨le_rfl, Or.inl rfl⟩
      | @tail u v h1 h2 ih =>
        obtain ⟨hle, hcase⟩ := ih
        have hle' : x.2 ≤ v.2 := by have := h2.2; omega
        refine ⟨hle', Or.inr ?_⟩
        rcases hcase with rfl | ⟨l, hlne, hlh, hla, hllast, hlcnt⟩
        · refine ⟨[x.1], List.cons_ne_nil _ _, fun _ => rfl, fun _ hi => by simp at hi,
            fun _ => by simpa using h2.1, ?_⟩
          have hv2 : v.2 - x.2 = if lab x.1 v.1 then 1 else 0 := by have := h2.2; omega
          rw [hv2]
          cases hl : lab x.1 v.1 <;> simp [List.finRange_succ, hl]
        · refine ⟨l ++ [u.1], List.append_ne_nil_of_left_ne_nil hlne _, ?_, ?_, ?_, ?_⟩
          · intro _; rw [List.head_append_of_ne_nil hlne, hlh hlne]
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hilt : i + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
              exact hla i hilt
            · have hieq : i = l.length - 1 := by omega
              have hzero : i + 1 - l.length = 0 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                getElem_eq (hj := by simp) hzero, List.getElem_singleton]
              have hget : l[i]'(by omega) = l[l.length - 1]'(by omega) := by subst hieq; rfl
              rw [hget]; exact hllast hlne
          · intro _
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
            rw [List.getElem_append_right le_rfl]; simp [h2.1]
          · have hsplit : List.finRange (l ++ [u.1]).length =
                (List.finRange l.length).map (fun i => ⟨i.val, by
                  simp only [List.length_append, List.length_singleton]; omega⟩) ++
                [⟨l.length, by simp⟩] := by
              apply List.ext_getElem
              · simp
              · intro i hi1 hi2
                simp only [List.length_finRange, List.length_append, List.length_singleton] at hi1
                rw [List.getElem_finRange]
                by_cases hil : i < l.length
                · rw [List.getElem_append_left (by simp [hil]), List.getElem_map,
                    List.getElem_finRange]
                  rfl
                · rw [List.getElem_append_right (by simp; omega)]
                  simp only [List.length_map, List.length_finRange, show i - l.length = 0 by omega,
                    List.getElem_singleton]
                  apply Fin.ext; dsimp; omega
            rw [hsplit, List.countP_append, List.countP_map, List.countP_singleton]
            have hleft : (List.finRange l.length).countP ((fun i : Fin (l ++ [u.1]).length =>
                if hi : i.val + 1 < (l ++ [u.1]).length then
                  lab (l ++ [u.1])[i] (l ++ [u.1])[i.val + 1]
                else lab (l ++ [u.1])[i] v.1) ∘ fun i => ⟨i.val, by
                  simp only [List.length_append, List.length_singleton]; omega⟩) = u.2 - x.2 := by
              rw [← hlcnt]; congr 1; funext ⟨i, hi⟩
              simp only [Function.comp_def, Fin.getElem_fin]
              have hilt : i + 1 < (l ++ [u.1]).length := by simp; omega
              simp only [hilt, ↓reduceDIte]
              rw [List.getElem_append_left hi]
              split_ifs with hlt
              · rw [List.getElem_append_left hlt]
              · have hzero : i + 1 - l.length = 0 := by omega
                rw [List.getElem_append_right (by omega), getElem_eq (hj := by simp) hzero,
                  List.getElem_singleton]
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
        · rw [getElem_eq (Nat.mod_eq_of_lt hi1)]; exact hca i hi1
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
          · simp only [hi1, ↓reduceDIte]
            rw [getElem_eq (Nat.mod_eq_of_lt hi1)]
          · have hmod : (i + 1) % c.length = 0 := by
              rw [show i + 1 = c.length by omega, Nat.mod_self]
            simp only [hi1, ↓reduceDIte]
            rw [getElem_eq (hj := List.length_pos_of_ne_nil hcne) hmod,
              ← List.head_eq_getElem hcne, hch hcne]
      rwa [← hcnt_eq]
  have hreach_any : ∀ x y : V, Relation.ReflTransGen D.Adj x y →
      ∃ q : ℕ, Relation.ReflTransGen Step (x, 0) (y, q) := by
    intro x y h
    induction h with
    | refl => exact ⟨0, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q + if lab a b then 1 else 0, hq.tail ⟨hab, rfl⟩⟩
  have hmod_unique : ∀ {v : V} {p₁ p₂ : ℕ},
      Relation.ReflTransGen Step (u₀, 0) (v, p₁) →
      Relation.ReflTransGen Step (u₀, 0) (v, p₂) →
      p₁ % k = p₂ % k := by
    intro v p₁ p₂ h1 h2
    obtain ⟨q, hq⟩ := hreach_any v u₀ (hSC v u₀)
    have hd1 : k ∣ p₁ + q := hstep_to_closed h1 hq
    have hd2 : k ∣ p₂ + q := hstep_to_closed h2 hq
    have hm1 : (p₁ + q) % k = 0 := Nat.mod_eq_zero_of_dvd hd1
    have hm2 : (p₂ + q) % k = 0 := Nat.mod_eq_zero_of_dvd hd2
    have hsum : (p₁ % k + q % k) % k = (p₂ % k + q % k) % k := by
      rw [← Nat.add_mod, ← Nat.add_mod, hm1, hm2]
    have h1lt : p₁ % k < k := Nat.mod_lt _ (by omega)
    have h2lt : p₂ % k < k := Nat.mod_lt _ (by omega)
    have hqlt : q % k < k := Nat.mod_lt _ (by omega)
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
  let P : V → Fin k := fun v => ⟨(Classical.choose (hreach_step v)) % k, Nat.mod_lt _ (by omega)⟩
  have hP_arc : ∀ u v : V, D.Adj u v →
      (P v).val = ((P u).val + if lab u v then 1 else 0) % k := by
    intro u v huv
    have hu := Classical.choose_spec (hreach_step u)
    have hv := Classical.choose_spec (hreach_step v)
    have hu' : Relation.ReflTransGen Step (u₀, 0) (v, Classical.choose (hreach_step u) +
        if lab u v then 1 else 0) := hu.tail ⟨huv, rfl⟩
    have := hmod_unique hv hu'
    simp only [P]
    rw [this, Nat.mod_add_mod]
  -- Lexicographic sequential score: `(r u, s.block u, idx u)` where `r` sends
  -- `0 ↦ k-2, 1 ↦ k-3, ..., k-2 ↦ 0, k-1 ↦ k-1`.
  let r : V → ℕ := fun u => if (P u).val = k - 1 then k - 1 else k - 2 - (P u).val
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let M : ℕ := Fintype.card V + 1
  let B : ℕ := s.numBlocks + 1
  let score : V → ℕ := fun u => (r u * B + (s.block u).val) * M + (idx u).val
  have hscore_inj : Function.Injective score := by
    intro u v huv
    have hidx_u : (idx u).val < M := Nat.lt_succ_of_lt (idx u).isLt
    have hidx_v : (idx v).val < M := Nat.lt_succ_of_lt (idx v).isLt
    have h1 : (idx u).val = (idx v).val := by
      have hm := congrArg (· % M) huv
      simp only [score, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx_u,
        Nat.mod_eq_of_lt hidx_v] at hm
      exact hm
    exact idx.injective (Fin.ext h1)
  obtain ⟨s', hs'_le, hs'_eq⟩ := exists_blockSchedule_of_score score
  have hs'_seq : s'.IsSequential := fun u v h => hscore_inj ((hs'_eq u v).mp h)
  -- Compute `updateLabel s'` on every arc of `D` and verify it is a `(k - 1)`-labeling!
  let P' : V → Fin (k - 1) := fun u =>
    ⟨if (P u).val = k - 1 then k - 2 else (P u).val, by
      have := (P u).isLt; split_ifs <;> omega⟩
  have hP'_arc : ∀ u v : V, D.Adj u v →
      (P' v).val = ((P' u).val + if updateLabel s' u v then 1 else 0) % (k - 1) := by
    intro u v huv
    have hPa := hP_arc u v huv
    have hPu := (P u).isLt
    have hPv := (P v).isLt
    have hidx_u : (idx u).val < M := Nat.lt_succ_of_lt (idx u).isLt
    have hidx_v : (idx v).val < M := Nat.lt_succ_of_lt (idx v).isLt
    have hsb_u : (s.block u).val < B := Nat.lt_succ_of_lt (s.block u).isLt
    have hsb_v : (s.block v).val < B := Nat.lt_succ_of_lt (s.block v).isLt
    cases hlab : lab u v with
    | false =>
      -- `lab u v = false` → `s.block u < s.block v`, `P v = P u`, `r v = r u`, `score u < score v`
      have hPv_eq : (P v).val = (P u).val := by
        rw [hPa, hlab]; simp [Nat.mod_eq_of_lt hPu]
      have hr_eq : r u = r v := by simp [r, hPv_eq]
      have hs_lt : (s.block u).val < (s.block v).val := by
        have := (updateLabel_eq_false_iff s u v).mp hlab
        exact Fin.lt_def.mp this
      have hsc_lt : score u < score v := by
        simp only [score, hr_eq]
        have hmul : r v * B + (s.block u).val + 1 ≤ r v * B + (s.block v).val := by omega
        calc (r v * B + (s.block u).val) * M + (idx u).val
            < (r v * B + (s.block u).val) * M + M := by omega
          _ = (r v * B + (s.block u).val + 1) * M := by rw [Nat.succ_mul]
          _ ≤ (r v * B + (s.block v).val) * M := Nat.mul_le_mul_right M hmul
          _ ≤ (r v * B + (s.block v).val) * M + (idx v).val := Nat.le_add_right _ _
      have hs'lab : updateLabel s' u v = false :=
        (updateLabel_eq_false_iff s' u v).mpr
          (lt_of_le_of_ne ((hs'_le u v).mpr hsc_lt.le) (fun h => by
            have := (hs'_eq u v).mp h; omega))
      rw [hs'lab]
      simp only [P', hPv_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split_ifs <;> rw [Nat.mod_eq_of_lt (by omega)]
    | true =>
      -- `lab u v = true` → `(P v).val = ((P u).val + 1) % k`
      rw [hlab] at hPa
      simp only [↓reduceIte] at hPa
      by_cases hu_mid : (P u).val = k - 2
      · -- `P u = k - 2`, `P v = k - 1`: `r u = 0 < k - 1 = r v` → `score u < score v` → `⊖`
        have hPv_eq : (P v).val = k - 1 := by
          rw [hPa, hu_mid, show k - 2 + 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hru : r u = 0 := by simp [r, hu_mid]; omega
        have hrv : r v = k - 1 := by simp [r, hPv_eq]
        have hsc_lt : score u < score v := by
          simp only [score, hru, hrv, Nat.zero_mul, Nat.zero_add]
          have h1 : (s.block u).val + 1 ≤ (k - 1) * B + (s.block v).val := by
            have : B ≤ (k - 1) * B := Nat.le_mul_of_pos_left B (by omega)
            omega
          calc (s.block u).val * M + (idx u).val
              < (s.block u).val * M + M := by omega
            _ = ((s.block u).val + 1) * M := by rw [Nat.succ_mul]
            _ ≤ ((k - 1) * B + (s.block v).val) * M := Nat.mul_le_mul_right M h1
            _ ≤ ((k - 1) * B + (s.block v).val) * M + (idx v).val := Nat.le_add_right _ _
        have hs'lab : updateLabel s' u v = false :=
          (updateLabel_eq_false_iff s' u v).mpr
            (lt_of_le_of_ne ((hs'_le u v).mpr hsc_lt.le) (fun h => by
              have := (hs'_eq u v).mp h; omega))
        rw [hs'lab]
        simp only [P', hu_mid, hPv_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [show (if k - 2 = k - 1 then k - 2 else k - 2) = k - 2 by split_ifs <;> rfl]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      · by_cases hu_last : (P u).val = k - 1
        · -- `P u = k - 1`, `P v = 0`: `r u = k - 1 > k - 2 = r v` → `score v < score u` → `⊕`
          have hPv_eq : (P v).val = 0 := by
            rw [hPa, hu_last, show k - 1 + 1 = k by omega, Nat.mod_self]
          have hru : r u = k - 1 := by simp [r, hu_last]
          have hrv : r v = k - 2 := by simp [r, hPv_eq]; omega
          have hsc_lt : score v < score u := by
            simp only [score, hru, hrv]
            have h1 : (k - 2) * B + (s.block v).val + 1 ≤ (k - 1) * B + (s.block u).val := by
              have : (k - 2) * B + B = (k - 1) * B := by
                rw [← Nat.succ_mul]; congr 1; omega
              omega
            calc ((k - 2) * B + (s.block v).val) * M + (idx v).val
                < ((k - 2) * B + (s.block v).val) * M + M := by omega
              _ = ((k - 2) * B + (s.block v).val + 1) * M := by rw [Nat.succ_mul]
              _ ≤ ((k - 1) * B + (s.block u).val) * M := Nat.mul_le_mul_right M h1
              _ ≤ ((k - 1) * B + (s.block u).val) * M + (idx u).val := Nat.le_add_right _ _
          have hs'lab : updateLabel s' u v = true :=
            (updateLabel_eq_true_iff s' u v).mpr ((hs'_le v u).mpr hsc_lt.le)
          rw [hs'lab]
          simp only [P', hu_last, hPv_eq, ↓reduceIte, show (0 : ℕ) ≠ k - 1 by omega]
          rw [show k - 2 + 1 = k - 1 by omega, Nat.mod_self]
        · -- `P u < k - 2`, `P v = P u + 1 ≤ k - 2`: `r v < r u`, so `score v < score u` → `⊕`
          have hPv_eq : (P v).val = (P u).val + 1 := by
            rw [hPa, Nat.mod_eq_of_lt (by omega)]
          have hru : r u = k - 2 - (P u).val := by simp [r, hu_last]
          have hrv : r v = k - 2 - ((P u).val + 1) := by
            simp [r, hPv_eq, show (P u).val + 1 ≠ k - 1 by omega]
          have hsc_lt : score v < score u := by
            simp only [score, hru, hrv]
            have hstep : (k - 2 - ((P u).val + 1)) * B + B = (k - 2 - (P u).val) * B := by
              rw [← Nat.succ_mul]; congr 1; omega
            have h1 : (k - 2 - ((P u).val + 1)) * B + (s.block v).val + 1 ≤
                (k - 2 - (P u).val) * B + (s.block u).val := by omega
            calc ((k - 2 - ((P u).val + 1)) * B + (s.block v).val) * M + (idx v).val
                < ((k - 2 - ((P u).val + 1)) * B + (s.block v).val) * M + M := by omega
              _ = ((k - 2 - ((P u).val + 1)) * B + (s.block v).val + 1) * M := by rw [Nat.succ_mul]
              _ ≤ ((k - 2 - (P u).val) * B + (s.block u).val) * M := Nat.mul_le_mul_right M h1
              _ ≤ ((k - 2 - (P u).val) * B + (s.block u).val) * M + (idx u).val :=
                  Nat.le_add_right _ _
          have hs'lab : updateLabel s' u v = true :=
            (updateLabel_eq_true_iff s' u v).mpr ((hs'_le v u).mpr hsc_lt.le)
          rw [hs'lab]
          simp only [P', hu_last, hPv_eq, ↓reduceIte, show (P u).val + 1 ≠ k - 1 by omega]
          exact (Nat.mod_eq_of_lt (by omega)).symm
  -- Conclude `IsKLabeling D (updateLabel s') (k - 1)` by telescoping `hP'_arc` around every cycle
  have hs'_klab : IsKLabeling D (updateLabel s') (k - 1) := by
    intro c ⟨hc, _⟩
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
    have htele : ∀ t ≤ c.length,
        (P' (c[t % c.length]'(Nat.mod_lt _ hpos))).val =
          ((P' (c[0]'hpos)).val + (List.finRange t).countP (fun i =>
            updateLabel s' (c[i.val % c.length]'(Nat.mod_lt _ hpos))
              (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos)))) % (k - 1) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.zero_mod, List.finRange_zero, List.countP_nil, Nat.add_zero]
        exact (Nat.mod_eq_of_lt (P' _).isLt).symm
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        let j : Fin c.length := ⟨t % c.length, Nat.mod_lt _ hpos⟩
        have hadj := hc.2 j
        have hmod : (j.val + 1) % c.length = (t + 1) % c.length := by simp [j, Nat.mod_add_mod]
        have hadj' : D.Adj (c[t % c.length]'(Nat.mod_lt _ hpos))
            (c[(t + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
          simp only [Fin.getElem_fin] at hadj
          exact (congrArg (D.Adj _) (getElem_eq hmod)).mp hadj
        have hstep := hP'_arc _ _ hadj'
        rw [hstep, hprev, Nat.mod_add_mod]
        have hfr : List.finRange (t + 1) =
            (List.finRange t).map (fun i => ⟨i.val, by omega⟩) ++ [⟨t, Nat.lt_succ_self t⟩] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_finRange] at hi1
            rw [List.getElem_finRange]
            by_cases hit : i < t
            · rw [List.getElem_append_left (by simp [hit]), List.getElem_map,
                List.getElem_finRange]
              rfl
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_finRange, show i - t = 0 by omega,
                List.getElem_singleton]
              apply Fin.ext; dsimp; omega
        rw [hfr, List.countP_append, List.countP_map, List.countP_singleton]
        congr 1
        have hcomp : (List.finRange t).countP ((fun i : Fin (t + 1) =>
            updateLabel s' (c[i.val % c.length]'(Nat.mod_lt _ hpos))
              (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) ∘ fun i => ⟨i.val, by omega⟩) =
            (List.finRange t).countP (fun i =>
              updateLabel s' (c[i.val % c.length]'(Nat.mod_lt _ hpos))
                (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) := rfl
        rw [hcomp]
        cases updateLabel s' _ _ <;> simp [Nat.add_assoc]
    have h := htele c.length le_rfl
    simp only [Nat.mod_self] at h
    have hcnt_eq : (List.finRange c.length).countP (fun i =>
        updateLabel s' (c[i.val % c.length]'(Nat.mod_lt _ hpos))
          (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) = posArcCount (updateLabel s') c :=
      (posArcCount_eq_countP_of_eq _ fun ⟨i, hi⟩ => by
        simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hi]).symm
    rw [hcnt_eq] at h
    -- `(a + m) % (k - 1) = a` with `a < k - 1` implies `(k - 1) ∣ m`
    have ha_lt : (P' (c[0]'hpos)).val < k - 1 := (P' _).isLt
    have hm_zero : posArcCount (updateLabel s') c % (k - 1) = 0 := by
      have h1 : ((P' (c[0]'hpos)).val + posArcCount (updateLabel s') c % (k - 1)) % (k - 1) =
          (P' (c[0]'hpos)).val := by rw [Nat.add_mod_mod]; exact h.symm
      have h2 : posArcCount (updateLabel s') c % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
      by_cases hsum : (P' (c[0]'hpos)).val + posArcCount (updateLabel s') c % (k - 1) < k - 1
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    exact Nat.dvd_of_mod_eq_zero hm_zero
  exact ⟨s', hs'_seq, (prop_klab D hSC hNT s' (by omega)).mpr hs'_klab⟩

/-! ### Sharpness witness for `k = 2`: Figure `figure:BLCEnoSLCE` -/

/-- The 5-vertex digraph of Figure `figure:BLCEnoSLCE` (`fig/BLCEnoSLCE.tex`): vertices `0..4`
(corresponding to `1..5` in the paper) with arcs `0→1→2→3→0`, `0→4→1`, and `2→4→3`. -/
@[expose] def digraphBLCEnoSLCE : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

instance : DecidableRel digraphBLCEnoSLCE.Adj := fun u v => by
  unfold digraphBLCEnoSLCE; infer_instance

/-- **Figure `figure:BLCEnoSLCE` (`main.tex:1117`)**: `digraphBLCEnoSLCE` is strongly connected and
non-trivial, admits a `2-BLCE` solution, yet admits neither a `2-SLCE` nor a `2-PLCE` solution. -/
theorem example_BLCEnoSLCE :
    IsStronglyConnected digraphBLCEnoSLCE ∧
    IsNonTrivial digraphBLCEnoSLCE ∧
    (∃ s : BlockSchedule (Fin 5),
      (limitCycleSet (applySchedule (conjunctiveFun digraphBLCEnoSLCE) s) 2).Nonempty) ∧
    (∀ s : BlockSchedule (Fin 5), s.IsSequential →
      limitCycleSet (applySchedule (conjunctiveFun digraphBLCEnoSLCE) s) 2 = ∅) ∧
    limitCycleSet (conjunctiveFun digraphBLCEnoSLCE) 2 = ∅ := by
  have hSC : IsStronglyConnected digraphBLCEnoSLCE := by
    have h01 : digraphBLCEnoSLCE.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : digraphBLCEnoSLCE.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h23 : digraphBLCEnoSLCE.Adj 2 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h30 : digraphBLCEnoSLCE.Adj 3 0 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h04 : digraphBLCEnoSLCE.Adj 0 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have h41 : digraphBLCEnoSLCE.Adj 4 1 :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    have hr0 : ∀ v : Fin 5, Relation.ReflTransGen digraphBLCEnoSLCE.Adj 0 v := by
      intro v; fin_cases v
      · exact .refl
      · exact .single h01
      · exact (Relation.ReflTransGen.single h01).tail h12
      · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
      · exact .single h04
    have h0r : ∀ u : Fin 5, Relation.ReflTransGen digraphBLCEnoSLCE.Adj u 0 := by
      intro u; fin_cases u
      · exact .refl
      · exact ((Relation.ReflTransGen.single h12).tail h23).tail h30
      · exact (Relation.ReflTransGen.single h23).tail h30
      · exact .single h30
      · exact (((Relation.ReflTransGen.single h41).tail h12).tail h23).tail h30
    exact fun u v => (h0r u).trans (hr0 v)
  have hNT : IsNonTrivial digraphBLCEnoSLCE := ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  -- Witness `2-BLCE` via blocks `B_0 = {0, 1, 2, 3}`, `B_1 = {4}`:
  let s₀ : BlockSchedule (Fin 5) :=
    { numBlocks := 2
      block := fun u => if u = 4 then 1 else 0
      surjective := fun i => by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨4, by decide⟩ }
  have hBLCE :
      (limitCycleSet (applySchedule (conjunctiveFun digraphBLCEnoSLCE) s₀) 2).Nonempty := by
    rw [prop_klab digraphBLCEnoSLCE hSC hNT s₀ (by omega)]
    -- Along `0→1→2→3→0` (all `⊕`), `P` alternates `0, 1, 0, 1`; `0→4`, `2→4` are `⊖` (`P 4 = 0`);
    -- `4→1`, `4→3` are `⊕` (`P 1 = P 3 = 1`).
    let P : Fin 5 → Fin 2 := fun u => if u = 1 ∨ u = 3 then 1 else 0
    have hP_arc : ∀ u v : Fin 5, digraphBLCEnoSLCE.Adj u v →
        (P v).val = ((P u).val + if updateLabel s₀ u v then 1 else 0) % 2 := by
      decide
    intro c ⟨hc, _⟩
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
    have htele : ∀ t ≤ c.length,
        (P (c[t % c.length]'(Nat.mod_lt _ hpos))).val =
          ((P (c[0]'hpos)).val + (List.finRange t).countP (fun i =>
            updateLabel s₀ (c[i.val % c.length]'(Nat.mod_lt _ hpos))
              (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos)))) % 2 := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.zero_mod, List.finRange_zero, List.countP_nil, Nat.add_zero]
        exact (Nat.mod_eq_of_lt (P _).isLt).symm
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        let j : Fin c.length := ⟨t % c.length, Nat.mod_lt _ hpos⟩
        have hadj := hc.2 j
        have hmod : (j.val + 1) % c.length = (t + 1) % c.length := by simp [j, Nat.mod_add_mod]
        have hadj' : digraphBLCEnoSLCE.Adj (c[t % c.length]'(Nat.mod_lt _ hpos))
            (c[(t + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
          simp only [Fin.getElem_fin] at hadj
          exact (congrArg (digraphBLCEnoSLCE.Adj _) (getElem_eq hmod)).mp hadj
        rw [hP_arc _ _ hadj', hprev, Nat.mod_add_mod]
        have hfr : List.finRange (t + 1) =
            (List.finRange t).map (fun i => ⟨i.val, by omega⟩) ++ [⟨t, Nat.lt_succ_self t⟩] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_finRange] at hi1
            rw [List.getElem_finRange]
            by_cases hit : i < t
            · rw [List.getElem_append_left (by simp [hit]), List.getElem_map,
                List.getElem_finRange]; rfl
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_finRange, show i - t = 0 by omega,
                List.getElem_singleton]
              apply Fin.ext; dsimp; omega
        rw [hfr, List.countP_append, List.countP_map, List.countP_singleton]
        congr 1
        have hcomp : (List.finRange t).countP ((fun i : Fin (t + 1) =>
            updateLabel s₀ (c[i.val % c.length]'(Nat.mod_lt _ hpos))
              (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) ∘ fun i => ⟨i.val, by omega⟩) =
            (List.finRange t).countP (fun i =>
              updateLabel s₀ (c[i.val % c.length]'(Nat.mod_lt _ hpos))
                (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) := rfl
        rw [hcomp]
        cases updateLabel s₀ _ _ <;> simp [Nat.add_assoc]
    have h := htele c.length le_rfl
    simp only [Nat.mod_self] at h
    have hcnt_eq : (List.finRange c.length).countP (fun i =>
        updateLabel s₀ (c[i.val % c.length]'(Nat.mod_lt _ hpos))
          (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) = posArcCount (updateLabel s₀) c :=
      (posArcCount_eq_countP_of_eq _ fun ⟨i, hi⟩ => by
        simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hi]).symm
    rw [hcnt_eq] at h
    have ha_lt : (P (c[0]'hpos)).val < 2 := (P _).isLt
    exact Nat.dvd_of_mod_eq_zero (by omega)
  -- Disprove `2-SLCE`: any sequential schedule on `Fin 5` is a permutation `Equiv.Perm (Fin 5)`.
  have hnoSLCE : ∀ s : BlockSchedule (Fin 5), s.IsSequential →
      limitCycleSet (applySchedule (conjunctiveFun digraphBLCEnoSLCE) s) 2 = ∅ := by
    intro s hseq
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hklab := (prop_klab digraphBLCEnoSLCE hSC hNT s (by omega)).mp ⟨x, hx⟩
    have hcard : s.numBlocks = 5 := by
      have hbij : Function.Bijective s.block := ⟨hseq, s.surjective⟩
      have := Fintype.card_eq.mpr ⟨Equiv.ofBijective s.block hbij⟩
      simpa using this.symm
    let π : Fin 5 → Fin 5 := fun u => ⟨(s.block u).val, by omega⟩
    have hπ_inj : Function.Injective π := fun u v h =>
      hseq (Fin.ext (by simpa [π] using congrArg Fin.val h))
    let c1 : List (Fin 5) := [0, 1, 2, 3]
    let c2 : List (Fin 5) := [0, 4, 1, 2, 3]
    let c3 : List (Fin 5) := [0, 1, 2, 4, 3]
    let c4 : List (Fin 5) := [0, 4, 3]
    let c5 : List (Fin 5) := [2, 4, 1]
    have hc1 : IsCycle digraphBLCEnoSLCE c1 :=
      ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, by decide⟩
    have hc2 : IsCycle digraphBLCEnoSLCE c2 :=
      ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, by decide⟩
    have hc3 : IsCycle digraphBLCEnoSLCE c3 :=
      ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, by decide⟩
    have hc4 : IsCycle digraphBLCEnoSLCE c4 :=
      ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, by decide⟩
    have hc5 : IsCycle digraphBLCEnoSLCE c5 :=
      ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, by decide⟩
    have h1 := hklab c1 hc1
    have h2 := hklab c2 hc2
    have h3 := hklab c3 hc3
    have h4 := hklab c4 hc4
    have h5 := hklab c5 hc5
    have hstep_cnt : ∀ (u v : Fin 5), updateLabel s u v = decide ((π v).val ≤ (π u).val) :=
      fun _ _ => rfl
    have hne : ∀ u v : Fin 5, u ≠ v → (π u).val ≠ (π v).val := fun u v huv h =>
      huv (hπ_inj (Fin.ext h))
    have hcnt3 : ∀ a b c : Fin 5,
        posArcCount (updateLabel s) [a, b, c] =
          (if (π b).val ≤ (π a).val then 1 else 0) +
          (if (π c).val ≤ (π b).val then 1 else 0) +
          (if (π a).val ≤ (π c).val then 1 else 0) := by
      intro a b c
      rw [posArcCount_triple, hstep_cnt, hstep_cnt, hstep_cnt]
      simp only [decide_eq_true_eq]
    have hcnt4 : ∀ a b c d : Fin 5,
        posArcCount (updateLabel s) [a, b, c, d] =
          (if (π b).val ≤ (π a).val then 1 else 0) +
          (if (π c).val ≤ (π b).val then 1 else 0) +
          (if (π d).val ≤ (π c).val then 1 else 0) +
          (if (π a).val ≤ (π d).val then 1 else 0) := by
      intro a b c d
      rw [posArcCount_quad, hstep_cnt, hstep_cnt, hstep_cnt, hstep_cnt]
      simp only [decide_eq_true_eq]
    have hcnt5 : ∀ a b c d e : Fin 5,
        posArcCount (updateLabel s) [a, b, c, d, e] =
          (if (π b).val ≤ (π a).val then 1 else 0) +
          (if (π c).val ≤ (π b).val then 1 else 0) +
          (if (π d).val ≤ (π c).val then 1 else 0) +
          (if (π e).val ≤ (π d).val then 1 else 0) +
          (if (π a).val ≤ (π e).val then 1 else 0) := by
      intro a b c d e
      rw [posArcCount_five, hstep_cnt, hstep_cnt, hstep_cnt, hstep_cnt, hstep_cnt]
      simp only [decide_eq_true_eq]
    rw [hcnt4] at h1
    rw [hcnt5] at h2 h3
    rw [hcnt3] at h4 h5
    have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide)
    have h03 := hne 0 3 (by decide); have h04 := hne 0 4 (by decide)
    have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide)
    have h14 := hne 1 4 (by decide); have h23 := hne 2 3 (by decide)
    have h24 := hne 2 4 (by decide); have h34 := hne 3 4 (by decide)
    split_ifs at h1 h2 h3 h4 h5 <;> omega
  -- Disprove `2-PLCE`: `[0, 4, 3]` is a 3-cycle in `digraphBLCEnoSLCE`!
  have hnoPLCE : limitCycleSet (conjunctiveFun digraphBLCEnoSLCE) 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2dvd : 2 ∣ cyclicity digraphBLCEnoSLCE Set.univ :=
      (lemma_plce digraphBLCEnoSLCE hSC hNT (by omega)).mp ⟨x, hx⟩
    have hc4 : IsCycleIn digraphBLCEnoSLCE Set.univ [0, 4, 3] :=
      ⟨⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, by decide⟩, fun _ _ => trivial⟩
    have hd3 : cyclicity digraphBLCEnoSLCE Set.univ ∣ 3 :=
      (cyclicity_spec ⟨[0, 4, 3], hc4⟩).2.1 [0, 4, 3] hc4
    have := Nat.dvd_trans h2dvd hd3
    omega
  exact ⟨hSC, hNT, ⟨s₀, hBLCE⟩, hnoSLCE, hnoPLCE⟩

/-! ### Lemma `lem:perm` and its first-block corollary -/

/-- General cyclic-conjugation bijection on limit-cycle sets: for any `g, h : α → α` and `k ≥ 1`,
`Φ_k(g ∘ h)` and `Φ_k(h ∘ g)` are in bijection (via `h`), hence have equal cardinality. -/
theorem limitCycleSet_comp_equiv {α : Type*} (g h : α → α) (k : ℕ) :
    Nonempty (↥(limitCycleSet (g ∘ h) k) ≃ ↥(limitCycleSet (h ∘ g) k)) := by
  have hiter_h : ∀ (t : ℕ) (x : α), (h ∘ g)^[t] (h x) = h ((g ∘ h)^[t] x) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  have hiter_g : ∀ (t : ℕ) (y : α), (g ∘ h)^[t] (g y) = g ((h ∘ g)^[t] y) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  have hmap_h : ∀ {x : α}, x ∈ limitCycleSet (g ∘ h) k → h x ∈ limitCycleSet (h ∘ g) k := by
    intro x hx
    obtain ⟨hk, hfk, hmin⟩ := mem_limitCycleSet_iff.mp hx
    refine mem_limitCycleSet_iff.mpr ⟨hk, ?_, fun r hr hrl hfr => ?_⟩
    · rw [hiter_h, hfk]
    · apply hmin r hr hrl
      have h1 : g ((h ∘ g)^[r] (h x)) = g (h x) := congrArg g hfr
      rw [← hiter_g] at h1
      have h2 : (g ∘ h)^[r + 1] x = (g ∘ h) x := by
        simpa [Function.iterate_succ_apply] using h1
      -- Wait: `x = (g ∘ h)^[k] x`, so apply `(g ∘ h)^[k - 1]` to `h2`!
      have h3 := congrArg ((g ∘ h)^[k - 1]) h2
      rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply (g ∘ h) (k - 1) x,
        show k - 1 + (r + 1) = r + k by omega,
        show (k - 1).succ = k by omega,
        Function.iterate_add_apply, hfk] at h3
      exact h3
  have hmap_g : ∀ {y : α}, y ∈ limitCycleSet (h ∘ g) k → g y ∈ limitCycleSet (g ∘ h) k := by
    intro y hy
    obtain ⟨hk, hfk, hmin⟩ := mem_limitCycleSet_iff.mp hy
    refine mem_limitCycleSet_iff.mpr ⟨hk, ?_, fun r hr hrl hfr => ?_⟩
    · rw [hiter_g, hfk]
    · apply hmin r hr hrl
      have h1 : h ((g ∘ h)^[r] (g y)) = h (g y) := congrArg h hfr
      rw [← hiter_h] at h1
      have h2 : (h ∘ g)^[r + 1] y = (h ∘ g) y := by
        simpa [Function.iterate_succ_apply] using h1
      have h3 := congrArg ((h ∘ g)^[k - 1]) h2
      rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply (h ∘ g) (k - 1) y,
        show k - 1 + (r + 1) = r + k by omega,
        show (k - 1).succ = k by omega,
        Function.iterate_add_apply, hfk] at h3
      exact h3
  -- `h` maps `Φ_k(g ∘ h)` to `Φ_k(h ∘ g)`, with two-sided inverse `g ∘ (h ∘ g)^[k - 1]`.
  refine ⟨{
    toFun := fun x => ⟨h x.1, hmap_h x.2⟩
    invFun := fun y => ⟨g ((h ∘ g)^[k - 1] y.1), by
      have hy := y.2
      obtain ⟨hk, hfk, _⟩ := mem_limitCycleSet_iff.mp hy
      have hper : (h ∘ g)^[k - 1] y.1 ∈ limitCycleSet (h ∘ g) k := by
        obtain ⟨-, -, hmin⟩ := mem_limitCycleSet_iff.mp hy
        refine mem_limitCycleSet_iff.mpr ⟨hk, ?_, fun r hr hrl hfr => ?_⟩
        · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfk]
        · apply hmin r hr hrl
          have h1 := congrArg (h ∘ g) hfr
          rw [← Function.iterate_succ_apply' (h ∘ g), ← Function.iterate_succ_apply' (h ∘ g),
            show (k - 1).succ = k by omega, hfk,
            show r.succ = r + 1 by rfl, ← Function.iterate_add_apply,
            show r + 1 + (k - 1) = r + k by omega,
            Function.iterate_add_apply, hfk] at h1
          exact h1
      exact hmap_g hper⟩
    left_inv := fun ⟨x, hx⟩ => by
      apply Subtype.ext
      obtain ⟨hk, hfk, _⟩ := mem_limitCycleSet_iff.mp hx
      dsimp only
      rw [hiter_h]
      have : g (h ((g ∘ h)^[k - 1] x)) = (g ∘ h)^[k] x := by
        change (g ∘ h) ((g ∘ h)^[k - 1] x) = (g ∘ h)^[k] x
        rw [← Function.iterate_succ_apply' (g ∘ h) (k - 1), show (k - 1).succ = k by omega]
      rw [this, hfk]
    right_inv := fun ⟨y, hy⟩ => by
      apply Subtype.ext
      obtain ⟨hk, hfk, _⟩ := mem_limitCycleSet_iff.mp hy
      dsimp only
      have : h (g ((h ∘ g)^[k - 1] y)) = (h ∘ g)^[k] y := by
        change (h ∘ g) ((h ∘ g)^[k - 1] y) = (h ∘ g)^[k] y
        rw [← Function.iterate_succ_apply' (h ∘ g) (k - 1), show (k - 1).succ = k by omega]
      rw [this, hfk]
  }⟩

private theorem applySchedule_eq_applyBlocksUpTo {V : Type*} (f : (V → Bool) → (V → Bool))
    (s : BlockSchedule V) (x : V → Bool) :
    applySchedule f s x = applyBlocksUpTo f s s.numBlocks x := by
  suffices ∀ m (v : V), (s.block v).val < m →
      applySchedule f s x v = applyBlocksUpTo f s s.numBlocks x v by
    funext v; exact this s.numBlocks v (s.block v).isLt
  intro m
  induction m with
  | zero => intro v hv; omega
  | succ m ih =>
    intro v hv
    have hvlt : (s.block v).val < s.numBlocks := (s.block v).isLt
    rw [applySchedule_apply, applyBlocksUpTo_of_lt f s (Nat.succ_le_of_lt hvlt) x
      (Nat.lt_succ_self _), applyBlocksUpTo_succ_of_lt f s hvlt x]
    rw [blockStep_apply_of_mem _ _ _ (by simp only [Set.mem_ofPred_eq, Fin.eta])]
    congr 1
    funext w
    split_ifs with hlt
    · rw [ih w (by exact lt_of_lt_of_le hlt (Nat.le_of_lt_succ hv)),
        applyBlocksUpTo_of_lt f s (le_of_lt hvlt) x hlt]
    · exact (applyBlocksUpTo_of_le f s x (Nat.le_of_not_lt hlt)).symm

/-- Helper: `applySchedule f (s.rotateLast hp)` decomposes as `g ∘ h` where `applySchedule f s`
is `h ∘ g`, with `h = blockStep f B_{p-1}` and `g = applyBlocksUpTo f s (p - 1)`. -/
theorem applySchedule_rotateLast_eq_comp {V : Type*} (f : (V → Bool) → (V → Bool))
    (s : BlockSchedule V) (hp : 0 < s.numBlocks) :
    let h := blockStep f {v | s.block v = ⟨s.numBlocks - 1, Nat.sub_lt hp Nat.one_pos⟩}
    let g := applyBlocksUpTo f s (s.numBlocks - 1)
    applySchedule f s = h ∘ g ∧ applySchedule f (s.rotateLast hp) = g ∘ h := by
  intro h g
  constructor
  · funext x
    rw [applySchedule_eq_applyBlocksUpTo]
    have hstep := applyBlocksUpTo_succ_of_lt f s (Nat.sub_lt hp Nat.one_pos) x
    rw [Nat.sub_add_cancel hp] at hstep
    exact hstep
  · -- Prove by induction on `m ≤ s.numBlocks - 1` that
    -- `applyBlocksUpTo f (s.rotateLast hp) (m + 1) x = applyBlocksUpTo f s m (h x)`
    have hshift : ∀ m ≤ s.numBlocks - 1, ∀ x : V → Bool,
        applyBlocksUpTo f (s.rotateLast hp) (m + 1) x = applyBlocksUpTo f s m (h x) := by
      intro m
      induction m with
      | zero =>
        intro _ x
        rw [applyBlocksUpTo_succ_of_lt f (s.rotateLast hp) hp, applyBlocksUpTo_zero,
          applyBlocksUpTo_zero]
        have hset : {v : V | (s.rotateLast hp).block v = ⟨0, hp⟩} =
            {v : V | s.block v = ⟨s.numBlocks - 1, Nat.sub_lt hp Nat.one_pos⟩} := by
          ext v
          simp only [Set.mem_ofPred_eq, Fin.ext_iff, BlockSchedule.rotateLast_block_val]
          constructor
          · intro hv
            have hlt := (s.block v).isLt
            by_cases h1 : (s.block v).val + 1 = s.numBlocks
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          · intro hv
            rw [hv, Nat.sub_add_cancel hp, Nat.mod_self]
        exact blockStep_congr_set f hset _
      | succ m ih =>
        intro hm x
        have hm1 : m + 1 < (s.rotateLast hp).numBlocks := by
          rw [BlockSchedule.rotateLast_numBlocks]; omega
        have hm_s : m < s.numBlocks := by omega
        rw [applyBlocksUpTo_succ_of_lt f (s.rotateLast hp) hm1,
            applyBlocksUpTo_succ_of_lt f s hm_s, ih (by omega) x]
        have hset : {v : V | (s.rotateLast hp).block v = ⟨m + 1, hm1⟩} =
            {v : V | s.block v = ⟨m, hm_s⟩} := by
          ext v
          simp only [Set.mem_ofPred_eq, Fin.ext_iff, BlockSchedule.rotateLast_block_val]
          constructor
          · intro hv
            have hlt := (s.block v).isLt
            by_cases h1 : (s.block v).val + 1 = s.numBlocks
            · rw [h1, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          · intro hv
            rw [hv, Nat.mod_eq_of_lt (by omega)]
        exact blockStep_congr_set f hset _
    funext x
    have hEq := hshift (s.numBlocks - 1) le_rfl x
    have hnum : (s.rotateLast hp).numBlocks = (s.numBlocks - 1) + 1 := by
      rw [BlockSchedule.rotateLast_numBlocks]; omega
    rw [applySchedule_eq_applyBlocksUpTo]
    exact (congrArg (fun m => applyBlocksUpTo f (s.rotateLast hp) m x) hnum).trans hEq

/-- **Lemma (`lem:perm`, Macauley–Mortveit 2009 Theorem 3.3)**: cyclically rotating the last block
of a block-sequential schedule to the first position preserves the exact cardinality of `Φ_k(f^s)`
for every `k ≥ 1`. -/
theorem lemma_perm {V : Type*} (f : (V → Bool) → (V → Bool))
    (s : BlockSchedule V) (hp : 0 < s.numBlocks) (k : ℕ) :
    Nat.card ↥(limitCycleSet (applySchedule f s) k) =
      Nat.card ↥(limitCycleSet (applySchedule f (s.rotateLast hp)) k) := by
  obtain ⟨h1, h2⟩ := applySchedule_rotateLast_eq_comp f s hp
  rw [h1, h2]
  obtain ⟨e⟩ := limitCycleSet_comp_equiv
    (applyBlocksUpTo f s (s.numBlocks - 1))
    (blockStep f {v | s.block v = ⟨s.numBlocks - 1, Nat.sub_lt hp Nat.one_pos⟩}) k
  exact Nat.card_congr e.symm

/-- **Corollary (`main.tex:1176`)**: if `Φ_k(f^s) ≠ ∅` for a block-sequential (resp. sequential)
update schedule `s`, then for every block index `b` of `s`, there exists a block-sequential
(resp. sequential) schedule `s'` with `Φ_k(f^{s'}) ≠ ∅` whose first block is `s⁻¹(b)`. -/
theorem cor_perm_first_block {V : Type*} (f : (V → Bool) → (V → Bool))
    (s : BlockSchedule V) {k : ℕ}
    (hs : (limitCycleSet (applySchedule f s) k).Nonempty) (b : Fin s.numBlocks) :
    ∃ s' : BlockSchedule V,
      (s.IsSequential → s'.IsSequential) ∧
      (∀ u : V, s'.block u = ⟨0, by
        have hpos : 0 < s'.numBlocks := by
          obtain ⟨v, _⟩ := s.surjective b
          exact Fin.pos (s'.block v)
        exact hpos⟩ ↔ s.block u = b) ∧
      (limitCycleSet (applySchedule f s') k).Nonempty := by
  have hp : 0 < s.numBlocks := Fin.pos b
  -- Rotating `r := s.numBlocks - b.val` times moves block `b` to block `0`.
  have hrot : ∀ r : ℕ, ∃ s' : BlockSchedule V,
      s'.numBlocks = s.numBlocks ∧
      (∀ u : V, (s'.block u).val = ((s.block u).val + r) % s.numBlocks) ∧
      (s.IsSequential → s'.IsSequential) ∧
      (limitCycleSet (applySchedule f s') k).Nonempty := by
    intro r
    induction r with
    | zero =>
      refine ⟨s, rfl, fun u => by simp [Nat.mod_eq_of_lt (s.block u).isLt], id, hs⟩
    | succ r ih =>
      obtain ⟨s₁, hnum, hblk, hseq, hne⟩ := ih
      have hp₁ : 0 < s₁.numBlocks := hnum ▸ hp
      let s₂ := s₁.rotateLast hp₁
      refine ⟨s₂, (BlockSchedule.rotateLast_numBlocks s₁ hp₁).trans hnum, fun u => ?_,
        fun h => BlockSchedule.rotateLast_isSequential hp₁ (hseq h), ?_⟩
      · rw [BlockSchedule.rotateLast_block_val, hblk u, hnum, Nat.mod_add_mod, Nat.add_assoc]
      · obtain ⟨h1, h2⟩ := applySchedule_rotateLast_eq_comp f s₁ hp₁
        obtain ⟨e⟩ := limitCycleSet_comp_equiv
          (applyBlocksUpTo f s₁ (s₁.numBlocks - 1))
          (blockStep f {v | s₁.block v = ⟨s₁.numBlocks - 1, Nat.sub_lt hp₁ Nat.one_pos⟩}) k
        obtain ⟨x, hx⟩ := hne
        rw [h1] at hx
        exact ⟨(e.symm ⟨x, hx⟩).1, h2.symm ▸ (e.symm ⟨x, hx⟩).2⟩
  obtain ⟨s', hnum, hblk, hseq, hne⟩ := hrot (s.numBlocks - b.val)
  refine ⟨s', hseq, fun u => ?_, hne⟩
  have hlt_b : b.val < s.numBlocks := b.isLt
  have hlt_u : (s.block u).val < s.numBlocks := (s.block u).isLt
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [hblk u] at hv
    apply Fin.ext
    by_cases hle : (s.block u).val < b.val
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have : (s.block u).val + (s.numBlocks - b.val) =
          ((s.block u).val - b.val) + s.numBlocks := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  · intro h
    apply Fin.ext
    simp only [hblk u, h, Nat.add_sub_cancel' (le_of_lt hlt_b), Nat.mod_self]

end Papers.arxiv_2203_11361
