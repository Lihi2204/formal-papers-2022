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


public import Papers.arxiv_2203_11361.PLCEConstruction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-!
# NP-Completeness of PLCE (`thm:SLCE-NP`)

Correctness of the polynomial-time many-one reduction `plceReduction` from `ExactThreeSAT` to
`PLCE`, proving Theorem `thm:SLCE-NP` of `arXiv:2203.11361`.

## Main results

* `Papers.arxiv_2203_11361.mem_PLCE_plceReduction_iff`: `plceReduction φ ∈ PLCE ↔
  φ ∈ ExactThreeSAT`.
* `Papers.arxiv_2203_11361.thm_PLCE_NPComplete`: Theorem `thm:SLCE-NP` (`PLCE` is NP-complete).
-/

public section

namespace Papers.arxiv_2203_11361

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private theorem getElem_eq {α : Type*} {l : List α} {i j : ℕ} {hi : i < l.length}
    {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

theorem mem_PLCE_plceReduction_iff (φ : CNF ℕ) :
    plceReduction φ ∈ PLCE ↔ φ ∈ ExactThreeSAT := by
  by_cases hvalid : ∀ c ∈ φ, c.length = 3
  · by_cases hempty : φ.length = 0
    · have hnil : φ = [] := List.eq_nil_of_length_eq_zero hempty
      rw [plceReduction_of_empty hvalid hempty]
      exact ⟨fun _ => ⟨hvalid, fun _ => true, by simp [hnil, CNF.eval]⟩, fun _ => plceYesInst_mem⟩
    · rw [plceReduction_of_valid_nonempty hvalid hempty]
      dsimp only
      set ψ := CNF.compact φ
      set n := φ.vars.length
      set m := φ.length
      set ps := firstNPrimes (n + m)
      let G : DigraphInstance :=
        { n := plceTotalVerts n m ps
          adj := fun u v => plceAdj n ψ ps u.val v.val }
      set k := listProd ps
      have hψ_len : ψ.length = m := CNF.length_compact φ
      have hψ_cl3 : ∀ c ∈ ψ, c.length = 3 := by
        intro c hc
        have hmap := CNF.map_length_compact φ
        have hmem : c.length ∈ ψ.map List.length := List.mem_map_of_mem hc
        rw [hmap] at hmem
        obtain ⟨c₀, hc₀, hlen⟩ := List.mem_map.mp hmem
        exact hlen.symm.trans (hvalid c₀ hc₀)
      have hψ_var_lt : ∀ j < m, ∀ ℓ < 3, ((ψ.getD j []).getD ℓ (0, true)).1 < n := by
        intro j hj ℓ hℓ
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
      obtain ⟨hps_len, hps_prime, hps_nd⟩ := firstNPrimes_spec (n + m)
      change ps.length = n + m at hps_len
      change ∀ i < n + m, Nat.Prime (ps.getD i 2) at hps_prime
      change ps.Nodup at hps_nd
      have hps_pos : ∀ r < n + m, 0 < ps.getD r 2 := fun r hr => (hps_prime r hr).pos
      have hps_all_prime : ∀ p ∈ ps, Nat.Prime p := by
        intro p hp
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
        rw [hps_len] at hr
        simpa [List.getD_eq_getElem, hps_len, hr] using hps_prime r hr
      have hk_ge2 : 2 ≤ k := by
        have hp0 : Nat.Prime (ps.getD 0 2) := hps_prime 0 (by omega)
        have hmem0 : ps.getD 0 2 ∈ ps := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hdvd : ps.getD 0 2 ∣ k :=
          (listProd_primes_dvd_iff hps_nd hps_all_prime k).mp dvd_rfl _ hmem0
        have hk_pos : 0 < k := by
          dsimp only [k]
          rw [listProd_eq_prod]
          exact List.prod_pos fun p hp => (hps_all_prime p hp).pos
        exact hp0.two_le.trans (Nat.le_of_dvd hk_pos hdvd)
      obtain ⟨hvar_step, hcl_step, hvar_le, hcl_bounds, hvar_disj, hcl_disj⟩ :=
        plce_intervals (n := n) (m := m) (ps := ps)
      have hmem_Exact : φ ∈ ExactThreeSAT ↔ ψ.Satisfiable :=
        ⟨fun h => (CNF.satisfiable_compact φ).mpr h.2,
         fun h => ⟨hvalid, (CNF.satisfiable_compact φ).mp h⟩⟩
      rw [hmem_Exact]
      constructor
      · -- Backward: `(G, k) ∈ PLCE → ψ.Satisfiable`
        rintro ⟨-, x, hx⟩
        let D := toDigraph G
        have hper : x ∈ periodicSet (conjunctiveFun D) := mem_periodicSet_of_mem_limitCycleSet hx
        have hloc := lemma_local_period D hx
        -- Characterize the SCC of each cycle vertex
        have hvar_scc : ∀ i < n, ∀ b : Bool,
            let H : Set (Fin G.n) :=
              {v | varStart ps i b ≤ v.val ∧ v.val < varStart ps i b + ps.getD i 2}
            IsNonTrivialSCC D H ∧ cyclicity D H = ps.getD i 2 := by
          intro i hi b H
          have hLpos : 0 < ps.getD i 2 := hps_pos i (by omega)
          have hLge2 : 2 ≤ ps.getD i 2 := (hps_prime i (by omega)).two_le
          have hs_lt : varStart ps i b < G.n := by
            have := hvar_le i hi b
            have := (hcl_bounds 0 hm_pos 0 (by omega)).1
            have := (hcl_bounds 0 hm_pos 0 (by omega)).2
            change varStart ps i b < plceTotalVerts n m ps; omega
          have hcycle_edge : ∀ (t : ℕ) (ht : t < ps.getD i 2),
              D.Adj ⟨varStart ps i b + t, by
                have := hvar_le i hi b
                have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                change _ < plceTotalVerts n m ps; omega⟩
                ⟨varStart ps i b + (t + 1) % ps.getD i 2, by
                  have := hvar_le i hi b
                  have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                  have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                  have := Nat.mod_lt (t + 1) hLpos
                  change _ < plceTotalVerts n m ps; omega⟩ := by
            intro t ht
            change plceAdj n ψ ps _ _ = true
            rw [plceAdj_eq_true_iff]
            left; refine ⟨i, hi, ?_⟩
            cases b
            · right; exact (cycleArc_eq_true_iff hLpos).mpr ⟨t, ht, rfl, rfl⟩
            · left; exact (cycleArc_eq_true_iff hLpos).mpr ⟨t, ht, rfl, rfl⟩
          -- No edge enters `H` from outside `H`!
          have hno_in : ∀ u v : Fin G.n, v ∈ H → D.Adj u v → u ∈ H := by
            intro u v hv huv
            obtain ⟨hv1, hv2⟩ := hv
            change varStart ps i b ≤ u.val ∧ u.val < varStart ps i b + ps.getD i 2
            change plceAdj n ψ ps u.val v.val = true at huv
            rw [plceAdj_eq_true_iff] at huv
            rcases huv with ⟨i', hi', hca⟩ | ⟨j, hj, ℓ, hℓ, hca⟩
            · rcases hca with hct | hcf
              · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hct
                have hmod := Nat.mod_lt (t + 1) (hps_pos i' (by omega))
                by_cases heq : (i', true) = (i, b)
                · cases heq; omega
                · rcases hvar_disj i' hi' true i hi b heq with hd | hd <;> omega
              · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hcf
                have hmod := Nat.mod_lt (t + 1) (hps_pos i' (by omega))
                by_cases heq : (i', false) = (i, b)
                · cases heq; omega
                · rcases hvar_disj i' hi' false i hi b heq with hd | hd <;> omega
            · rw [hψ_len] at hj
              have hclb := hcl_bounds j hj ℓ hℓ
              have hvl := hvar_le i hi b
              rcases hca with hc | hcr
              · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                (cycleArc_eq_true_iff (hps_pos (n + j) (by omega))).mp hc
                have hmod := Nat.mod_lt (t + 1) (hps_pos (n + j) (by omega))
                omega
              · simp only [Bool.and_eq_true, beq_iff_eq] at hcr
                omega
          -- Every two vertices in `H` reach each other in `H`, and every vertex has a positive
          -- closed walk
          have hreach_in : ∀ (t₁ : ℕ) (ht₁ : t₁ < ps.getD i 2) (t₂ : ℕ) (ht₂ : t₂ < ps.getD i 2),
              Relation.TransGen D.Adj
                ⟨varStart ps i b + t₁, by
                  have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                  have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                  change _ < plceTotalVerts n m ps; omega⟩
                ⟨varStart ps i b + t₂, by
                  have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                  have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                  change _ < plceTotalVerts n m ps; omega⟩ := by
            intro t₁ ht₁ t₂ ht₂
            -- Take `(t₂ + L - t₁) % L` steps (or `L` steps if equal)
            have hstep_walk : ∀ (r : ℕ), 0 < r →
                Relation.TransGen D.Adj
                  ⟨varStart ps i b + t₁, by
                    have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                    have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                    change _ < plceTotalVerts n m ps; omega⟩
                  ⟨varStart ps i b + (t₁ + r) % ps.getD i 2, by
                    have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                    have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                    have := Nat.mod_lt (t₁ + r) hLpos
                    change _ < plceTotalVerts n m ps; omega⟩ := by
              intro r hr
              induction r with
              | zero => omega
              | succ r ih =>
                rcases Nat.eq_zero_or_pos r with rfl | hrpos
                · exact .single (by simpa using hcycle_edge t₁ ht₁)
                · have hprev := ih hrpos
                  have hnext := hcycle_edge ((t₁ + r) % ps.getD i 2) (Nat.mod_lt _ hLpos)
                  have hmod : ((t₁ + r) % ps.getD i 2 + 1) % ps.getD i 2 =
                      (t₁ + (r + 1)) % ps.getD i 2 := by
                    simp only [Nat.mod_add_mod, Nat.add_assoc]
                  have hfin : (⟨varStart ps i b + ((t₁ + r) % ps.getD i 2 + 1) % ps.getD i 2,
                      by have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                         have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                         have := Nat.mod_lt ((t₁ + r) % ps.getD i 2 + 1) hLpos
                         change _ < plceTotalVerts n m ps; omega⟩ : Fin G.n) =
                      ⟨varStart ps i b + (t₁ + (r + 1)) % ps.getD i 2,
                      by have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                         have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                         have := Nat.mod_lt (t₁ + (r + 1)) hLpos
                         change _ < plceTotalVerts n m ps; omega⟩ :=
                    Fin.ext (by dsimp only; rw [hmod])
                  exact hprev.tail (hfin ▸ hnext)
            let r := if t₁ < t₂ then t₂ - t₁ else ps.getD i 2 + t₂ - t₁
            have hrpos : 0 < r := by dsimp only [r]; split_ifs <;> omega
            have hrmod : (t₁ + r) % ps.getD i 2 = t₂ := by
              dsimp only [r]; split_ifs with hlt
              · rw [show t₁ + (t₂ - t₁) = t₂ by omega, Nat.mod_eq_of_lt ht₂]
              · rw [show t₁ + (ps.getD i 2 + t₂ - t₁) = t₂ + ps.getD i 2 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt ht₂]
            have hfin : (⟨varStart ps i b + (t₁ + r) % ps.getD i 2,
                by have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                   have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                   have := Nat.mod_lt (t₁ + r) hLpos
                   change _ < plceTotalVerts n m ps; omega⟩ : Fin G.n) =
                ⟨varStart ps i b + t₂,
                by have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                   have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                   change _ < plceTotalVerts n m ps; omega⟩ :=
              Fin.ext (by dsimp only; rw [hrmod])
            exact hfin ▸ hstep_walk r hrpos
          have hH_eq : H = {v | SameSCC D ⟨varStart ps i b, hs_lt⟩ v} := by
            ext v
            constructor
            · intro hv
              obtain ⟨hv1, hv2⟩ := hv
              have hvlt := v.isLt
              have hv_eq : v = ⟨varStart ps i b + (v.val - varStart ps i b), by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hv_eq]
              exact ⟨(hreach_in 0 hLpos _ (by omega)).to_reflTransGen,
                (hreach_in _ (by omega) 0 hLpos).to_reflTransGen⟩
            · rintro ⟨_, hvu⟩
              have : ∀ {a c : Fin G.n}, Relation.ReflTransGen D.Adj a c → c ∈ H → a ∈ H := by
                intro a c hp
                induction hp with
                | refl => exact id
                | @tail p q _ hpq ih => intro hq; exact ih (hno_in p q hq hpq)
              exact this hvu (show varStart ps i b ≤ varStart ps i b ∧
                varStart ps i b < varStart ps i b + ps.getD i 2 from ⟨le_rfl, by omega⟩)
          have hNT : IsNonTrivialSCC D H :=
            ⟨⟨varStart ps i b, hs_lt⟩, show varStart ps i b ≤ varStart ps i b ∧
              varStart ps i b < varStart ps i b + ps.getD i 2 from ⟨le_rfl, by omega⟩,
              hreach_in 0 hLpos 0 hLpos, hH_eq⟩
          refine ⟨hNT, ?_⟩
          -- Prove `cyclicity D H = ps.getD i 2`:
          -- Every arc inside `H` advances `(v - s)` by `+1 mod L`, so every closed walk in `H` has
          -- length `L ∣ len`,
          -- and `[s, s+1, ..., s+L-1]` is a simple cycle in `H` of length `L`!
          have hL_dvd : ps.getD i 2 ∣ cyclicity D H := by
            have hcyc_ex : ∃ c, IsCycleIn D H c := by
              obtain ⟨c, hc, -⟩ := exists_cycle_mem_of_transGen (hreach_in 0 hLpos 0 hLpos)
              exact ⟨c, hH_eq ▸ hc⟩
            rw [dvd_cyclicity_iff hcyc_ex]
            intro c ⟨hc, hcH⟩
            have hstep_mod : ∀ u ∈ H, ∀ v ∈ H, D.Adj u v →
                (v.val - varStart ps i b) = ((u.val - varStart ps i b) + 1) % ps.getD i 2 := by
              intro u hu v hv huv
              obtain ⟨hu1, hu2⟩ := hu
              obtain ⟨hv1, hv2⟩ := hv
              change plceAdj n ψ ps u.val v.val = true at huv
              rw [plceAdj_eq_true_iff] at huv
              rcases huv with ⟨i', hi', hca⟩ | ⟨j, hj, ℓ, hℓ, hca⟩
              · rcases hca with hct | hcf
                · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                  (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hct
                  have hmod := Nat.mod_lt (t + 1) (hps_pos i' (by omega))
                  by_cases heq : (i', true) = (i, b)
                  · cases heq; rw [hu_eq, hv_eq, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
                  · rcases hvar_disj i' hi' true i hi b heq with hd | hd <;> omega
                · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                  (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hcf
                  have hmod := Nat.mod_lt (t + 1) (hps_pos i' (by omega))
                  by_cases heq : (i', false) = (i, b)
                  · cases heq; rw [hu_eq, hv_eq, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
                  · rcases hvar_disj i' hi' false i hi b heq with hd | hd <;> omega
              · rw [hψ_len] at hj
                have hclb := hcl_bounds j hj ℓ hℓ
                have hvl := hvar_le i hi b
                rcases hca with hc' | hcr
                · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                  (cycleArc_eq_true_iff (hps_pos (n + j) (by omega))).mp hc'
                  have hmod := Nat.mod_lt (t + 1) (hps_pos (n + j) (by omega))
                  omega
                · simp only [Bool.and_eq_true, beq_iff_eq] at hcr; omega
            have hpos_c : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
            have htele : ∀ r ≤ c.length,
                ((c[r % c.length]'(Nat.mod_lt _ hpos_c)).val - varStart ps i b) =
                  (((c[0]'hpos_c).val - varStart ps i b) + r) % ps.getD i 2 := by
              intro r
              induction r with
              | zero =>
                intro _
                have h0 := hcH _ (List.getElem_mem hpos_c)
                obtain ⟨h0a, h0b⟩ := h0
                simp only [Nat.zero_mod, Nat.add_zero]
                exact (Nat.mod_eq_of_lt (by omega)).symm
              | succ r ih =>
                intro hr
                have hprev := ih (by omega)
                let j₀ : Fin c.length := ⟨r % c.length, Nat.mod_lt _ hpos_c⟩
                have hadj := hc.1.2 j₀
                have hmod : (j₀.val + 1) % c.length = (r + 1) % c.length := by
                  simp [j₀, Nat.mod_add_mod]
                have hadj' : D.Adj (c[r % c.length]'(Nat.mod_lt _ hpos_c))
                    (c[(r + 1) % c.length]'(Nat.mod_lt _ hpos_c)) := by
                  simp only [Fin.getElem_fin] at hadj
                  exact (congrArg (D.Adj _) (getElem_eq hmod)).mp hadj
                rw [hstep_mod _ (hcH _ (List.getElem_mem _)) _ (hcH _ (List.getElem_mem _)) hadj',
                  hprev, Nat.mod_add_mod, Nat.add_assoc]
            have h := htele c.length le_rfl
            simp only [Nat.mod_self] at h
            have h0 := hcH _ (List.getElem_mem hpos_c)
            obtain ⟨h0a, h0b⟩ := h0
            have hrem : c.length % ps.getD i 2 = 0 := by
              have h1 : (((c[0]'hpos_c).val - varStart ps i b) + c.length % ps.getD i 2) %
                  ps.getD i 2 = (c[0]'hpos_c).val - varStart ps i b := by
                rw [Nat.add_mod_mod]; exact h.symm
              have h2 := Nat.mod_lt c.length hLpos
              set a₀ := (c[0]'hpos_c).val - varStart ps i b
              set b₀ := c.length % ps.getD i 2
              by_cases hsum : a₀ + b₀ < ps.getD i 2
              · rw [Nat.mod_eq_of_lt hsum] at h1; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
            exact Nat.dvd_of_mod_eq_zero hrem
          have hdvd_L : cyclicity D H ∣ ps.getD i 2 := by
            let cL' : List (Fin G.n) := (List.finRange (ps.getD i 2)).map fun t =>
              ⟨varStart ps i b + t.val, by
                have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                have := t.isLt
                change _ < plceTotalVerts n m ps; omega⟩
            have hcL'_len : cL'.length = ps.getD i 2 := by simp [cL']
            have hcL' : IsCycleIn D H cL' := by
              refine ⟨⟨⟨by
                  intro h; have := congrArg List.length h
                  simp only [cL', List.length_map, List.length_finRange, List.length_nil] at this
                  omega,
                fun ⟨r, hr⟩ => ?_⟩, ?_⟩, ?_⟩
              · simp only [cL', List.length_map, List.length_finRange] at hr
                simp only [cL', Fin.getElem_fin, List.length_map, List.length_finRange,
                  List.getElem_map, List.getElem_finRange]
                exact hcycle_edge r hr
              · exact (List.nodup_finRange _).map (fun a b hab =>
                  Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
              · intro v hv
                simp only [cL', List.mem_map, List.mem_finRange, true_and] at hv
                obtain ⟨t, rfl⟩ := hv
                change varStart ps i b ≤ varStart ps i b + t.val ∧
                  varStart ps i b + t.val < varStart ps i b + ps.getD i 2
                exact ⟨by omega, by have := t.isLt; omega⟩
            rw [← hcL'_len]
            exact (cyclicity_spec ⟨cL', hcL'⟩).2.1 cL' hcL'
          exact Nat.dvd_antisymm hdvd_L hL_dvd
        -- Similarly characterize each clause-literal SCC `M_{j, ℓ}`:
        have hcl_scc : ∀ j < m, ∀ ℓ < 3,
            let H : Set (Fin G.n) :=
              {v | clStart n ps j ℓ ≤ v.val ∧ v.val < clStart n ps j ℓ + ps.getD (n + j) 2}
            IsNonTrivialSCC D H ∧ cyclicity D H = ps.getD (n + j) 2 := by
          intro j hj ℓ hℓ H
          have hLpos : 0 < ps.getD (n + j) 2 := hps_pos (n + j) (by omega)
          have hs_lt : clStart n ps j ℓ < G.n := by
            have := (hcl_bounds j hj ℓ hℓ).2
            change clStart n ps j ℓ < plceTotalVerts n m ps; omega
          have hcycle_edge : ∀ (t : ℕ) (ht : t < ps.getD (n + j) 2),
              D.Adj ⟨clStart n ps j ℓ + t, by
                have := (hcl_bounds j hj ℓ hℓ).2; change _ < plceTotalVerts n m ps; omega⟩
                ⟨clStart n ps j ℓ + (t + 1) % ps.getD (n + j) 2, by
                  have := (hcl_bounds j hj ℓ hℓ).2; have := Nat.mod_lt (t + 1) hLpos
                  change _ < plceTotalVerts n m ps; omega⟩ := by
            intro t ht
            change plceAdj n ψ ps _ _ = true
            rw [plceAdj_eq_true_iff]
            right; refine ⟨j, by omega, ℓ, hℓ, ?_⟩
            left; exact (cycleArc_eq_true_iff hLpos).mpr ⟨t, ht, rfl, rfl⟩
          -- No edge LEAVES `H` to outside `H`!
          have hno_out : ∀ u v : Fin G.n, u ∈ H → D.Adj u v → v ∈ H := by
            intro u v hu huv
            obtain ⟨hu1, hu2⟩ := hu
            change clStart n ps j ℓ ≤ v.val ∧ v.val < clStart n ps j ℓ + ps.getD (n + j) 2
            change plceAdj n ψ ps u.val v.val = true at huv
            rw [plceAdj_eq_true_iff] at huv
            rcases huv with ⟨i', hi', hca⟩ | ⟨j', hj', ℓ', hℓ', hca⟩
            · have hvl := hvar_le i' hi'
              have hclb := hcl_bounds j hj ℓ hℓ
              rcases hca with hct | hcf
              · obtain ⟨t, ht, hu_eq, _⟩ := (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hct
                have := hvl true; omega
              · obtain ⟨t, ht, hu_eq, _⟩ := (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hcf
                have := hvl false; omega
            · rw [hψ_len] at hj'
              rcases hca with hc | hcr
              · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                  (cycleArc_eq_true_iff (hps_pos (n + j') (by omega))).mp hc
                have hmod := Nat.mod_lt (t + 1) (hps_pos (n + j') (by omega))
                by_cases heq : (j', ℓ') = (j, ℓ)
                · cases heq; omega
                · rcases hcl_disj j' hj' ℓ' hℓ' j hj ℓ hℓ heq with hd | hd <;> omega
              · simp only [Bool.and_eq_true, beq_iff_eq] at hcr
                have hlit := hψ_var_lt j' hj' ℓ' hℓ'
                have hvl := hvar_le _ hlit ((ψ.getD j' []).getD ℓ' (0, true)).2
                have hclb := hcl_bounds j hj ℓ hℓ
                have := hps_pos _ (show ((ψ.getD j' []).getD ℓ' (0, true)).1 < n + m by omega)
                omega
          have hreach_in : ∀ (t₁ : ℕ) (ht₁ : t₁ < ps.getD (n + j) 2) (t₂ : ℕ)
              (ht₂ : t₂ < ps.getD (n + j) 2),
              Relation.TransGen D.Adj
                ⟨clStart n ps j ℓ + t₁, by
                  have := (hcl_bounds j hj ℓ hℓ).2; change _ < plceTotalVerts n m ps; omega⟩
                ⟨clStart n ps j ℓ + t₂, by
                  have := (hcl_bounds j hj ℓ hℓ).2; change _ < plceTotalVerts n m ps; omega⟩ := by
            intro t₁ ht₁ t₂ ht₂
            have hstep_walk : ∀ (r : ℕ), 0 < r →
                Relation.TransGen D.Adj
                  ⟨clStart n ps j ℓ + t₁, by
                    have := (hcl_bounds j hj ℓ hℓ).2; change _ < plceTotalVerts n m ps; omega⟩
                  ⟨clStart n ps j ℓ + (t₁ + r) % ps.getD (n + j) 2, by
                    have := (hcl_bounds j hj ℓ hℓ).2; have := Nat.mod_lt (t₁ + r) hLpos
                    change _ < plceTotalVerts n m ps; omega⟩ := by
              intro r hr
              induction r with
              | zero => omega
              | succ r ih =>
                rcases Nat.eq_zero_or_pos r with rfl | hrpos
                · exact .single (by simpa using hcycle_edge t₁ ht₁)
                · have hprev := ih hrpos
                  have hnext := hcycle_edge ((t₁ + r) % ps.getD (n + j) 2) (Nat.mod_lt _ hLpos)
                  have hmod : ((t₁ + r) % ps.getD (n + j) 2 + 1) % ps.getD (n + j) 2 =
                      (t₁ + (r + 1)) % ps.getD (n + j) 2 := by
                    simp only [Nat.mod_add_mod, Nat.add_assoc]
                  have hfin : (⟨clStart n ps j ℓ +
                        ((t₁ + r) % ps.getD (n + j) 2 + 1) % ps.getD (n + j) 2,
                      by have := (hcl_bounds j hj ℓ hℓ).2
                         have := Nat.mod_lt ((t₁ + r) % ps.getD (n + j) 2 + 1) hLpos
                         change _ < plceTotalVerts n m ps; omega⟩ : Fin G.n) =
                      ⟨clStart n ps j ℓ + (t₁ + (r + 1)) % ps.getD (n + j) 2,
                      by have := (hcl_bounds j hj ℓ hℓ).2
                         have := Nat.mod_lt (t₁ + (r + 1)) hLpos
                         change _ < plceTotalVerts n m ps; omega⟩ :=
                    Fin.ext (by dsimp only; rw [hmod])
                  exact hprev.tail (hfin ▸ hnext)
            let r := if t₁ < t₂ then t₂ - t₁ else ps.getD (n + j) 2 + t₂ - t₁
            have hrpos : 0 < r := by dsimp only [r]; split_ifs <;> omega
            have hrmod : (t₁ + r) % ps.getD (n + j) 2 = t₂ := by
              dsimp only [r]; split_ifs with hlt
              · rw [show t₁ + (t₂ - t₁) = t₂ by omega, Nat.mod_eq_of_lt ht₂]
              · rw [show t₁ + (ps.getD (n + j) 2 + t₂ - t₁) = t₂ + ps.getD (n + j) 2 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt ht₂]
            have hfin : (⟨clStart n ps j ℓ + (t₁ + r) % ps.getD (n + j) 2,
                by have := (hcl_bounds j hj ℓ hℓ).2; have := Nat.mod_lt (t₁ + r) hLpos
                   change _ < plceTotalVerts n m ps; omega⟩ : Fin G.n) =
                ⟨clStart n ps j ℓ + t₂,
                by have := (hcl_bounds j hj ℓ hℓ).2
                   change _ < plceTotalVerts n m ps; omega⟩ :=
              Fin.ext (by dsimp only; rw [hrmod])
            exact hfin ▸ hstep_walk r hrpos
          have hH_eq : H = {v | SameSCC D ⟨clStart n ps j ℓ, hs_lt⟩ v} := by
            ext v
            constructor
            · intro hv
              obtain ⟨hv1, hv2⟩ := hv
              have hvlt := v.isLt
              have hv_eq : v = ⟨clStart n ps j ℓ + (v.val - clStart n ps j ℓ), by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hv_eq]
              exact ⟨(hreach_in 0 hLpos _ (by omega)).to_reflTransGen,
                (hreach_in _ (by omega) 0 hLpos).to_reflTransGen⟩
            · rintro ⟨huv, _⟩
              have : ∀ {a c : Fin G.n}, Relation.ReflTransGen D.Adj a c → a ∈ H → c ∈ H := by
                intro a c hp
                induction hp with
                | refl => exact id
                | @tail p q _ hpq ih => intro ha; exact hno_out p q (ih ha) hpq
              exact this huv (show clStart n ps j ℓ ≤ clStart n ps j ℓ ∧
                clStart n ps j ℓ < clStart n ps j ℓ + ps.getD (n + j) 2 from ⟨le_rfl, by omega⟩)
          have hNT : IsNonTrivialSCC D H :=
            ⟨⟨clStart n ps j ℓ, hs_lt⟩, show clStart n ps j ℓ ≤ clStart n ps j ℓ ∧
              clStart n ps j ℓ < clStart n ps j ℓ + ps.getD (n + j) 2 from ⟨le_rfl, by omega⟩,
              hreach_in 0 hLpos 0 hLpos, hH_eq⟩
          refine ⟨hNT, ?_⟩
          have hL_dvd : ps.getD (n + j) 2 ∣ cyclicity D H := by
            have hcyc_ex : ∃ c, IsCycleIn D H c := by
              obtain ⟨c, hc, -⟩ := exists_cycle_mem_of_transGen (hreach_in 0 hLpos 0 hLpos)
              exact ⟨c, hH_eq ▸ hc⟩
            rw [dvd_cyclicity_iff hcyc_ex]
            intro c ⟨hc, hcH⟩
            have hstep_mod : ∀ u ∈ H, ∀ v ∈ H, D.Adj u v →
                (v.val - clStart n ps j ℓ) =
                  ((u.val - clStart n ps j ℓ) + 1) % ps.getD (n + j) 2 := by
              intro u hu v hv huv
              obtain ⟨hu1, hu2⟩ := hu
              obtain ⟨hv1, hv2⟩ := hv
              change plceAdj n ψ ps u.val v.val = true at huv
              rw [plceAdj_eq_true_iff] at huv
              rcases huv with ⟨i', hi', hca⟩ | ⟨j', hj', ℓ', hℓ', hca⟩
              · have hclb := hcl_bounds j hj ℓ hℓ
                rcases hca with hct | hcf
                · obtain ⟨t, ht, hu_eq, _⟩ := (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hct
                  have := hvar_le i' hi' true; omega
                · obtain ⟨t, ht, hu_eq, _⟩ := (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hcf
                  have := hvar_le i' hi' false; omega
              · rw [hψ_len] at hj'
                rcases hca with hc' | hcr
                · obtain ⟨t, ht, hu_eq, hv_eq⟩ :=
                    (cycleArc_eq_true_iff (hps_pos (n + j') (by omega))).mp hc'
                  have hmod := Nat.mod_lt (t + 1) (hps_pos (n + j') (by omega))
                  by_cases heq : (j', ℓ') = (j, ℓ)
                  · cases heq; rw [hu_eq, hv_eq, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
                  · rcases hcl_disj j' hj' ℓ' hℓ' j hj ℓ hℓ heq with hd | hd <;> omega
                · simp only [Bool.and_eq_true, beq_iff_eq] at hcr
                  have hlit := hψ_var_lt j' hj' ℓ' hℓ'
                  have := hvar_le _ hlit ((ψ.getD j' []).getD ℓ' (0, true)).2
                  have := hps_pos _ (show ((ψ.getD j' []).getD ℓ' (0, true)).1 < n + m by omega)
                  have := (hcl_bounds j hj ℓ hℓ).1; omega
            have hpos_c : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
            have htele : ∀ r ≤ c.length,
                ((c[r % c.length]'(Nat.mod_lt _ hpos_c)).val - clStart n ps j ℓ) =
                  (((c[0]'hpos_c).val - clStart n ps j ℓ) + r) % ps.getD (n + j) 2 := by
              intro r
              induction r with
              | zero =>
                intro _
                have h0 := hcH _ (List.getElem_mem hpos_c)
                obtain ⟨h0a, h0b⟩ := h0
                simp only [Nat.zero_mod, Nat.add_zero]
                exact (Nat.mod_eq_of_lt (by omega)).symm
              | succ r ih =>
                intro hr
                have hprev := ih (by omega)
                let j₀ : Fin c.length := ⟨r % c.length, Nat.mod_lt _ hpos_c⟩
                have hadj := hc.1.2 j₀
                have hmod : (j₀.val + 1) % c.length = (r + 1) % c.length := by
                  simp [j₀, Nat.mod_add_mod]
                have hadj' : D.Adj (c[r % c.length]'(Nat.mod_lt _ hpos_c))
                    (c[(r + 1) % c.length]'(Nat.mod_lt _ hpos_c)) := by
                  simp only [Fin.getElem_fin] at hadj
                  exact (congrArg (D.Adj _) (getElem_eq hmod)).mp hadj
                rw [hstep_mod _ (hcH _ (List.getElem_mem _)) _ (hcH _ (List.getElem_mem _)) hadj',
                  hprev, Nat.mod_add_mod, Nat.add_assoc]
            have h := htele c.length le_rfl
            simp only [Nat.mod_self] at h
            have h0 := hcH _ (List.getElem_mem hpos_c)
            obtain ⟨h0a, h0b⟩ := h0
            have hrem : c.length % ps.getD (n + j) 2 = 0 := by
              have h1 : (((c[0]'hpos_c).val - clStart n ps j ℓ) + c.length % ps.getD (n + j) 2) %
                  ps.getD (n + j) 2 = (c[0]'hpos_c).val - clStart n ps j ℓ := by
                rw [Nat.add_mod_mod]; exact h.symm
              have h2 := Nat.mod_lt c.length hLpos
              set a₀ := (c[0]'hpos_c).val - clStart n ps j ℓ
              set b₀ := c.length % ps.getD (n + j) 2
              by_cases hsum : a₀ + b₀ < ps.getD (n + j) 2
              · rw [Nat.mod_eq_of_lt hsum] at h1; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
            exact Nat.dvd_of_mod_eq_zero hrem
          have hdvd_L : cyclicity D H ∣ ps.getD (n + j) 2 := by
            let cL' : List (Fin G.n) := (List.finRange (ps.getD (n + j) 2)).map fun t =>
              ⟨clStart n ps j ℓ + t.val, by
                have := (hcl_bounds j hj ℓ hℓ).2; have := t.isLt
                change _ < plceTotalVerts n m ps; omega⟩
            have hcL'_len : cL'.length = ps.getD (n + j) 2 := by simp [cL']
            have hcL' : IsCycleIn D H cL' := by
              refine ⟨⟨⟨by
                  intro h; have := congrArg List.length h
                  simp only [cL', List.length_map, List.length_finRange, List.length_nil] at this
                  omega,
                fun ⟨r, hr⟩ => ?_⟩, ?_⟩, ?_⟩
              · simp only [cL', List.length_map, List.length_finRange] at hr
                simp only [cL', Fin.getElem_fin, List.length_map, List.length_finRange,
                  List.getElem_map, List.getElem_finRange]
                exact hcycle_edge r hr
              · exact (List.nodup_finRange _).map (fun a b hab =>
                  Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
              · intro v hv
                simp only [cL', List.mem_map, List.mem_finRange, true_and] at hv
                obtain ⟨t, rfl⟩ := hv
                change clStart n ps j ℓ ≤ clStart n ps j ℓ + t.val ∧
                  clStart n ps j ℓ + t.val < clStart n ps j ℓ + ps.getD (n + j) 2
                exact ⟨by omega, by have := t.isLt; omega⟩
            rw [← hcL'_len]
            exact (cyclicity_spec ⟨cL', hcL'⟩).2.1 cL' hcL'
          exact Nat.dvd_antisymm hdvd_L hL_dvd
        -- Define valuation `σ` from periods of variable cycles:
        let tVar (i : ℕ) (b : Bool) : ℕ :=
          subsetMinimalPeriod (conjunctiveFun D)
            {v | varStart ps i b ≤ v.val ∧ v.val < varStart ps i b + ps.getD i 2} x
        let tCl (j ℓ : ℕ) : ℕ :=
          subsetMinimalPeriod (conjunctiveFun D)
            {v | clStart n ps j ℓ ≤ v.val ∧ v.val < clStart n ps j ℓ + ps.getD (n + j) 2} x
        -- Helper: for any prime `p_r` (`r < n + m`), `p_r ∣ k` implies some SCC has period `p_r`
        have hex_prime_scc : ∀ r < n + m, ∃ u : Fin G.n,
            Relation.TransGen D.Adj u u ∧
            ps.getD r 2 ∣ subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x := by
          intro r hr
          classical
          have hpr : Nat.Prime (ps.getD r 2) := hps_prime r hr
          have hmem : ps.getD r 2 ∈ ps := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hdvd_k : ps.getD r 2 ∣ k :=
            (listProd_primes_dvd_iff hps_nd hps_all_prime k).mp dvd_rfl _ hmem
          have hloc' : k = (Finset.univ.filter
              (fun u : Fin G.n => Relation.TransGen D.Adj u u)).lcm
              (fun u => subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x) := hloc
          rw [hloc'] at hdvd_k
          by_contra hall
          push Not at hall
          have hcop : ∀ u ∈ Finset.univ.filter (fun u : Fin G.n => Relation.TransGen D.Adj u u),
              Nat.Coprime (ps.getD r 2)
                (subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hpr.coprime_iff_not_dvd.mpr (hall u hu)
          have hcop_lcm : Nat.Coprime (ps.getD r 2)
              ((Finset.univ.filter (fun u : Fin G.n => Relation.TransGen D.Adj u u)).lcm
                (fun u => subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x)) := by
            have hgen : ∀ S : Finset (Fin G.n),
                (∀ u ∈ S, Nat.Coprime (ps.getD r 2)
                  (subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x)) →
                Nat.Coprime (ps.getD r 2)
                  (S.lcm fun u =>
                    subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x) := by
              intro S
              refine Finset.induction_on S (fun _ => by simp) fun a s ha ih hs => ?_
              rw [Finset.lcm_insert]
              refine hpr.coprime_iff_not_dvd.mpr fun hd => ?_
              have hmul := dvd_trans hd (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
              rcases hpr.dvd_mul.mp hmul with h1 | h2
              · exact hpr.coprime_iff_not_dvd.mp (hs a (Finset.mem_insert_self ..)) h1
              · exact hpr.coprime_iff_not_dvd.mp
                  (ih fun u hu => hs u (Finset.mem_insert_of_mem hu)) h2
            exact hgen _ hcop
          have := Nat.dvd_gcd dvd_rfl hdvd_k
          rw [hcop_lcm.gcd_eq_one] at this
          exact hpr.ne_one (Nat.eq_one_of_dvd_one this)
        -- For every `i < n`, `tVar i true = p_i ∨ tVar i false = p_i`:
        have hvar_active : ∀ i < n, tVar i true = ps.getD i 2 ∨ tVar i false = ps.getD i 2 := by
          intro i hi
          obtain ⟨u, hutr, hpdvd⟩ := hex_prime_scc i (by omega)
          have hpi : Nat.Prime (ps.getD i 2) := hps_prime i (by omega)
          have hH_u : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hutr, rfl⟩
          have hdvd_cyc := dvd_trans hpdvd (prop_ntscc_en9 hH_u hper).1
          rcases plce_partition u.isLt with ⟨i', hi', b', h1, h2⟩ | ⟨j', hj', ℓ', hℓ', h1, h2⟩
          · obtain ⟨hNT', hcyc'⟩ := hvar_scc i' hi' b'
            have hsame : {v : Fin G.n | SameSCC D u v} =
                {v | varStart ps i' b' ≤ v.val ∧ v.val < varStart ps i' b' + ps.getD i' 2} := by
              obtain ⟨w, hw, _, hweq⟩ := hNT'
              have huw : u ∈ {v : Fin G.n | SameSCC D w v} := hweq ▸ ⟨h1, h2⟩
              ext v; rw [hweq]; exact ⟨fun h => ⟨huw.1.trans h.1, h.2.trans huw.2⟩,
                fun h => ⟨huw.2.trans h.1, h.2.trans huw.1⟩⟩
            rw [hsame, hcyc'] at hdvd_cyc
            have hpi' : Nat.Prime (ps.getD i' 2) := hps_prime i' (by omega)
            have heq_p : ps.getD i 2 = ps.getD i' 2 :=
              ((hpi'.dvd_iff_eq hpi.ne_one).mp hdvd_cyc).symm
            have hi_eq : i = i' := by
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq_p
              have heq_fin : (⟨i, by omega⟩ : Fin ps.length) = ⟨i', by omega⟩ :=
                (List.nodup_iff_injective_getElem.mp hps_nd) heq_p
              exact congrArg Fin.val heq_fin
            subst hi_eq
            rw [hsame] at hpdvd
            have hle := (prop_ntscc_en9 hNT' hper).1
            rw [hcyc'] at hle
            have hEq : subsetMinimalPeriod (conjunctiveFun D)
                {v | varStart ps i b' ≤ v.val ∧ v.val < varStart ps i b' + ps.getD i 2} x =
                ps.getD i 2 := Nat.dvd_antisymm hle hpdvd
            cases b'
            · exact Or.inr hEq
            · exact Or.inl hEq
          · obtain ⟨hNT', hcyc'⟩ := hcl_scc j' hj' ℓ' hℓ'
            have hsame : {v : Fin G.n | SameSCC D u v} =
                {v | clStart n ps j' ℓ' ≤ v.val ∧
                  v.val < clStart n ps j' ℓ' + ps.getD (n + j') 2} := by
              obtain ⟨w, hw, _, hweq⟩ := hNT'
              have huw : u ∈ {v : Fin G.n | SameSCC D w v} := hweq ▸ ⟨h1, h2⟩
              ext v; rw [hweq]; exact ⟨fun h => ⟨huw.1.trans h.1, h.2.trans huw.2⟩,
                fun h => ⟨huw.2.trans h.1, h.2.trans huw.1⟩⟩
            rw [hsame, hcyc'] at hdvd_cyc
            have hpj' : Nat.Prime (ps.getD (n + j') 2) := hps_prime (n + j') (by omega)
            have heq_p : ps.getD i 2 = ps.getD (n + j') 2 :=
              ((hpj'.dvd_iff_eq hpi.ne_one).mp hdvd_cyc).symm
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq_p
            have heq_fin : (⟨i, by omega⟩ : Fin ps.length) = ⟨n + j', by omega⟩ :=
              (List.nodup_iff_injective_getElem.mp hps_nd) heq_p
            have : i = n + j' := congrArg Fin.val heq_fin
            omega
        -- For every `j < m`, `∃ ℓ < 3, tCl j ℓ = p_{n+j}`:
        have hcl_active : ∀ j < m, ∃ ℓ < 3, tCl j ℓ = ps.getD (n + j) 2 := by
          intro j hj
          obtain ⟨u, hutr, hpdvd⟩ := hex_prime_scc (n + j) (by omega)
          have hpj : Nat.Prime (ps.getD (n + j) 2) := hps_prime (n + j) (by omega)
          have hH_u : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hutr, rfl⟩
          have hdvd_cyc := dvd_trans hpdvd (prop_ntscc_en9 hH_u hper).1
          rcases plce_partition u.isLt with ⟨i', hi', b', h1, h2⟩ | ⟨j', hj', ℓ', hℓ', h1, h2⟩
          · obtain ⟨hNT', hcyc'⟩ := hvar_scc i' hi' b'
            have hsame : {v : Fin G.n | SameSCC D u v} =
                {v | varStart ps i' b' ≤ v.val ∧ v.val < varStart ps i' b' + ps.getD i' 2} := by
              obtain ⟨w, hw, _, hweq⟩ := hNT'
              have huw : u ∈ {v : Fin G.n | SameSCC D w v} := hweq ▸ ⟨h1, h2⟩
              ext v; rw [hweq]; exact ⟨fun h => ⟨huw.1.trans h.1, h.2.trans huw.2⟩,
                fun h => ⟨huw.2.trans h.1, h.2.trans huw.1⟩⟩
            rw [hsame, hcyc'] at hdvd_cyc
            have hpi' : Nat.Prime (ps.getD i' 2) := hps_prime i' (by omega)
            have heq_p : ps.getD (n + j) 2 = ps.getD i' 2 :=
              ((hpi'.dvd_iff_eq hpj.ne_one).mp hdvd_cyc).symm
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq_p
            have heq_fin : (⟨n + j, by omega⟩ : Fin ps.length) = ⟨i', by omega⟩ :=
              (List.nodup_iff_injective_getElem.mp hps_nd) heq_p
            have : n + j = i' := congrArg Fin.val heq_fin
            omega
          · obtain ⟨hNT', hcyc'⟩ := hcl_scc j' hj' ℓ' hℓ'
            have hsame : {v : Fin G.n | SameSCC D u v} =
                {v | clStart n ps j' ℓ' ≤ v.val ∧
                  v.val < clStart n ps j' ℓ' + ps.getD (n + j') 2} := by
              obtain ⟨w, hw, _, hweq⟩ := hNT'
              have huw : u ∈ {v : Fin G.n | SameSCC D w v} := hweq ▸ ⟨h1, h2⟩
              ext v; rw [hweq]; exact ⟨fun h => ⟨huw.1.trans h.1, h.2.trans huw.2⟩,
                fun h => ⟨huw.2.trans h.1, h.2.trans huw.1⟩⟩
            rw [hsame, hcyc'] at hdvd_cyc
            have hpj' : Nat.Prime (ps.getD (n + j') 2) := hps_prime (n + j') (by omega)
            have heq_p : ps.getD (n + j) 2 = ps.getD (n + j') 2 :=
              ((hpj'.dvd_iff_eq hpj.ne_one).mp hdvd_cyc).symm
            have hj_eq : j = j' := by
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq_p
              have heq_fin : (⟨n + j, by omega⟩ : Fin ps.length) = ⟨n + j', by omega⟩ :=
                (List.nodup_iff_injective_getElem.mp hps_nd) heq_p
              have := congrArg Fin.val heq_fin; dsimp at this
              omega
            subst hj_eq
            rw [hsame] at hpdvd
            have hle := (prop_ntscc_en9 hNT' hper).1
            rw [hcyc'] at hle
            exact ⟨ℓ', hℓ', Nat.dvd_antisymm hle hpdvd⟩
        -- Define satisfying assignment `σ : ℕ → Bool` and verify every clause via `prop_primes`!
        let σ : ℕ → Bool := fun i => decide (tVar i false = ps.getD i 2)
        refine ⟨σ, (CNF.eval_eq_true_iff σ ψ).mpr fun c hc => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        rw [hψ_len] at hj
        obtain ⟨ℓ, hℓ, htCl⟩ := hcl_active j hj
        have hcj_len : ψ[j].length = 3 := hψ_cl3 _ (List.getElem_mem (by omega))
        rw [Clause.eval_eq_true_iff]
        let lit := ψ[j][ℓ]'(by omega)
        refine ⟨lit, List.getElem_mem (by omega), ?_⟩
        have hlit_eq : lit = (ψ.getD j []).getD ℓ (0, true) := by
          rw [List.getD_eq_getElem ψ [] (by omega), List.getD_eq_getElem _ _ (by omega)]
        have hlit_lt : lit.1 < n := by rw [hlit_eq]; exact hψ_var_lt j hj ℓ hℓ
        -- Cross arc from `Λ_{lit.1, lit.2}` to `M_{j, ℓ}`:
        have hsL_lt : varStart ps lit.1 lit.2 < G.n := by
          have := hvar_le lit.1 hlit_lt lit.2
          have := (hcl_bounds 0 hm_pos 0 (by omega)).1
          have := (hcl_bounds 0 hm_pos 0 (by omega)).2
          have := hps_pos lit.1 (by omega)
          change _ < plceTotalVerts n m ps; omega
        have hsM_lt : clStart n ps j ℓ < G.n := by
          have := (hcl_bounds j hj ℓ hℓ).2
          have := hps_pos (n + j) (by omega)
          change _ < plceTotalVerts n m ps; omega
        have hcross : D.Adj ⟨varStart ps lit.1 lit.2, hsL_lt⟩ ⟨clStart n ps j ℓ, hsM_lt⟩ := by
          change plceAdj n ψ ps _ _ = true
          rw [plceAdj_eq_true_iff]
          right; refine ⟨j, by omega, ℓ, hℓ, ?_⟩
          right; simp [hlit_eq]
        have hpath : ∃ u ∈ {v : Fin G.n | varStart ps lit.1 lit.2 ≤ v.val ∧
              v.val < varStart ps lit.1 lit.2 + ps.getD lit.1 2},
            ∃ v ∈ {v : Fin G.n | clStart n ps j ℓ ≤ v.val ∧
              v.val < clStart n ps j ℓ + ps.getD (n + j) 2},
            Relation.ReflTransGen D.Adj u v :=
          ⟨⟨varStart ps lit.1 lit.2, hsL_lt⟩,
           show varStart ps lit.1 lit.2 ≤ varStart ps lit.1 lit.2 ∧
             varStart ps lit.1 lit.2 < varStart ps lit.1 lit.2 + ps.getD lit.1 2
             from ⟨le_rfl, by have := hps_pos lit.1 (by omega); omega⟩,
           ⟨clStart n ps j ℓ, hsM_lt⟩,
           show clStart n ps j ℓ ≤ clStart n ps j ℓ ∧
             clStart n ps j ℓ < clStart n ps j ℓ + ps.getD (n + j) 2
             from ⟨le_rfl, by have := hps_pos (n + j) (by omega); omega⟩,
           .single hcross⟩
        have hpr_prop := prop_primes D (hvar_scc lit.1 hlit_lt lit.2).1
          (hcl_scc j hj ℓ hℓ).1 hpath hper
        have htCl_ne1 : tCl j ℓ ≠ 1 := by
          rw [htCl]; exact (hps_prime (n + j) (by omega)).ne_one
        have htVar_eq1 : tVar lit.1 lit.2 = 1 := by
          rcases hpr_prop with h1 | h2 | hgcd
          · exact h1
          · exact absurd h2 htCl_ne1
          · exfalso; apply hgcd
            change Nat.gcd (tVar lit.1 lit.2) (tCl j ℓ) = 1
            rw [htCl]
            have htv_dvd : tVar lit.1 lit.2 ∣ ps.getD lit.1 2 := by
              have := (prop_ntscc_en9 (hvar_scc lit.1 hlit_lt lit.2).1 hper).1
              rwa [(hvar_scc lit.1 hlit_lt lit.2).2] at this
            have hp_lit := hps_prime lit.1 (by omega)
            have hp_cl := hps_prime (n + j) (by omega)
            rcases hp_lit.eq_one_or_self_of_dvd _ htv_dvd with h1 | heq
            · rw [h1]; exact Nat.gcd_one_left _
            · rw [heq]
              have hne_p : ps.getD lit.1 2 ≠ ps.getD (n + j) 2 := by
                intro hpeq
                rw [List.getD_eq_getElem _ _ (by omega),
                  List.getD_eq_getElem _ _ (by omega)] at hpeq
                have heq_fin : (⟨lit.1, by omega⟩ : Fin ps.length) = ⟨n + j, by omega⟩ :=
                  (List.nodup_iff_injective_getElem.mp hps_nd) hpeq
                have := congrArg Fin.val heq_fin; dsimp at this
                omega
              exact (hp_lit.coprime_iff_not_dvd).mpr fun hdvd =>
                hne_p ((hp_cl.dvd_iff_eq hp_lit.ne_one).mp hdvd).symm
        have htv_ne : tVar lit.1 lit.2 ≠ ps.getD lit.1 2 := by
          rw [htVar_eq1]; exact (hps_prime lit.1 (by omega)).ne_one.symm
        rcases hlit_pol : lit.2 with _ | _
        · -- `lit.2 = false`: `tVar lit.1 false = 1 ≠ p_i`, so `σ lit.1 = false = lit.2`
          rw [hlit_pol] at htv_ne
          simp only [σ, decide_eq_false_iff_not]
          exact htv_ne
        · -- `lit.2 = true`: `tVar lit.1 true = 1 ≠ p_i`, so `tVar lit.1 false = p_i`
          rw [hlit_pol] at htv_ne
          simp only [σ, decide_eq_true_eq]
          rcases hvar_active lit.1 hlit_lt with hT | hF
          · exact absurd hT htv_ne
          · exact hF
      · -- Forward: `ψ.Satisfiable → (G, k) ∈ PLCE`
        rintro ⟨σ, hσ⟩
        let D := toDigraph G
        -- Closed-form configuration family `xState t` for all `t : ℕ`!
        let xState (t : ℕ) : Fin G.n → Bool := fun v =>
          if v.val < 2 * primePrefixSum ps n then
            (List.range n).any fun i =>
              let sT := varStart ps i true
              let sF := varStart ps i false
              let L := ps.getD i 2
              (decide (sT ≤ v.val) && decide (v.val < sT + L) &&
                (σ i || decide (v.val - sT = t % L))) ||
              (decide (sF ≤ v.val) && decide (v.val < sF + L) &&
                (!σ i || decide (v.val - sF = t % L)))
          else
            (List.range m).any fun j =>
              (List.range 3).any fun ℓ =>
                let sM := clStart n ps j ℓ
                let L := ps.getD (n + j) 2
                let lit := (ψ.getD j []).getD ℓ (0, true)
                decide (sM ≤ v.val) && decide (v.val < sM + L) &&
                  (σ lit.1 == lit.2) && decide (v.val - sM = t % L)
        -- Exact values of `xState t` on variable and clause-literal vertices
        have hxState_var : ∀ (t i : ℕ) (hi : i < n) (b : Bool) (r : ℕ) (hr : r < ps.getD i 2)
            (hv : varStart ps i b + r < G.n),
            xState t ⟨varStart ps i b + r, hv⟩ =
              (if σ i = b then true else decide (r = t % ps.getD i 2)) := by
          intro t i hi b r hr hv
          have hlt2n : varStart ps i b + r < 2 * primePrefixSum ps n := by
            have := hvar_le i hi b; omega
          simp only [xState, hlt2n, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true']
          constructor
          · rintro ⟨i', hi', ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩⟩
            · have heq : (i', true) = (i, b) := by
                by_contra hne
                rcases hvar_disj i' hi' true i hi b hne with hd | hd <;> omega
              cases heq
              simp only [Nat.add_sub_cancel_left] at h3
              rcases h3 with hs | hmod
              · simp [hs]
              · simp [hmod]
            · have heq : (i', false) = (i, b) := by
                by_contra hne
                rcases hvar_disj i' hi' false i hi b hne with hd | hd <;> omega
              cases heq
              simp only [Nat.add_sub_cancel_left] at h3
              rcases h3 with hs | hmod
              · simp [hs]
              · simp [hmod]
          · intro h
            refine ⟨i, hi, ?_⟩
            cases b
            · right; refine ⟨⟨by omega, by omega⟩, ?_⟩
              simp only [Nat.add_sub_cancel_left]
              cases hsi : σ i <;> simp_all
            · left; refine ⟨⟨by omega, by omega⟩, ?_⟩
              simp only [Nat.add_sub_cancel_left]
              cases hsi : σ i <;> simp_all
        have hxState_cl : ∀ (t j : ℕ) (hj : j < m) (ℓ : ℕ) (hℓ : ℓ < 3) (r : ℕ)
            (hr : r < ps.getD (n + j) 2) (hv : clStart n ps j ℓ + r < G.n),
            xState t ⟨clStart n ps j ℓ + r, hv⟩ =
              (let lit := (ψ.getD j []).getD ℓ (0, true)
               if σ lit.1 = lit.2 then decide (r = t % ps.getD (n + j) 2) else false) := by
          intro t j hj ℓ hℓ r hr hv
          have hge2n : ¬(clStart n ps j ℓ + r < 2 * primePrefixSum ps n) := by
            have := (hcl_bounds j hj ℓ hℓ).1; omega
          simp only [xState, hge2n, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq]
          constructor
          · rintro ⟨j', hj', ℓ', hℓ', ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
            have heq : (j', ℓ') = (j, ℓ) := by
              by_contra hne
              rcases hcl_disj j' hj' ℓ' hℓ' j hj ℓ hℓ hne with hd | hd <;> omega
            cases heq
            simp only [Nat.add_sub_cancel_left] at h4
            simp only [h3, ↓reduceIte, decide_eq_true_eq]; exact h4
          · intro h
            split_ifs at h with hsat
            exact ⟨j, hj, ℓ, hℓ, ⟨⟨⟨by omega, by omega⟩, hsat⟩,
              by simpa only [Nat.add_sub_cancel_left] using decide_eq_true_eq.mp h⟩⟩
        -- Prove `conjunctiveFun D (xState t) = xState (t + 1)`!
        have hstep_x : ∀ t : ℕ, conjunctiveFun D (xState t) = xState (t + 1) := by
          intro t
          funext v
          rcases plce_partition v.isLt with ⟨i, hi, b, h1, h2⟩ | ⟨j, hj, ℓ, hℓ, h1, h2⟩
          · -- Vertex `v = varStart ps i b + r` in variable cycle `Λ_{i, b}`
            let r := v.val - varStart ps i b
            have hr : r < ps.getD i 2 := by omega
            have hv_eq : v = ⟨varStart ps i b + r, by omega⟩ := Fin.ext (by simp [r]; omega)
            have hLpos : 0 < ps.getD i 2 := hps_pos i (by omega)
            let rprev := (r + ps.getD i 2 - 1) % ps.getD i 2
            have hrprev : rprev < ps.getD i 2 := Nat.mod_lt _ hLpos
            have hrprev_succ : (rprev + 1) % ps.getD i 2 = r := by
              dsimp only [rprev]
              by_cases hr0 : r = 0
              · rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : ps.getD i 2 - 1 < ps.getD i 2),
                  Nat.sub_add_cancel hLpos, Nat.mod_self]
              · rw [show r + ps.getD i 2 - 1 = (r - 1) + ps.getD i 2 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - 1 < ps.getD i 2),
                  show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]
            have huprev_lt : varStart ps i b + rprev < G.n := by
              have := hvar_le i hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
              have := (hcl_bounds 0 hm_pos 0 (by omega)).2; change _ < plceTotalVerts n m ps; omega
            have hin_iff : ∀ u : Fin G.n, D.Adj u v ↔ u = ⟨varStart ps i b + rprev, huprev_lt⟩ := by
              intro u
              constructor
              · intro huv
                change plceAdj n ψ ps u.val v.val = true at huv
                rw [plceAdj_eq_true_iff] at huv
                rcases huv with ⟨i', hi', hca⟩ | ⟨j', hj', ℓ', hℓ', hca⟩
                · rcases hca with hct | hcf
                  · obtain ⟨q, hq, hu_eq, hv_q⟩ :=
                      (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hct
                    have hmodq := Nat.mod_lt (q + 1) (hps_pos i' (by omega))
                    have heq : (i', true) = (i, b) := by
                      by_contra hne
                      rcases hvar_disj i' hi' true i hi b hne with hd | hd <;> omega
                    cases heq
                    apply Fin.ext; dsimp only; rw [hu_eq]
                    have hqmod : (q + 1) % ps.getD i 2 = r := by omega
                    have : q = rprev := by
                      dsimp only [rprev]; rw [← hqmod]
                      by_cases hq1 : q + 1 < ps.getD i 2
                      · rw [Nat.mod_eq_of_lt hq1,
                          show q + 1 + ps.getD i 2 - 1 = q + ps.getD i 2 by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt hq]
                      · have : q + 1 = ps.getD i 2 := by omega
                        rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                    rw [this]
                  · obtain ⟨q, hq, hu_eq, hv_q⟩ :=
                      (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hcf
                    have hmodq := Nat.mod_lt (q + 1) (hps_pos i' (by omega))
                    have heq : (i', false) = (i, b) := by
                      by_contra hne
                      rcases hvar_disj i' hi' false i hi b hne with hd | hd <;> omega
                    cases heq
                    apply Fin.ext; dsimp only; rw [hu_eq]
                    have hqmod : (q + 1) % ps.getD i 2 = r := by omega
                    have : q = rprev := by
                      dsimp only [rprev]; rw [← hqmod]
                      by_cases hq1 : q + 1 < ps.getD i 2
                      · rw [Nat.mod_eq_of_lt hq1,
                          show q + 1 + ps.getD i 2 - 1 = q + ps.getD i 2 by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt hq]
                      · have : q + 1 = ps.getD i 2 := by omega
                        rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                    rw [this]
                · rw [hψ_len] at hj'
                  have hclb := hcl_bounds j' hj' ℓ' hℓ'
                  have hvl := hvar_le i hi b
                  rcases hca with hc | hcr
                  · obtain ⟨q, hq, _, hv_q⟩ :=
                      (cycleArc_eq_true_iff (hps_pos (n + j') (by omega))).mp hc
                    have := Nat.mod_lt (q + 1) (hps_pos (n + j') (by omega)); omega
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hcr; omega
              · rintro rfl
                change plceAdj n ψ ps _ _ = true
                rw [plceAdj_eq_true_iff]
                left; refine ⟨i, hi, ?_⟩
                cases b
                · right; exact (cycleArc_eq_true_iff hLpos).mpr
                    ⟨rprev, hrprev, rfl, by rw [hrprev_succ]; omega⟩
                · left; exact (cycleArc_eq_true_iff hLpos).mpr
                    ⟨rprev, hrprev, rfl, by rw [hrprev_succ]; omega⟩
            have hconj : conjunctiveFun D (xState t) v =
                xState t ⟨varStart ps i b + rprev, huprev_lt⟩ := by
              cases hval : xState t ⟨varStart ps i b + rprev, huprev_lt⟩ with
              | true =>
                rw [conjunctiveFun_eq_true]
                intro u huv; rw [(hin_iff u).mp huv]; exact hval
              | false =>
                rw [conjunctiveFun_eq_false]
                exact ⟨_, (hin_iff _).mpr rfl, hval⟩
            rw [hconj, hv_eq, hxState_var t i hi b rprev hrprev huprev_lt,
              hxState_var (t + 1) i hi b r hr (by omega)]
            split_ifs
            · rfl
            · apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro hrp
                rw [← hrprev_succ, hrp, Nat.mod_add_mod]
              · intro hrt
                dsimp only [rprev]; rw [hrt, ← Nat.mod_add_mod t (ps.getD i 2) 1]
                by_cases h1 : t % ps.getD i 2 + 1 < ps.getD i 2
                · rw [Nat.mod_eq_of_lt h1,
                    show t % ps.getD i 2 + 1 + ps.getD i 2 - 1 = t % ps.getD i 2 + ps.getD i 2
                      by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hLpos)]
                · have htmod : t % ps.getD i 2 + 1 = ps.getD i 2 := by
                    have := Nat.mod_lt t hLpos; omega
                  rw [htmod, Nat.mod_self, Nat.zero_add,
                    Nat.mod_eq_of_lt (by omega)]
                  omega
          · -- Vertex `v = clStart n ps j ℓ + r` in clause-literal cycle `M_{j, ℓ}`
            let r := v.val - clStart n ps j ℓ
            have hr : r < ps.getD (n + j) 2 := by omega
            have hv_eq : v = ⟨clStart n ps j ℓ + r, by omega⟩ := Fin.ext (by simp [r]; omega)
            have hLpos : 0 < ps.getD (n + j) 2 := hps_pos (n + j) (by omega)
            let rprev := (r + ps.getD (n + j) 2 - 1) % ps.getD (n + j) 2
            have hrprev : rprev < ps.getD (n + j) 2 := Nat.mod_lt _ hLpos
            have hrprev_succ : (rprev + 1) % ps.getD (n + j) 2 = r := by
              dsimp only [rprev]
              by_cases hr0 : r = 0
              · rw [hr0, Nat.zero_add,
                  Nat.mod_eq_of_lt (by omega : ps.getD (n + j) 2 - 1 < ps.getD (n + j) 2),
                  Nat.sub_add_cancel hLpos, Nat.mod_self]
              · rw [show r + ps.getD (n + j) 2 - 1 = (r - 1) + ps.getD (n + j) 2 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - 1 < ps.getD (n + j) 2),
                  show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]
            have huprev_lt : clStart n ps j ℓ + rprev < G.n := by
              have := (hcl_bounds j hj ℓ hℓ).2; change _ < plceTotalVerts n m ps; omega
            let lit := (ψ.getD j []).getD ℓ (0, true)
            have hlit_lt : lit.1 < n := hψ_var_lt j hj ℓ hℓ
            have hsL_lt : varStart ps lit.1 lit.2 < G.n := by
              have := hvar_le lit.1 hlit_lt lit.2
              have := (hcl_bounds 0 hm_pos 0 (by omega)).1
              have := (hcl_bounds 0 hm_pos 0 (by omega)).2
              have := hps_pos lit.1 (by omega)
              change _ < plceTotalVerts n m ps; omega
            have hcyc_in : D.Adj ⟨clStart n ps j ℓ + rprev, huprev_lt⟩ v := by
              change plceAdj n ψ ps _ _ = true
              rw [plceAdj_eq_true_iff]
              right; refine ⟨j, by omega, ℓ, hℓ, ?_⟩
              left; exact (cycleArc_eq_true_iff hLpos).mpr
                ⟨rprev, hrprev, rfl, by rw [hrprev_succ]; omega⟩
            have hin_cases : ∀ u : Fin G.n, D.Adj u v →
                u = ⟨clStart n ps j ℓ + rprev, huprev_lt⟩ ∨
                (r = 0 ∧ u = ⟨varStart ps lit.1 lit.2, hsL_lt⟩) := by
              intro u huv
              change plceAdj n ψ ps u.val v.val = true at huv
              rw [plceAdj_eq_true_iff] at huv
              rcases huv with ⟨i', hi', hca⟩ | ⟨j', hj', ℓ', hℓ', hca⟩
              · have hclb := hcl_bounds j hj ℓ hℓ
                rcases hca with hct | hcf
                · obtain ⟨q, hq, _, hv_q⟩ := (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hct
                  have := Nat.mod_lt (q + 1) (hps_pos i' (by omega))
                  have := hvar_le i' hi' true; omega
                · obtain ⟨q, hq, _, hv_q⟩ := (cycleArc_eq_true_iff (hps_pos i' (by omega))).mp hcf
                  have := Nat.mod_lt (q + 1) (hps_pos i' (by omega))
                  have := hvar_le i' hi' false; omega
              · rw [hψ_len] at hj'
                rcases hca with hc | hcr
                · left
                  obtain ⟨q, hq, hu_eq, hv_q⟩ :=
                    (cycleArc_eq_true_iff (hps_pos (n + j') (by omega))).mp hc
                  have hmodq := Nat.mod_lt (q + 1) (hps_pos (n + j') (by omega))
                  have heq : (j', ℓ') = (j, ℓ) := by
                    by_contra hne
                    rcases hcl_disj j' hj' ℓ' hℓ' j hj ℓ hℓ hne with hd | hd <;> omega
                  cases heq
                  apply Fin.ext; dsimp only; rw [hu_eq]
                  have hqmod : (q + 1) % ps.getD (n + j) 2 = r := by omega
                  have : q = rprev := by
                    dsimp only [rprev]; rw [← hqmod]
                    by_cases hq1 : q + 1 < ps.getD (n + j) 2
                    · rw [Nat.mod_eq_of_lt hq1,
                        show q + 1 + ps.getD (n + j) 2 - 1 = q + ps.getD (n + j) 2 by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt hq]
                    · have : q + 1 = ps.getD (n + j) 2 := by omega
                      rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                  rw [this]
                · right
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcr
                  have heq : (j', ℓ') = (j, ℓ) := by
                    by_contra hne
                    have := hps_pos (n + j') (by omega)
                    rcases hcl_disj j' hj' ℓ' hℓ' j hj ℓ hℓ hne with hd | hd <;> omega
                  cases heq
                  exact ⟨by omega, Fin.ext hcr.1⟩
            have hconj : conjunctiveFun D (xState t) v =
                xState t ⟨clStart n ps j ℓ + rprev, huprev_lt⟩ := by
              cases hval : xState t ⟨clStart n ps j ℓ + rprev, huprev_lt⟩ with
              | true =>
                rw [conjunctiveFun_eq_true]
                intro u huv
                rcases hin_cases u huv with rfl | ⟨hr0, rfl⟩
                · exact hval
                · -- Cross arc from `Λ_{lit.1, lit.2}`: if `σ lit.1 = lit.2`, `xState t` is `true`!
                  have hprev_val := hxState_cl t j hj ℓ hℓ rprev hrprev huprev_lt
                  rw [hval] at hprev_val
                  dsimp only at hprev_val
                  split_ifs at hprev_val with hsat
                  have hvar0 := hxState_var t lit.1 hlit_lt lit.2 0 (hps_pos lit.1 (by omega))
                    (by simpa only [Nat.add_zero] using hsL_lt)
                  have hfin0 : (⟨varStart ps lit.1 lit.2, hsL_lt⟩ : Fin G.n) =
                      ⟨varStart ps lit.1 lit.2 + 0, by simpa only [Nat.add_zero] using hsL_lt⟩ :=
                    Fin.ext (Nat.add_zero _).symm
                  rw [hfin0, hvar0]
                  change (if σ ((ψ.getD j []).getD ℓ (0, true)).1 =
                      ((ψ.getD j []).getD ℓ (0, true)).2 then true else _) = true
                  simp only [hsat, ↓reduceIte]
              | false =>
                rw [conjunctiveFun_eq_false]
                exact ⟨_, hcyc_in, hval⟩
            rw [hconj, hv_eq, hxState_cl t j hj ℓ hℓ rprev hrprev huprev_lt,
              hxState_cl (t + 1) j hj ℓ hℓ r hr (by omega)]
            dsimp only
            split_ifs
            · apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro hrp; rw [← hrprev_succ, hrp, Nat.mod_add_mod]
              · intro hrt
                dsimp only [rprev]; rw [hrt, ← Nat.mod_add_mod t (ps.getD (n + j) 2) 1]
                by_cases h1 : t % ps.getD (n + j) 2 + 1 < ps.getD (n + j) 2
                · rw [Nat.mod_eq_of_lt h1,
                    show t % ps.getD (n + j) 2 + 1 + ps.getD (n + j) 2 - 1 =
                      t % ps.getD (n + j) 2 + ps.getD (n + j) 2 by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hLpos)]
                · have htmod : t % ps.getD (n + j) 2 + 1 = ps.getD (n + j) 2 := by
                    have := Nat.mod_lt t hLpos; omega
                  rw [htmod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                  omega
            · rfl
        have hiter_x : ∀ t : ℕ, (conjunctiveFun D)^[t] (xState 0) = xState t := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', ih, hstep_x]
        -- Show `(conjunctiveFun D)^[t] (xState 0) = xState 0 ↔ k ∣ t`!
        have hper_iff : ∀ t : ℕ, (conjunctiveFun D)^[t] (xState 0) = xState 0 ↔ k ∣ t := by
          intro t
          rw [hiter_x, listProd_primes_dvd_iff hps_nd hps_all_prime t]
          constructor
          · intro ht p hp
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
            rw [hps_len] at hidx
            have hpeq : ps[idx] = ps.getD idx 2 := (List.getD_eq_getElem ps 2 (by omega)).symm
            rw [hpeq]
            by_cases hi : idx < n
            · let b := !σ idx
              have hs_lt : varStart ps idx b < G.n := by
                have := hvar_le idx hi b; have := (hcl_bounds 0 hm_pos 0 (by omega)).1
                have := (hcl_bounds 0 hm_pos 0 (by omega)).2
                have := hps_pos idx (by omega)
                change _ < plceTotalVerts n m ps; omega
              have hv0 := congrFun ht ⟨varStart ps idx b + 0, by simpa using hs_lt⟩
              rw [hxState_var t idx hi b 0 (hps_pos idx (by omega)),
                  hxState_var 0 idx hi b 0 (hps_pos idx (by omega))] at hv0
              have hne : σ idx ≠ b := by dsimp only [b]; cases σ idx <;> decide
              simp only [hne, ↓reduceIte, Nat.zero_mod, decide_true] at hv0
              exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true hv0).symm
            · let j := idx - n
              have hj : j < m := by omega
              have hcj : ψ[j]'(by omega) ∈ ψ := List.getElem_mem (by omega)
              have hcl_sat := (CNF.eval_eq_true_iff σ ψ).mp hσ _ hcj
              rw [Clause.eval_eq_true_iff] at hcl_sat
              obtain ⟨l, hl_mem, hlsat⟩ := hcl_sat
              obtain ⟨ℓ, hℓ_lt, rfl⟩ := List.getElem_of_mem hl_mem
              have hℓ : ℓ < 3 := by
                have := hψ_cl3 _ hcj; omega
              have hs_lt : clStart n ps j ℓ < G.n := by
                have := (hcl_bounds j hj ℓ hℓ).2
                have := hps_pos (n + j) (by omega)
                change _ < plceTotalVerts n m ps; omega
              have hv0 := congrFun ht ⟨clStart n ps j ℓ + 0, by simpa using hs_lt⟩
              rw [hxState_cl t j hj ℓ hℓ 0 (hps_pos (n + j) (by omega)),
                  hxState_cl 0 j hj ℓ hℓ 0 (hps_pos (n + j) (by omega))] at hv0
              have hlit_eq : (ψ.getD j []).getD ℓ (0, true) = ψ[j][ℓ] := by
                rw [List.getD_eq_getElem ψ [] (by omega), List.getD_eq_getElem _ _ hℓ_lt]
              dsimp only at hv0
              rw [hlit_eq, show n + j = idx by omega] at hv0
              simp only [hlsat, ↓reduceIte, Nat.zero_mod, decide_true] at hv0
              exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true hv0).symm
          · intro hdvd
            funext v
            have hdvd_get : ∀ r < n + m, ps.getD r 2 ∣ t := fun r hr => by
              rw [List.getD_eq_getElem ps 2 (by omega)]
              exact hdvd _ (List.getElem_mem _)
            rcases plce_partition v.isLt with ⟨i, hi, b, h1, h2⟩ | ⟨j, hj, ℓ, hℓ, h1, h2⟩
            · let r := v.val - varStart ps i b
              have hv_eq : v = ⟨varStart ps i b + r, by omega⟩ := Fin.ext (by simp [r]; omega)
              rw [hv_eq, hxState_var t i hi b r (by omega), hxState_var 0 i hi b r (by omega)]
              rw [Nat.mod_eq_zero_of_dvd (hdvd_get i (by omega)), Nat.zero_mod]
            · let r := v.val - clStart n ps j ℓ
              have hv_eq : v = ⟨clStart n ps j ℓ + r, by omega⟩ := Fin.ext (by simp [r]; omega)
              rw [hv_eq, hxState_cl t j hj ℓ hℓ r (by omega), hxState_cl 0 j hj ℓ hℓ r (by omega)]
              rw [Nat.mod_eq_zero_of_dvd (hdvd_get (n + j) (by omega)), Nat.zero_mod]
        refine ⟨hk_ge2, xState 0, mem_limitCycleSet_iff.mpr ⟨by omega, (hper_iff k).mpr dvd_rfl,
          fun r hr hrl hfr => ?_⟩⟩
        have := Nat.le_of_dvd hr ((hper_iff r).mp hfr)
        omega
  · -- Malformed formula: `¬(∀ c ∈ φ, c.length = 3)`
    rw [plceReduction_of_not_valid hvalid]
    exact ⟨fun h => absurd h plceNoInst_not_mem, fun ⟨h, _⟩ => absurd h hvalid⟩

/-- **Theorem (`thm:SLCE-NP`)**: `PLCE` is NP-complete. -/
theorem thm_PLCE_NPComplete : NPComplete (encPair encDigraph encNat) PLCE :=
  ⟨lemma_NP.1, ExactThreeSAT_npHard.trans
    ⟨plceReduction, computableInPolyTime_plceReduction,
      fun φ => (mem_PLCE_plceReduction_iff φ).symm⟩⟩

end Papers.arxiv_2203_11361
