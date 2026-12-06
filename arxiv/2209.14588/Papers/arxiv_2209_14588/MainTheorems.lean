module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Yetgin, Uğur Odabaşı, Sibel Özkan,
   "On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes", arXiv:2209.14588 (v1),
   https://arxiv.org/abs/2209.14588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14588.EvenConstructions
public import Papers.arxiv_2209_14588.OddCycles

import Papers.arxiv_2209_14588.EvenAppendix

/-!
# Small-Order Even Cases and Main Theorems for `arXiv:2209.14588v1`

This module completes the formalization of Section 3 (`main.tex:223–266`) and the main theorem
of Section 4 (`main.tex:317–324`) of Fatih Yetgin, Uğur Odabaşı, and Sibel Özkan, *On the Directed
Hamilton-Waterloo Problem with Two Cycle Sizes* (`arXiv:2209.14588v1`), building on
`EvenConstructions`, `EvenAppendix`, and `OddCycles`:

1. **Lemma 3.5 (, `main.tex:225–227`)**: complete solution to
   $\mathrm{HWP}^*(8; 4^r, 8^s) \iff r + s = 7$.
2. **Lemma 3.6 (, `main.tex:229–231`)**: complete solution to
   $\mathrm{HWP}^*(12; m^r, n^s) \iff r + s = 11$ for $(m, n) \in \{(4, 6), (4, 12), (6, 12)\}$.
3. **Lemma 3.7 (, `main.tex:233–248`)**: complete solution to
   $\mathrm{HWP}^*(16; m^r, n^s) \iff r + s = 15$ for $(m, n) \in \{(4, 16), (8, 16)\}$, including
   the constructive odd-`r` proof for `(8, 16)` decomposing $K_{16}^*$ into six
   $\overrightarrow{C}_8 \wr \overline{K}_2$ factors and one $\Gamma_8$ factor via Lemmas 3.3–3.4.
4. **Theorem 3.8 (`main.tex:250–265`)**: sufficiency for all `r, s ≥ 0` with `r + s + 1 = v` and
   `Nat.lcm m n ∣ v`, positive-multiplicity characterization (`0 < r` and `0 < s`), and full
   all-`(r, s)` characterization for `(m, n) ∈ evenCyclePairs`.
5. **Theorem 4.4 (`main.tex:317–324`)**: unified sufficiency, positive-multiplicity, and
   `lcm`-divisibility biconditionals across both `evenCyclePairs` (even `v`) and `oddCyclePairs`
   (odd `v`), together with joint non-vacuity witnesses in both parity branches.

## Main declarations

- `Papers.arxiv_2209_14588.lem_3_5_even_8`
- `Papers.arxiv_2209_14588.lem_3_6_even_12`
- `Papers.arxiv_2209_14588.lem_3_7_even_16`
- `Papers.arxiv_2209_14588.thm_3_8_even_sufficiency`
- `Papers.arxiv_2209_14588.thm_3_8_even_cycles_iff`
- `Papers.arxiv_2209_14588.thm_3_8_even_cycles_all_iff`
- `Papers.arxiv_2209_14588.thm_4_4_main_sufficiency`
- `Papers.arxiv_2209_14588.thm_4_4_main_pos_iff`
- `Papers.arxiv_2209_14588.thm_4_4_main_lcm_iff`
- `Papers.arxiv_2209_14588.nonvacuity_main_theorem_even_and_odd`

## Source correspondence

-  (`main.tex:225–227`): `lem_3_5_even_8`.
-  (`main.tex:229–231`): `lem_3_6_even_12`.
-  (`main.tex:233–248`): `lem_3_7_even_16`.
- Theorem 3.8 (`main.tex:250–265`): `thm_3_8_even_sufficiency`, `thm_3_8_even_cycles_iff`,
  `thm_3_8_even_cycles_all_iff`.
- Theorem 4.4 (`main.tex:317–324`): `thm_4_4_main_sufficiency`, `thm_4_4_main_pos_iff`,
  `thm_4_4_main_lcm_iff`, `nonvacuity_main_theorem_even_and_odd`.

## Formalization Notes

In `main.tex:250–253` (Theorem 3.8) and `main.tex:317–324` (Theorem 4.4), the unguarded
`"only if"` implication asserts `Nat.lcm m n ∣ v` without requiring `0 < r` and `0 < s` (see
`README.md#formalization-notes` and `Papers/arxiv_2209_14588/Errata.lean`); we prove full
unconditional sufficiency, the exact `(0 < r ∧ 0 < s)` biconditionals, and the exact all-`(r, s)`
characterizations. Moreover, the explicit order-`15` certificates resolve all four previously open
cases at `v = 15`, removing the `"except possibly"` caveats in Theorem 4.4.
-/

public section

open Finset Function

namespace Papers.arxiv_2209_14588

/-! ### 1. Auxiliary Helpers for `r = 0`, `s = 0`, and Parameter Sets -/

private lemma hasDirectedHWP_even_zero_left {v m n : ℕ} (hv : 2 ≤ v) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hn_even : Even n) (hdvd : n ∣ v)
    (hnot4 : (n, v / n) ≠ (4, 1)) (hnot6 : (n, v / n) ≠ (6, 1)) :
    HasDirectedHWP v m 0 n (v - 1) := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp at hv
  have hdiv : n * k / n = k := Nat.mul_div_cancel_left k (by omega)
  rw [hdiv] at hnot4 hnot6
  have hop : HasDirectedOP n k :=
    (thm_1_1_directed_oberwolfach hk (Or.inl ⟨hn, hn_even⟩)).mpr ⟨hnot4, hnot6⟩
  exact hasDirectedHWP_of_hasDirectedOP_right hm hop

private lemma hasDirectedHWP_even_zero_right {v m n : ℕ} (hv : 2 ≤ v) (hm : 2 ≤ m)
    (hm_even : Even m) (hn : 2 ≤ n) (hdvd : m ∣ v)
    (hnot4 : (m, v / m) ≠ (4, 1)) (hnot6 : (m, v / m) ≠ (6, 1)) :
    HasDirectedHWP v m (v - 1) n 0 :=
  (hasDirectedHWP_even_zero_left hv hn hm hm_even hdvd hnot4 hnot6).symm

private lemma evenCyclePairs_props {m n : ℕ} (hpair : (m, n) ∈ evenCyclePairs) :
    4 ≤ m ∧ 4 ≤ n ∧ Even m ∧ Even n ∧ 4 ≤ Nat.lcm m n ∧ Even (Nat.lcm m n) := by
  rw [mem_evenCyclePairs_iff] at hpair
  rcases hpair with h | h | h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### 2. Lemmas 3.5 and 3.6: Small-Order Base Cases (`v = 8, 12`) -/

/-- **Lemma 3.5 (, `main.tex:225–227`)**:
for all nonnegative integers `r, s`, $\mathrm{HWP}^*(8; 4^r, 8^s)$ has a solution if and only if
`r + s = 7`. -/
theorem lem_3_5_even_8 {r s : ℕ} :
    HasDirectedHWP 8 4 r 8 s ↔ r + s = 7 := by
  refine ⟨fun h ↦ ?_, fun hrs ↦ ?_⟩
  · have hnec := (lem_1_2_necessary h).2.2
    omega
  · by_cases hr0 : r = 0
    · subst hr0
      have hs7 : s = 7 := by omega
      subst hs7
      exact hasDirectedHWP_even_zero_left (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · by_cases hs0 : s = 0
      · subst hs0
        have hr7 : r = 7 := by omega
        subst hr7
        exact hasDirectedHWP_even_zero_right (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact hasDirectedHWP_8_4_8_pos (by omega) (by omega) hrs

/-- **Lemma 3.6 (, `main.tex:229–231`)**:
for `(m, n) ∈ {(4, 6), (4, 12), (6, 12)}` and all nonnegative integers `r, s`,
$\mathrm{HWP}^*(12; m^r, n^s)$ has a solution if and only if `r + s = 11`. -/
theorem lem_3_6_even_12 {m n r s : ℕ}
    (hpair : (m, n) ∈ ({(4, 6), (4, 12), (6, 12)} : Set (ℕ × ℕ))) :
    HasDirectedHWP 12 m r n s ↔ r + s = 11 := by
  refine ⟨fun h ↦ ?_, fun hrs ↦ ?_⟩
  · have hnec := (lem_1_2_necessary h).2.2
    omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    rcases hpair with hEq | hEq | hEq <;> rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    · by_cases hr0 : r = 0
      · subst hr0
        have hs11 : s = 11 := by omega
        subst hs11
        exact hasDirectedHWP_even_zero_left (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · by_cases hs0 : s = 0
        · subst hs0
          have hr11 : r = 11 := by omega
          subst hr11
          exact hasDirectedHWP_even_zero_right (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact hasDirectedHWP_12_4_6_pos (by omega) (by omega) hrs
    · by_cases hr0 : r = 0
      · subst hr0
        have hs11 : s = 11 := by omega
        subst hs11
        exact hasDirectedHWP_even_zero_left (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · by_cases hs0 : s = 0
        · subst hs0
          have hr11 : r = 11 := by omega
          subst hr11
          exact hasDirectedHWP_even_zero_right (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact hasDirectedHWP_12_4_12_pos (by omega) (by omega) hrs
    · by_cases hr0 : r = 0
      · subst hr0
        have hs11 : s = 11 := by omega
        subst hs11
        exact hasDirectedHWP_even_zero_left (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · by_cases hs0 : s = 0
        · subst hs0
          have hr11 : r = 11 := by omega
          subst hr11
          exact hasDirectedHWP_even_zero_right (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact hasDirectedHWP_12_6_12_pos (by omega) (by omega) hrs

/-! ### 3. Lemma 3.7: Order-16 Construction and Certificates (`v = 16`) -/

private lemma iso_directedCycle_of_isDirectedCycleFactor {D F : Digraph (Fin 8)}
    (hF : D.IsDirectedCycleFactor 8 F) :
    Nonempty (F.Iso (Digraph.directedCycle 8)) := by
  rcases (Digraph.isHFactor_iff.mp (Digraph.isDirectedCycleFactor_iff.mp hF).2) with
    ⟨-, P, ⟨S, hSP⟩, -, -, -, hiso⟩
  rcases hiso S hSP with ⟨φ⟩
  have hS_univ : S = Set.univ := by
    classical
    have hS_card : Fintype.card S = 8 := by
      rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
    have hsub : S.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hcard_eq : S.toFinset.card = (Finset.univ : Finset (Fin 8)).card := by
      rw [Set.toFinset_card, hS_card, Finset.card_univ, Fintype.card_fin]
    have hfin_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    ext x
    have hx : x ∈ S.toFinset := hfin_eq ▸ Finset.mem_univ x
    simpa using hx
  let ψ : Fin 8 ≃ S :=
    { toFun := fun i ↦ ⟨i, hS_univ ▸ Set.mem_univ i⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hψ_iso : F.Iso (F.induce S) :=
    { toEquiv := ψ
      map_rel_iff' := fun {a b} ↦ Digraph.induce_adj }
  exact ⟨hψ_iso.trans φ⟩

private def lexProd_bot_iso_congr {U₁ U₂ W : Type*} {G₁ : Digraph U₁} {G₂ : Digraph U₂}
    (e : G₁.Iso G₂) :
    (G₁.lexProd (⊥ : Digraph W)).Iso (G₂.lexProd (⊥ : Digraph W)) :=
  Digraph.Iso.lexProdCongr e (RelIso.refl _)

private lemma directedCycle_iso_disjoint_factor_gamma {C₀ : Digraph (Fin 8)}
    (hC₀ : (completeSymmDigraph 8).IsDirectedCycleFactor 8 C₀) :
    Nonempty ((C₀.lexProd (⊥ : Digraph (Fin 2)) ⊔
      Digraph.disjointCopies (Fin 8) (completeSymmDigraph 2)).Iso (gammaDigraph 8)) := by
  obtain ⟨φ⟩ := iso_directedCycle_of_isDirectedCycleFactor hC₀
  have hφ_adj : ∀ x y : Fin 8, (Digraph.directedCycle 8).Adj (φ x) (φ y) ↔ C₀.Adj x y :=
    fun x y ↦ φ.map_rel_iff
  have hφ_inj : ∀ x y : Fin 8, φ x = φ y ↔ x = y := fun x y ↦ φ.injective.eq_iff
  let e : (Fin 8 × Fin 2) ≃ (Fin 8 × Fin 2) :=
    { toFun := fun p ↦ (φ p.1, p.2)
      invFun := fun q ↦ (φ.symm q.1, q.2)
      left_inv := fun ⟨u, b⟩ ↦ Prod.ext (φ.symm_apply_apply u) rfl
      right_inv := fun ⟨v, b⟩ ↦ Prod.ext (φ.apply_symm_apply v) rfl }
  refine ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
      change (gammaDigraph 8).Adj (φ u₁, b₁) (φ u₂, b₂) ↔
        (C₀.lexProd (⊥ : Digraph (Fin 2)) ⊔
          Digraph.disjointCopies (Fin 8) (completeSymmDigraph 2)).Adj (u₁, b₁) (u₂, b₂)
      simp only [Digraph.sup_adj, Digraph.lexProd_adj, Digraph.bot_adj, and_false, or_false,
        Digraph.disjointCopies_adj, gammaDigraph_adj, hφ_inj, completeSymmDigraph_adj]
      exact or_congr (by simpa [Digraph.directedCycle_adj] using hφ_adj u₁ u₂) Iff.rfl
  }⟩

private lemma hasDirectedHWP_16_8_16_odd {r s : ℕ} (hr_odd : Odd r) (hs_pos : 0 < s)
    (hrs : r + s = 15) :
    HasDirectedHWP 16 8 r 16 s := by
  obtain ⟨r₀, rfl⟩ := hr_odd
  have hr₀_le : r₀ ≤ 6 := by omega
  set s₀ := 6 - r₀
  have hrs₀ : r₀ + s₀ = 6 := by omega
  have hs_eq : s = 2 * s₀ + 2 := by omega
  have hop8 : HasDirectedOP 8 1 :=
    (thm_1_1_directed_oberwolfach (by decide : 1 ≤ 1)
      (Or.inl ⟨by decide, by decide⟩)).mpr ⟨by decide, by decide⟩
  have hcf8 : (completeSymmDigraph 8).HasDirectedCycleFactorization 8 :=
    (hasDirectedOP_iff.mp hop8).2.2
  have hdeg8 : ∀ x : Fin 8, (completeSymmDigraph 8).outDegree x = 7 :=
    outDegree_completeSymmDigraph (by decide)
  obtain ⟨-, C, hC_decomp, hC_fac⟩ := hcf8.exists_fin_of_outDegree hdeg8
  have hprod :
      ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsArcDecomposition
        (Bool.rec (Digraph.disjointCopies (Fin 8) (completeSymmDigraph 2))
          ((completeSymmDigraph 8).lexProd (⊥ : Digraph (Fin 2)))) := by
    simpa only [← completeSymmDigraph_def] using
      Digraph.isArcDecomposition_complete_prod (Fin 8) (Fin 2)
  have hW_decomp :
      ((completeSymmDigraph 8).lexProd (⊥ : Digraph (Fin 2))).IsArcDecomposition
        (fun i : Fin 7 ↦ (C i).lexProd (⊥ : Digraph (Fin 2))) :=
    hC_decomp.lexProd_bot (Fin 2)
  let GΓ : Digraph (Fin 8 × Fin 2) :=
    (C 0).lexProd (⊥ : Digraph (Fin 2)) ⊔ Digraph.disjointCopies (Fin 8) (completeSymmDigraph 2)
  let Wrem : Fin 6 → Digraph (Fin 8 × Fin 2) :=
    fun j ↦ (C ⟨j.val + 1, by omega⟩).lexProd (⊥ : Digraph (Fin 2))
  let Gfam : Option (Fin 6) → Digraph (Fin 8 × Fin 2) :=
    Option.rec GΓ Wrem
  have hGfam_decomp : ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsArcDecomposition Gfam := by
    refine Digraph.isArcDecomposition_iff.mpr ⟨fun a b hab ↦ ?_, ?_⟩
    · dsimp only
      rw [disjoint_iff]
      ext p q
      simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
      rintro ⟨ha, hb⟩
      have hW_disj : ∀ {i₁ i₂ : Fin 7}, i₁ ≠ i₂ →
          Disjoint ((C i₁).lexProd (⊥ : Digraph (Fin 2))) ((C i₂).lexProd (⊥ : Digraph (Fin 2))) :=
        fun hne ↦ hW_decomp.pairwise_disjoint hne
      have hK_disj : Disjoint (Digraph.disjointCopies (Fin 8) (completeSymmDigraph 2))
          ((completeSymmDigraph 8).lexProd (⊥ : Digraph (Fin 2))) :=
        hprod.pairwise_disjoint (by decide : false ≠ true)
      have hdisj_copy : ∀ {i : Fin 7} {p q : Fin 8 × Fin 2},
          ((C i).lexProd (⊥ : Digraph (Fin 2))).Adj p q →
          (Digraph.disjointCopies (Fin 8) (completeSymmDigraph 2)).Adj p q → False := by
        intro i p q hci hcopy
        have hci' : ((completeSymmDigraph 8).lexProd (⊥ : Digraph (Fin 2))).Adj p q :=
          (hW_decomp.le i) hci
        have hinf : (Digraph.disjointCopies (Fin 8) (completeSymmDigraph 2) ⊓
            ((completeSymmDigraph 8).lexProd (⊥ : Digraph (Fin 2)))).Adj p q := ⟨hcopy, hci'⟩
        rw [hK_disj.eq_bot] at hinf
        exact hinf
      have hdisj_W : ∀ {i₁ i₂ : Fin 7} {p q : Fin 8 × Fin 2}, i₁ ≠ i₂ →
          ((C i₁).lexProd (⊥ : Digraph (Fin 2))).Adj p q →
          ((C i₂).lexProd (⊥ : Digraph (Fin 2))).Adj p q → False := by
        intro i₁ i₂ p q hne h₁ h₂
        have hinf : (((C i₁).lexProd (⊥ : Digraph (Fin 2))) ⊓
            ((C i₂).lexProd (⊥ : Digraph (Fin 2)))).Adj p q := ⟨h₁, h₂⟩
        rw [(hW_disj hne).eq_bot] at hinf
        exact hinf
      cases a with
      | none =>
        cases b with
        | none => exact hab rfl
        | some j =>
          rcases ha with ha_c | ha_d
          · have hne : (0 : Fin 7) ≠ ⟨j.val + 1, by omega⟩ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            exact hdisj_W hne ha_c hb
          · exact hdisj_copy hb ha_d
      | some i =>
        cases b with
        | none =>
          rcases hb with hb_c | hb_d
          · have hne : (⟨i.val + 1, by omega⟩ : Fin 7) ≠ 0 :=
              Fin.ne_of_val_ne (by dsimp; omega)
            exact hdisj_W hne ha hb_c
          · exact hdisj_copy ha hb_d
        | some j =>
          have hne : (⟨i.val + 1, by omega⟩ : Fin 7) ≠ ⟨j.val + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; intro heq; exact hab (congrArg some (Fin.ext (by omega))))
          exact hdisj_W hne ha hb
    · ext p q
      simp only [Digraph.iSup_adj]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hpq ↦ ?_⟩
      · cases k with
        | none =>
          rcases hk with h0 | hd
          · exact hprod.le true ((hW_decomp.le 0) h0)
          · exact hprod.le false hd
        | some j =>
          exact hprod.le true ((hW_decomp.le ⟨j.val + 1, by omega⟩) hk)
      · rcases hprod.adj_iff.mp hpq with ⟨b, hb⟩
        cases b
        · exact ⟨none, Or.inr hb⟩
        · obtain ⟨i, hi⟩ := hW_decomp.adj_iff.mp hb
          by_cases hi0 : i = 0
          · subst hi0
            exact ⟨none, Or.inl hi⟩
          · have hi0' : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
            refine ⟨some ⟨i.val - 1, by omega⟩, ?_⟩
            have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin 7) = i :=
              Fin.ext (by dsimp; omega)
            simpa [Gfam, Wrem, hi_eq] using hi
  have hm8 : 2 ≤ 8 := by decide
  have hm8_even : Even 8 := by decide
  obtain ⟨FmΓ, F2mΓ, hΓ_decomp, hΓ_m, hΓ_2m⟩ := lem_3_4_gamma_decomposition hm8
  obtain ⟨φΓ⟩ := directedCycle_iso_disjoint_factor_gamma (hC_fac 0)
  let Γ_m : Fin 1 → Digraph (Fin 8 × Fin 2) := fun i ↦ (FmΓ i).mapEquiv φΓ.symm.toEquiv
  let Γ_2m : Fin 2 → Digraph (Fin 8 × Fin 2) := fun j ↦ (F2mΓ j).mapEquiv φΓ.symm.toEquiv
  have hΓ_sum : Sum.elim Γ_m Γ_2m = fun z ↦ (Sum.elim FmΓ F2mΓ z).mapEquiv φΓ.symm.toEquiv := by
    funext z; rcases z with i | j <;> rfl
  have hGΓ_decomp : GΓ.IsArcDecomposition (Sum.elim Γ_m Γ_2m) := by
    rw [hΓ_sum]
    exact hΓ_decomp.congr φΓ.symm
  have hGΓ_m : ∀ i, GΓ.IsDirectedCycleFactor 8 (Γ_m i) := fun i ↦ (hΓ_m i).congr φΓ.symm
  have hGΓ_2m : ∀ j, GΓ.IsDirectedCycleFactor 16 (Γ_2m j) := fun j ↦ (hΓ_2m j).congr φΓ.symm
  obtain ⟨W₁, W₂, hWm_decomp, hWm_1, hWm_2⟩ := lem_3_3_wreath_cycle_m_decomposition hm8 hm8_even
  obtain ⟨W₃, W₄, hW2m_decomp, hW2m_1, hW2m_2⟩ :=
    lem_3_3_wreath_cycle_two_m_decomposition hm8 hm8_even
  have hW_split : ∀ (j : Fin 6) (c : Bool),
      ∃ H₁ H₂ : Digraph (Fin 8 × Fin 2),
        (Wrem j).IsArcDecomposition (Bool.rec H₁ H₂) ∧
        (Wrem j).IsDirectedCycleFactor (if c then 8 else 16) H₁ ∧
        (Wrem j).IsDirectedCycleFactor (if c then 8 else 16) H₂ := by
    intro j c
    obtain ⟨ψ⟩ := iso_directedCycle_of_isDirectedCycleFactor (hC_fac ⟨j.val + 1, by omega⟩)
    have hψW : (Wrem j).Iso ((Digraph.directedCycle 8).lexProd (⊥ : Digraph (Fin 2))) :=
      lexProd_bot_iso_congr ψ
    cases c
    · refine ⟨W₃.mapEquiv hψW.symm.toEquiv, W₄.mapEquiv hψW.symm.toEquiv, ?_,
        (hW2m_1).congr hψW.symm, (hW2m_2).congr hψW.symm⟩
      have hrec : (Bool.rec (W₃.mapEquiv hψW.symm.toEquiv) (W₄.mapEquiv hψW.symm.toEquiv) :
            Bool → Digraph (Fin 8 × Fin 2)) =
          fun b ↦ ((Bool.rec W₃ W₄ : Bool → Digraph (Fin 8 × Fin 2)) b).mapEquiv
            hψW.symm.toEquiv := by
        funext b; cases b <;> rfl
      rw [hrec]
      exact hW2m_decomp.congr hψW.symm
    · refine ⟨W₁.mapEquiv hψW.symm.toEquiv, W₂.mapEquiv hψW.symm.toEquiv, ?_,
        (hWm_1).congr hψW.symm, (hWm_2).congr hψW.symm⟩
      have hrec : (Bool.rec (W₁.mapEquiv hψW.symm.toEquiv) (W₂.mapEquiv hψW.symm.toEquiv) :
            Bool → Digraph (Fin 8 × Fin 2)) =
          fun b ↦ ((Bool.rec W₁ W₂ : Bool → Digraph (Fin 8 × Fin 2)) b).mapEquiv
            hψW.symm.toEquiv := by
        funext b; cases b <;> rfl
      rw [hrec]
      exact hWm_decomp.congr hψW.symm
  let col : Fin 6 → Bool := fun j ↦ decide (j.val < r₀)
  choose H₁ H₂ hH_decomp hH₁ hH₂ using fun j : Fin 6 ↦ hW_split j (col j)
  let subIdx : Option (Fin 6) → Type := Option.rec (Fin 1 ⊕ Fin 2) (fun _ ↦ Bool)
  let subFam : (k : Option (Fin 6)) → subIdx k → Digraph (Fin 8 × Fin 2) :=
    fun k ↦ match k with
    | none => Sum.elim Γ_m Γ_2m
    | some j => Bool.rec (H₁ j) (H₂ j)
  have hsub_decomp :
      ∀ k, (Gfam k).IsArcDecomposition (subFam k) := fun k ↦ by
    cases k with
    | none => exact hGΓ_decomp
    | some j => exact hH_decomp j
  have hsigma : ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsArcDecomposition
      (fun p : Σ k, subIdx k ↦ subFam p.1 p.2) :=
    hGfam_decomp.sigma hsub_decomp
  have h_r0 : (Finset.univ.filter (fun j : Fin 6 ↦ col j = true)).card = r₀ := by
    have hfilt : Finset.univ.filter (fun j : Fin 6 ↦ col j = true) =
        Finset.univ.filter (fun j : Fin 6 ↦ j.val < r₀) := by
      ext j; simp [col]
    rw [hfilt]
    have hcard : ∀ (k : ℕ) (hk : k ≤ 6),
        (Finset.univ.filter (fun j : Fin 6 ↦ j.val < k)).card = k := by
      intro k hk
      let f : Fin k ↪ Fin 6 := ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
      have heq : Finset.univ.filter (fun j : Fin 6 ↦ j.val < k) = Finset.map f Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hcard r₀ hr₀_le
  have h_s0 : (Finset.univ.filter (fun j : Fin 6 ↦ col j = false)).card = s₀ := by
    have hsum := Finset.card_filter_add_card_filter_not
      (p := fun j : Fin 6 ↦ col j = true) (s := Finset.univ)
    have hfalse : Finset.univ.filter (fun j : Fin 6 ↦ ¬ (col j = true)) =
        Finset.univ.filter (fun j : Fin 6 ↦ col j = false) := by
      ext j; simp
    rw [hfalse, h_r0, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  let posPairs := { p : Fin 6 × Bool // col p.1 = true }
  let negPairs := { p : Fin 6 × Bool // col p.1 = false }
  have hcard_pos : Fintype.card posPairs = 2 * r₀ := by
    have ePos : posPairs ≃ { j : Fin 6 // col j = true } × Bool :=
      { toFun := fun ⟨⟨j, b⟩, hj⟩ ↦ (⟨j, hj⟩, b)
        invFun := fun ⟨⟨j, hj⟩, b⟩ ↦ ⟨⟨j, b⟩, hj⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr ePos, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype,
      h_r0, Nat.mul_comm]
  have hcard_neg : Fintype.card negPairs = 2 * s₀ := by
    have eNeg : negPairs ≃ { j : Fin 6 // col j = false } × Bool :=
      { toFun := fun ⟨⟨j, b⟩, hj⟩ ↦ (⟨j, hj⟩, b)
        invFun := fun ⟨⟨j, hj⟩, b⟩ ↦ ⟨⟨j, b⟩, hj⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eNeg, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype,
      h_s0, Nat.mul_comm]
  let idxM := Fin 1 ⊕ posPairs
  let idxN := Fin 2 ⊕ negPairs
  have hcard_M : Fintype.card idxM = 2 * r₀ + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard_pos, Nat.add_comm]
  have hcard_N : Fintype.card idxN = s := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard_neg, Nat.add_comm, hs_eq]
  let eAll : idxM ⊕ idxN ≃ Σ k, subIdx k :=
    { toFun := Sum.elim
        (Sum.elim (fun i ↦ ⟨none, Sum.inl i⟩) (fun ⟨⟨j, b⟩, _⟩ ↦ ⟨some j, b⟩))
        (Sum.elim (fun j ↦ ⟨none, Sum.inr j⟩) (fun ⟨⟨j, b⟩, _⟩ ↦ ⟨some j, b⟩))
      invFun := fun p ↦ match p with
        | ⟨none, Sum.inl i⟩ => Sum.inl (Sum.inl i)
        | ⟨none, Sum.inr j⟩ => Sum.inr (Sum.inl j)
        | ⟨some j, b⟩ =>
          if hj : col j = true then Sum.inl (Sum.inr ⟨(j, b), hj⟩)
          else Sum.inr (Sum.inr ⟨(j, b), Bool.eq_false_iff.mpr hj⟩)
      left_inv := fun z ↦ by
        rcases z with (i | ⟨⟨j, b⟩, hj⟩) | (j | ⟨⟨j, b⟩, hj⟩)
        · rfl
        · simp [hj]
        · rfl
        · have hj' : col j ≠ true := by simp [hj]
          simp [hj']
      right_inv := fun p ↦ by
        rcases p with ⟨k, z⟩
        cases k with
        | none =>
          cases z <;> rfl
        | some j =>
          by_cases hj : col j = true <;> simp [hj] }
  let eIdx : Fin (2 * r₀ + 1) ⊕ Fin s ≃ Σ k, subIdx k :=
    ((Fintype.equivFinOfCardEq hcard_M).symm.sumCongr
      (Fintype.equivFinOfCardEq hcard_N).symm).trans eAll
  let Fm_prod : Fin (2 * r₀ + 1) → Digraph (Fin 8 × Fin 2) := fun i ↦
    subFam (eIdx (Sum.inl i)).1 (eIdx (Sum.inl i)).2
  let Fn_prod : Fin s → Digraph (Fin 8 × Fin 2) := fun j ↦
    subFam (eIdx (Sum.inr j)).1 (eIdx (Sum.inr j)).2
  have hSum_prod : Sum.elim Fm_prod Fn_prod =
      (fun p : Σ k, subIdx k ↦ subFam p.1 p.2) ∘ eIdx := by
    funext z; cases z <;> rfl
  have hdecomp_prod :
      ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsArcDecomposition
        (Sum.elim Fm_prod Fn_prod) := by
    rw [hSum_prod]
    exact hsigma.comp_equiv eIdx
  have hsubM : ∀ x : idxM, ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsDirectedCycleFactor 8
      (subFam (eAll (Sum.inl x)).1 (eAll (Sum.inl x)).2) := by
    rintro (a | ⟨⟨j, b⟩, hj⟩)
    · exact (hGΓ_m a).mono (hGfam_decomp.le none)
    · cases b
      · exact ((by simpa [hj] using hH₁ j) :
          (Gfam (some j)).IsDirectedCycleFactor 8 (H₁ j)).mono (hGfam_decomp.le (some j))
      · exact ((by simpa [hj] using hH₂ j) :
          (Gfam (some j)).IsDirectedCycleFactor 8 (H₂ j)).mono (hGfam_decomp.le (some j))
  have hsubN : ∀ x : idxN, ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsDirectedCycleFactor 16
      (subFam (eAll (Sum.inr x)).1 (eAll (Sum.inr x)).2) := by
    rintro (a | ⟨⟨k, b⟩, hk⟩)
    · exact (hGΓ_2m a).mono (hGfam_decomp.le none)
    · cases b
      · exact ((by simpa [hk] using hH₁ k) :
          (Gfam (some k)).IsDirectedCycleFactor 16 (H₁ k)).mono (hGfam_decomp.le (some k))
      · exact ((by simpa [hk] using hH₂ k) :
          (Gfam (some k)).IsDirectedCycleFactor 16 (H₂ k)).mono (hGfam_decomp.le (some k))
  have hFm_prod : ∀ i, ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsDirectedCycleFactor 8
      (Fm_prod i) := fun i ↦ hsubM ((Fintype.equivFinOfCardEq hcard_M).symm i)
  have hFn_prod : ∀ j, ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).IsDirectedCycleFactor 16
      (Fn_prod j) := fun j ↦ hsubN ((Fintype.equivFinOfCardEq hcard_N).symm j)
  have htwo_prod :
      ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).HasTwoDirectedCycleFactorization
        8 (2 * r₀ + 1) 16 s :=
    Digraph.hasTwoDirectedCycleFactorization_iff.mpr
      ⟨by decide, by decide, Fm_prod, Fn_prod, hdecomp_prod, hFm_prod, hFn_prod⟩
  let iso16 : ((⊤ : SimpleGraph (Fin 8 × Fin 2)).toDigraph).Iso (completeSymmDigraph 16) :=
    { toEquiv := finProdFinEquiv
      map_rel_iff' := by simp [finProdFinEquiv.injective.eq_iff] }
  exact hasDirectedHWP_iff.mpr
    ⟨by decide, iso16.hasTwoDirectedCycleFactorization_iff.mp htwo_prod⟩

/-- **Lemma 3.7 (, `main.tex:233–248`)**:
for `(m, n) ∈ {(4, 16), (8, 16)}` and all nonnegative integers `r, s`,
$\mathrm{HWP}^*(16; m^r, n^s)$ has a solution if and only if `r + s = 15`. -/
theorem lem_3_7_even_16 {m n r s : ℕ}
    (hpair : (m, n) ∈ ({(4, 16), (8, 16)} : Set (ℕ × ℕ))) :
    HasDirectedHWP 16 m r n s ↔ r + s = 15 := by
  refine ⟨fun h ↦ ?_, fun hrs ↦ ?_⟩
  · have hnec := (lem_1_2_necessary h).2.2
    omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    rcases hpair with hEq | hEq <;> rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    · by_cases hr0 : r = 0
      · subst hr0
        have hs15 : s = 15 := by omega
        subst hs15
        exact hasDirectedHWP_even_zero_left (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · by_cases hs0 : s = 0
        · subst hs0
          have hr15 : r = 15 := by omega
          subst hr15
          exact hasDirectedHWP_even_zero_right (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact hasDirectedHWP_16_4_16_pos (by omega) (by omega) hrs
    · by_cases hr0 : r = 0
      · subst hr0
        have hs15 : s = 15 := by omega
        subst hs15
        exact hasDirectedHWP_even_zero_left (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · by_cases hs0 : s = 0
        · subst hs0
          have hr15 : r = 15 := by omega
          subst hr15
          exact hasDirectedHWP_even_zero_right (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · by_cases hr_even : Even r
          · exact hasDirectedHWP_16_8_16_even_pos (by omega) (by omega) hr_even hrs
          · exact hasDirectedHWP_16_8_16_odd (Nat.not_even_iff_odd.mp hr_even) (by omega) hrs

/-! ### 4. Theorem 3.8: Main Theorem for Even Cycle Sizes (`main.tex:250–265`) -/

/-- **Theorem 3.8, sufficiency (`main.tex:250–265`)**:
for `(m, n) ∈ {(4, 6), (4, 8), (4, 12), (4, 16), (6, 12), (8, 16)}` and all nonnegative integers
`v, r, s` satisfying `r + s + 1 = v` and `Nat.lcm m n ∣ v`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a
solution. -/
theorem thm_3_8_even_sufficiency {v m n r s : ℕ} (hpair : (m, n) ∈ evenCyclePairs)
    (hrs : r + s + 1 = v) (hdiv : Nat.lcm m n ∣ v) :
    HasDirectedHWP v m r n s := by
  obtain ⟨hm4, hn4, hm_even, hn_even, -, -⟩ := evenCyclePairs_props hpair
  rcases hdiv with ⟨x, rfl⟩
  have hbase : ∀ r' s' : ℕ, r' + s' + 1 = Nat.lcm m n →
      HasDirectedHWP (Nat.lcm m n) m r' n s' := by
    intro r' s' hrs'
    rw [mem_evenCyclePairs_iff] at hpair
    rcases hpair with h | h | h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact (lem_3_6_even_12 (by simp : (4, 6) ∈ ({(4, 6), (4, 12), (6, 12)} : Set (ℕ × ℕ)))).mpr
        (by simpa [show Nat.lcm 4 6 = 12 by decide] using hrs')
    · exact lem_3_5_even_8.mpr (by simpa [show Nat.lcm 4 8 = 8 by decide] using hrs')
    · exact (lem_3_6_even_12 (by simp : (4, 12) ∈ ({(4, 6), (4, 12), (6, 12)} : Set (ℕ × ℕ)))).mpr
        (by simpa [show Nat.lcm 4 12 = 12 by decide] using hrs')
    · exact (lem_3_7_even_16 (by simp : (4, 16) ∈ ({(4, 16), (8, 16)} : Set (ℕ × ℕ)))).mpr
        (by simpa [show Nat.lcm 4 16 = 16 by decide] using hrs')
    · exact (lem_3_6_even_12 (by simp : (6, 12) ∈ ({(4, 6), (4, 12), (6, 12)} : Set (ℕ × ℕ)))).mpr
        (by simpa [show Nat.lcm 6 12 = 12 by decide] using hrs')
    · exact (lem_3_7_even_16 (by simp : (8, 16) ∈ ({(4, 16), (8, 16)} : Set (ℕ × ℕ)))).mpr
        (by simpa [show Nat.lcm 8 16 = 16 by decide] using hrs')
  exact lem_3_2_even_main_construction hm4 hn4 hm_even hn_even hbase hrs

/-- **Theorem 3.8, positive-multiplicity characterization (`main.tex:250–265`)**:
for `(m, n) ∈ evenCyclePairs` and `0 < r`, `0 < s`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution
if and only if `r + s + 1 = v` and `Nat.lcm m n ∣ v`. -/
theorem thm_3_8_even_cycles_iff {v m n r s : ℕ} (hpair : (m, n) ∈ evenCyclePairs)
    (hr : 0 < r) (hs : 0 < s) :
    HasDirectedHWP v m r n s ↔ r + s + 1 = v ∧ Nat.lcm m n ∣ v := by
  refine ⟨fun h ↦ ?_, fun ⟨hrs, hdiv⟩ ↦ thm_3_8_even_sufficiency hpair hrs hdiv⟩
  obtain ⟨hm_dvd, hn_dvd, hrs⟩ := lem_1_2_necessary h
  exact ⟨hrs, Nat.lcm_dvd (hm_dvd hr) (hn_dvd hs)⟩

/-- **Theorem 3.8, complete all-`(r, s)` characterization (`main.tex:250–265`, including `r = 0`
and `s = 0`)**:
for `(m, n) ∈ evenCyclePairs` and all nonnegative integers `v, r, s`,
$\mathrm{HWP}^*(v; m^r, n^s)$ has a solution if and only if `2 ≤ v`, `r + s + 1 = v`,
`0 < r → m ∣ v`, `0 < s → n ∣ v`, and `(m, v / m) ∉ {(4, 1), (6, 1)}` when `s = 0`
(respectively, `(n, v / n) ∉ {(4, 1), (6, 1)}` when `r = 0`). -/
theorem thm_3_8_even_cycles_all_iff {v m n r s : ℕ} (hpair : (m, n) ∈ evenCyclePairs) :
    HasDirectedHWP v m r n s ↔
      2 ≤ v ∧ r + s + 1 = v ∧ (0 < r → m ∣ v) ∧ (0 < s → n ∣ v) ∧
        (s = 0 → (m, v / m) ≠ (4, 1) ∧ (m, v / m) ≠ (6, 1)) ∧
        (r = 0 → (n, v / n) ≠ (4, 1) ∧ (n, v / n) ≠ (6, 1)) := by
  obtain ⟨hm4, hn4, hm_even, hn_even, -, -⟩ := evenCyclePairs_props hpair
  refine ⟨fun h ↦ ?_, fun ⟨hv2, hrs, hm_dvd, hn_dvd, hnot_s0, hnot_r0⟩ ↦ ?_⟩
  · obtain ⟨hv2, hm_dvd, hn_dvd, hrs_sub⟩ := lem_1_2_necessary_sub h
    refine ⟨hv2, by omega, hm_dvd, hn_dvd, fun hs0 ↦ ?_, fun hr0 ↦ ?_⟩
    · subst hs0
      have hr_pos : 0 < r := by omega
      have hdiv : m ∣ v := hm_dvd hr_pos
      have hmul : m * (v / m) = v := Nat.mul_div_cancel' hdiv
      have hk : 1 ≤ v / m := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by omega)
      have hop : HasDirectedOP m (v / m) := by
        rw [hasDirectedOP_iff]
        refine ⟨by omega, hk, ?_⟩
        rw [completeSymmDigraph_def, hmul]
        obtain ⟨-, hfac⟩ := hasDirectedHWP_iff.mp h
        obtain ⟨-, -, Fm, Fn₀, hdecomp, hFm, -⟩ :=
          Digraph.hasTwoDirectedCycleFactorization_iff.mp hfac
        rw [completeSymmDigraph_def] at hdecomp hFm
        have : Nonempty (Fin (v - 1)) := Fin.pos_iff_nonempty.mp (by omega)
        let e : Fin (v - 1) ≃ Fin r ⊕ Fin 0 :=
          { toFun := fun i ↦ Sum.inl ⟨i.val, by omega⟩
            invFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) Fin.elim0
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun z ↦ match z with
              | Sum.inl _ => congrArg Sum.inl (Fin.ext rfl)
              | Sum.inr j => j.elim0 }
        exact Digraph.HasDirectedCycleFactorization.of_isArcDecomposition
          (hdecomp.comp_equiv e) (fun i ↦ hFm ⟨i.val, by omega⟩)
      exact (thm_1_1_directed_oberwolfach hk (Or.inl ⟨by omega, hm_even⟩)).mp hop
    · subst hr0
      have hs_pos : 0 < s := by omega
      have hdiv : n ∣ v := hn_dvd hs_pos
      have hmul : n * (v / n) = v := Nat.mul_div_cancel' hdiv
      have hk : 1 ≤ v / n := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by omega)
      have hop : HasDirectedOP n (v / n) := by
        rw [hasDirectedOP_iff]
        refine ⟨by omega, hk, ?_⟩
        rw [completeSymmDigraph_def, hmul]
        obtain ⟨-, hfac⟩ := hasDirectedHWP_iff.mp h
        obtain ⟨-, -, Fm₀, Fn, hdecomp, -, hFn⟩ :=
          Digraph.hasTwoDirectedCycleFactorization_iff.mp hfac
        rw [completeSymmDigraph_def] at hdecomp hFn
        have : Nonempty (Fin (v - 1)) := Fin.pos_iff_nonempty.mp (by omega)
        let e : Fin (v - 1) ≃ Fin 0 ⊕ Fin s :=
          { toFun := fun i ↦ Sum.inr ⟨i.val, by omega⟩
            invFun := Sum.elim Fin.elim0 (fun j ↦ ⟨j.val, by omega⟩)
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun z ↦ match z with
              | Sum.inl j => j.elim0
              | Sum.inr _ => congrArg Sum.inr (Fin.ext rfl) }
        exact Digraph.HasDirectedCycleFactorization.of_isArcDecomposition
          (hdecomp.comp_equiv e) (fun i ↦ hFn ⟨i.val, by omega⟩)
      exact (thm_1_1_directed_oberwolfach hk (Or.inl ⟨by omega, hn_even⟩)).mp hop
  · by_cases hr0 : r = 0
    · subst hr0
      have hs_pos : 0 < s := by omega
      obtain ⟨h1, h2⟩ := hnot_r0 rfl
      have hs_eq : s = v - 1 := by omega
      rw [hs_eq]
      exact hasDirectedHWP_even_zero_left hv2 (by omega) (by omega) hn_even (hn_dvd hs_pos) h1 h2
    · by_cases hs0 : s = 0
      · subst hs0
        have hr_pos : 0 < r := by omega
        obtain ⟨h1, h2⟩ := hnot_s0 rfl
        have hr_eq : r = v - 1 := by omega
        rw [hr_eq]
        exact hasDirectedHWP_even_zero_right hv2 (by omega) hm_even (by omega) (hm_dvd hr_pos)
          h1 h2
      · have hdiv : Nat.lcm m n ∣ v := Nat.lcm_dvd (hm_dvd (by omega)) (hn_dvd (by omega))
        exact thm_3_8_even_sufficiency hpair hrs hdiv

/-! ### 5. Main Theorem 4.4 and Joint Non-Vacuity Witnesses (`main.tex:317–324`) -/

/-- **Main Theorem 4.4, sufficiency (`main.tex:317–324`, unconditional across all `r, s ≥ 0`)**:
for `(m, n) ∈ evenCyclePairs` when `Even v`, or `(m, n) ∈ oddCyclePairs` when `Odd v`, whenever
`r + s + 1 = v` and `Nat.lcm m n ∣ v`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution. -/
theorem thm_4_4_main_sufficiency {v m n r s : ℕ}
    (hcase : (Even v ∧ (m, n) ∈ evenCyclePairs) ∨ (Odd v ∧ (m, n) ∈ oddCyclePairs))
    (hrs : r + s + 1 = v) (hdiv : Nat.lcm m n ∣ v) :
    HasDirectedHWP v m r n s := by
  rcases hcase with ⟨_, hpair⟩ | ⟨hv_odd, hpair⟩
  · exact thm_3_8_even_sufficiency hpair hrs hdiv
  · have h15 : Nat.lcm m n = 15 := by
      rw [mem_oddCyclePairs_iff] at hpair
      rcases hpair with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> decide
    exact thm_4_3_odd_sufficiency hv_odd hpair hrs (h15 ▸ hdiv)

/-- **Main Theorem 4.4, positive-multiplicity characterization (`main.tex:317–324`)**:
for `(m, n) ∈ evenCyclePairs` when `Even v`, or `(m, n) ∈ oddCyclePairs` when `Odd v`, and
positive multiplicities `0 < r`, `0 < s`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution if and
only if `r + s + 1 = v` and `Nat.lcm m n ∣ v`. -/
theorem thm_4_4_main_pos_iff {v m n r s : ℕ}
    (hcase : (Even v ∧ (m, n) ∈ evenCyclePairs) ∨ (Odd v ∧ (m, n) ∈ oddCyclePairs))
    (hr : 0 < r) (hs : 0 < s) :
    HasDirectedHWP v m r n s ↔ r + s + 1 = v ∧ Nat.lcm m n ∣ v := by
  refine ⟨fun h ↦ ?_, fun ⟨hrs, hdiv⟩ ↦ thm_4_4_main_sufficiency hcase hrs hdiv⟩
  obtain ⟨hm_dvd, hn_dvd, hrs⟩ := lem_1_2_necessary h
  exact ⟨hrs, Nat.lcm_dvd (hm_dvd hr) (hn_dvd hs)⟩

/-- **Main Theorem 4.4, `lcm`-divisibility biconditional (`main.tex:317–324`, all `r, s ≥ 0`)**:
when `Nat.lcm m n ∣ v` in either branch (`Even v` with `evenCyclePairs`, or `Odd v` with
`oddCyclePairs`), $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution for all nonnegative `r, s` if and
only if `r + s + 1 = v`. -/
theorem thm_4_4_main_lcm_iff {v m n r s : ℕ}
    (hcase : (Even v ∧ (m, n) ∈ evenCyclePairs) ∨ (Odd v ∧ (m, n) ∈ oddCyclePairs))
    (hdiv : Nat.lcm m n ∣ v) :
    HasDirectedHWP v m r n s ↔ r + s + 1 = v := by
  refine ⟨fun h ↦ (lem_1_2_necessary h).2.2,
    fun hrs ↦ thm_4_4_main_sufficiency hcase hrs hdiv⟩

/-- Concrete joint non-vacuity sanity check for both branches of `thm_4_4_main_pos_iff`:
exhibiting `HasDirectedHWP 24 4 9 6 14` (even blowup order `v = 24`, `(m, n) = (4, 6)`) and
`HasDirectedHWP 45 3 17 5 27` (odd blowup order `v = 45`, `(m, n) = (3, 5)`). -/
theorem nonvacuity_main_theorem_even_and_odd :
    HasDirectedHWP 24 4 9 6 14 ∧ HasDirectedHWP 45 3 17 5 27 := by
  have heven : HasDirectedHWP 24 4 9 6 14 :=
    (thm_4_4_main_pos_iff (Or.inl ⟨⟨12, rfl⟩, by simp⟩) (by decide) (by decide)).mpr
      ⟨by decide, by decide⟩
  have hodd : HasDirectedHWP 45 3 17 5 27 :=
    (thm_4_4_main_pos_iff (Or.inr ⟨⟨22, rfl⟩, by simp⟩) (by decide) (by decide)).mpr
      ⟨by decide, by decide⟩
  exact ⟨heven, hodd⟩

end Papers.arxiv_2209_14588

end
