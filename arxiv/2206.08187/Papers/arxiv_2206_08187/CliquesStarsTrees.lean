module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2206_08187.SpecificGraphs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Cliques, Stars, and Trees (Sections 2.3.3–2.3.5)

This module formalizes Sections 2.3.3, 2.3.4, and 2.3.5 (up to Proposition 9) of
Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- **Cliques (Section 2.3.3)**:
  - Proposition 5 (`prop:cliques`, `main.tex:776-817`): `prop_cliques`.
  - Sharper even-order clique upper bound `clique_costMax_le_even`, disproof
    `not_tight_cliques_even_literal` of the swapped-parity literal even-`k` statement in
    `main.tex:822`, and repaired Proposition 6 (`prop:tight-cliques`, `main.tex:821-828`):
    `prop_tight_cliques`.
- **Stars (Section 2.3.4)**:
  - Proposition 7 (`prop:stars`, `main.tex:834-842`): `prop_stars_ptolemaic`.
  - Corollary 4 (`cor:star`, `main.tex:844-849`): `cor_stars`.
  - Proposition 8 (`prop:tight-stars`, `main.tex:853-870`): `TightStarPoint` and `prop_tight_stars`.
- **Trees (Section 2.3.5)**:
  - Proposition 9 (`prop:tree`, `main.tex:879-887`): `prop_tree`, reusing
    `PaperLib.Combinatorics.SimpleGraph.RootedTree`.
-/

public section

namespace Papers.arxiv_2206_08187

/-! ### 1. Cliques (Section 2.3.3, `main.tex:771-828`) -/

section Cliques

variable {V M : Type*}

private theorem eq_of_add_mod_eq {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have hmod : a + b ≡ a + c [MOD n] := h
  have hbc : b ≡ c [MOD n] := Nat.ModEq.add_left_cancel' a hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at hbc

private theorem eq_of_two_mul_mod_eq {m b c : ℕ} (hm : m % 2 = 1) (hb : b < m) (hc : c < m)
    (h : (2 * b) % m = (2 * c) % m) : b = c := by
  have hcop : Nat.Coprime m 2 :=
    Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by omega)
  have hmod : 2 * b ≡ 2 * c [MOD m] := h
  have hbc : b ≡ c [MOD m] := hmod.cancel_left_of_coprime hcop
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at hbc

/-- Every complete graph `⊤` on `Fin n` is `n`-edge-colorable via `(i + j) % n`. -/
private theorem top_edgeColorable_self (n : ℕ) : (⊤ : SimpleGraph (Fin n)).EdgeColorable n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [SimpleGraph.edgeColorable_zero_iff]
    ext a; exact a.elim0
  · rw [SimpleGraph.edgeColorable_iff_edgeColorableWith]
    let col : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin n := fun e ↦
      Sym2.lift ⟨fun i j : Fin n ↦ ⟨(i.1 + j.1) % n, Nat.mod_lt _ hn⟩,
        fun i j ↦ Fin.ext (by dsimp only; rw [add_comm])⟩ e.1
    refine ⟨SimpleGraph.EdgeColoring.mk col ?_⟩
    intro e f x hef hxe hxf hcol
    rcases e with ⟨e, he⟩
    rcases f with ⟨f, hf⟩
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        have hcol' : (a.1 + b.1) % n = (c.1 + d.1) % n := by
          simpa [col, Fin.ext_iff] using hcol
        have hax : x = a ∨ x = b := by simpa [Sym2.mem_iff] using hxe
        have hcx : x = c ∨ x = d := by simpa [Sym2.mem_iff] using hxf
        rcases hax with rfl | rfl <;> rcases hcx with hxc | hxd
        · subst hxc
          have hbd : b = d := Fin.ext (eq_of_add_mod_eq b.2 d.2 hcol')
          exact hef (Subtype.ext (by simp [hbd]))
        · subst hxd
          have hbc : b = c :=
            Fin.ext (eq_of_add_mod_eq b.2 c.2 (by rwa [add_comm c.1 x.1] at hcol'))
          exact hef (Subtype.ext (by simp [hbc, Sym2.eq_swap]))
        · subst hxc
          have had : a = d :=
            Fin.ext (eq_of_add_mod_eq a.2 d.2 (by rwa [add_comm a.1 x.1] at hcol'))
          exact hef (Subtype.ext (by simp [had, Sym2.eq_swap]))
        · subst hxd
          have hac : a = c := Fin.ext (eq_of_add_mod_eq a.2 c.2 (by
            rwa [add_comm a.1 x.1, add_comm c.1 x.1] at hcol'))
          exact hef (Subtype.ext (by simp [hac]))

/-- Every complete graph `⊤` on `Fin n` for even `n ≥ 2` is `(n - 1)`-edge-colorable. -/
private theorem top_edgeColorable_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (⊤ : SimpleGraph (Fin n)).EdgeColorable (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have hm_odd : m % 2 = 1 := by
    obtain ⟨k, hk⟩ := heven
    omega
  rw [Nat.add_sub_cancel, SimpleGraph.edgeColorable_iff_edgeColorableWith]
  let fpair : Fin (m + 1) → Fin (m + 1) → Fin m := fun i j ↦
    if i.1 < m then
      if j.1 < m then ⟨(i.1 + j.1) % m, Nat.mod_lt _ hm_pos⟩
      else ⟨(2 * i.1) % m, Nat.mod_lt _ hm_pos⟩
    else ⟨(2 * j.1) % m, Nat.mod_lt _ hm_pos⟩
  have hsym : ∀ i j, fpair i j = fpair j i := by
    intro i j
    dsimp [fpair]
    split_ifs with hi hj
    · exact Fin.ext (by rw [add_comm])
    · rfl
    · rfl
    · have him : i.1 = m := by omega
      have hjm : j.1 = m := by omega
      exact Fin.ext (by simp [him, hjm])
  let col : (⊤ : SimpleGraph (Fin (m + 1))).edgeSet → Fin m := fun e ↦
    Sym2.lift ⟨fpair, hsym⟩ e.1
  refine ⟨SimpleGraph.EdgeColoring.mk col ?_⟩
  intro e f x hef hxe hxf hcol
  rcases e with ⟨e, he⟩
  rcases f with ⟨f, hf⟩
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := by simpa using he
      have hcd : c ≠ d := by simpa using hf
      have hpair_eq : fpair a b = fpair c d := by simpa [col] using hcol
      have hnorm : ∀ {u v w : Fin (m + 1)}, u ≠ v → u ≠ w → fpair u v = fpair u w → v = w := by
        intro u v w huv huw hEq
        have hval : (fpair u v).1 = (fpair u w).1 := congrArg Fin.val hEq
        by_cases hu : u.1 < m
        · by_cases hv : v.1 < m <;> by_cases hw : w.1 < m
          · simp only [fpair, hu, hv, hw, ↓reduceIte] at hval
            exact Fin.ext (eq_of_add_mod_eq hv hw hval)
          · simp only [fpair, hu, hv, hw, ↓reduceIte] at hval
            exfalso
            have hvu : v.1 = u.1 := eq_of_add_mod_eq hv hu (by rwa [two_mul] at hval)
            exact huv (Fin.ext hvu.symm)
          · simp only [fpair, hu, hv, hw, ↓reduceIte] at hval
            exfalso
            have huw' : u.1 = w.1 := eq_of_add_mod_eq hu hw (by rwa [two_mul] at hval)
            exact huw (Fin.ext huw')
          · exact Fin.ext (by omega)
        · have hv : v.1 < m := by
            have := Fin.val_ne_of_ne huv.symm; omega
          have hw : w.1 < m := by
            have := Fin.val_ne_of_ne huw.symm; omega
          simp only [fpair, hu, ↓reduceIte] at hval
          exact Fin.ext (eq_of_two_mul_mod_eq hm_odd hv hw hval)
      have hax : x = a ∨ x = b := by simpa [Sym2.mem_iff] using hxe
      have hcx : x = c ∨ x = d := by simpa [Sym2.mem_iff] using hxf
      rcases hax with rfl | rfl <;> rcases hcx with hxc | hxd
      · subst hxc
        have hbd := hnorm hab hcd hpair_eq
        exact hef (Subtype.ext (by simp [hbd]))
      · subst hxd
        have hbc := hnorm hab hcd.symm (hpair_eq.trans (hsym c x))
        exact hef (Subtype.ext (by simp [hbc, Sym2.eq_swap]))
      · subst hxc
        have had := hnorm hab.symm hcd ((hsym x a).trans hpair_eq)
        exact hef (Subtype.ext (by simp [had, Sym2.eq_swap]))
      · subst hxd
        have hac := hnorm hab.symm hcd.symm ((hsym x a).trans (hpair_eq.trans (hsym c x)))
        exact hef (Subtype.ext (by simp [hac]))

/-- Core matching-triangle inequality from the proof of Proposition 5 (`main.tex:786-816`):
for any matching `M'` on `V`, `|V| * c^{max}(M') ≤ 2 * c(K_V)`. -/
private theorem card_mul_costMax_matching_le_two_mul_robustCost_top
    [Fintype V] [PseudoMetricSpace M] {U : V → Finset M} (hU : ∀ v, (U v).Nonempty)
    {M' : SimpleGraph V} (hM : IsMatchingGraph M') :
    (Fintype.card V : ℝ) * costMax U M' ≤ 2 * robustCost U (⊤ : SimpleGraph V) := by
  classical
  obtain ⟨u, hu, huEq⟩ := exists_robustCost_attained hU M'
  have hu_cost : graphCost u M' = costMax U M' := huEq.trans (cor_matching hU hM).symm
  have hle_robust : graphCost u (⊤ : SimpleGraph V) ≤ robustCost U (⊤ : SimpleGraph V) :=
    graphCost_le_robustCost hu ⊤
  let triSum : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ ∑ l ∈ (Finset.univ.erase a).erase b, (dist (u a) (u l) + dist (u b) (u l)),
      fun a b ↦ by
        dsimp only
        rw [Finset.erase_right_comm]
        exact Finset.sum_congr rfl fun l _ ↦ add_comm _ _⟩
  have htri_edge : ∀ e ∈ M'.edgeFinset,
      ((Fintype.card V : ℝ) - 2) * sym2Weight dist dist_comm u e ≤ triSum e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := M'.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      simp only [sym2Weight_mk, triSum, Sym2.lift_mk]
      have hcard : ((Finset.univ.erase a).erase b).card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        omega
      have h2le : 2 ≤ Fintype.card V := by
        have hsub : ({a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hab, Finset.card_univ] at hc
        exact hc
      have hle := Finset.sum_le_sum (s := (Finset.univ.erase a).erase b) fun l _ ↦
        show dist (u a) (u b) ≤ dist (u a) (u l) + dist (u b) (u l) by
          simpa [dist_comm (u b) (u l)] using dist_triangle (u a) (u l) (u b)
      rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub h2le] at hle
      simpa using hle
  have hdouble :
      ∑ e ∈ M'.edgeFinset, triSum e ≤
        2 * ∑ f ∈ ((⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset),
          sym2Weight dist dist_comm u f := by
    let inc : Sym2 V → Sym2 V → ℝ := fun e f ↦
      if (∃ v : V, v ∈ e ∧ v ∈ f) then sym2Weight dist dist_comm u f else 0
    have htri_eq : ∀ e ∈ M'.edgeFinset,
        triSum e = ∑ f ∈ ((⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset), inc e f := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : M'.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have hab : a ≠ b := M'.ne_of_adj hadj
        simp only [triSum, Sym2.lift_mk]
        let SA : Finset (Sym2 V) := ((Finset.univ.erase a).erase b).image (fun l ↦ s(a, l))
        let SB : Finset (Sym2 V) := ((Finset.univ.erase a).erase b).image (fun l ↦ s(b, l))
        have hSA_sub : SA ⊆ (⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset := by
          intro f hf
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
          have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]; exact hla.symm
          · rw [SimpleGraph.mem_edgeFinset]
            intro hadj_al
            exact hlb ((isMatchingGraph_iff M').mp hM a l b hadj_al hadj)
        have hSB_sub : SB ⊆ (⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset := by
          intro f hf
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
          have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]; exact hlb.symm
          · rw [SimpleGraph.mem_edgeFinset]
            intro hadj_bl
            exact hla ((isMatchingGraph_iff M').mp hM b l a hadj_bl hadj.symm)
        have hdisjAB : Disjoint SA SB := by
          rw [Finset.disjoint_left]
          intro f hfA hfB
          obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp hfA
          obtain ⟨l₂, _, hEq⟩ := Finset.mem_image.mp hfB
          have hl₁b : l₁ ≠ b := (Finset.mem_erase.mp hl₁).1
          rcases Sym2.eq_iff.mp hEq with ⟨hba, _⟩ | ⟨hl₁b', _⟩
          · exact hab hba.symm
          · exact hl₁b hl₁b'.symm
        have hfilt :
            (((⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset).filter
              (fun f ↦ ∃ v, v ∈ s(a, b) ∧ v ∈ f)) = SA ∪ SB := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hf, v, hvab, hvf⟩
            have htop : f ∈ (⊤ : SimpleGraph V).edgeFinset := (Finset.mem_sdiff.mp hf).1
            have hnotM : f ∉ M'.edgeFinset := (Finset.mem_sdiff.mp hf).2
            induction f using Sym2.ind with
            | _ x y =>
              have hxy : x ≠ y := SimpleGraph.mem_edgeFinset.mp htop
              have hvab' : v = a ∨ v = b := by simpa [Sym2.mem_iff] using hvab
              have hvxy' : v = x ∨ v = y := by simpa [Sym2.mem_iff] using hvf
              rcases hvab' with rfl | rfl <;> rcases hvxy' with rfl | rfl
              · left
                refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨?_,
                  Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩⟩, rfl⟩
                intro hyb; subst hyb; exact hnotM he
              · left
                refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨?_,
                  Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩⟩, Sym2.eq_swap⟩
                intro hxb; subst hxb; exact hnotM (by simpa [Sym2.eq_swap] using he)
              · right
                refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm,
                  Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, rfl⟩
                intro hya; subst hya; exact hnotM (by simpa [Sym2.eq_swap] using he)
              · right
                refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxy,
                  Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, Sym2.eq_swap⟩
                intro hxa; subst hxa; exact hnotM he
          · rintro (hfA | hfB)
            · refine ⟨hSA_sub hfA, ?_⟩
              obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hfA
              exact ⟨a, by simp, by simp⟩
            · refine ⟨hSB_sub hfB, ?_⟩
              obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hfB
              exact ⟨b, by simp, by simp⟩
        rw [show (∑ f ∈ (⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset, inc s(a, b) f) =
            ∑ f ∈ (((⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset).filter
              (fun f ↦ ∃ v, v ∈ s(a, b) ∧ v ∈ f)), sym2Weight dist dist_comm u f from by
              rw [Finset.sum_filter]]
        rw [hfilt, Finset.sum_union hdisjAB]
        have hsumA : ∑ f ∈ SA, sym2Weight dist dist_comm u f =
            ∑ l ∈ (Finset.univ.erase a).erase b, dist (u a) (u l) := by
          rw [Finset.sum_image]
          · simp
          · intro l₁ _ l₂ _ hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
        have hsumB : ∑ f ∈ SB, sym2Weight dist dist_comm u f =
            ∑ l ∈ (Finset.univ.erase a).erase b, dist (u b) (u l) := by
          rw [Finset.sum_image]
          · simp
          · intro l₁ _ l₂ _ hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
        rw [hsumA, hsumB, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl htri_eq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    induction f using Sym2.ind with
    | _ x y =>
      have hcard_le : (M'.edgeFinset.filter (fun e ↦ ∃ v, v ∈ e ∧ v ∈ s(x, y))).card ≤ 2 := by
        have hsub : M'.edgeFinset.filter (fun e ↦ ∃ v, v ∈ e ∧ v ∈ s(x, y)) ⊆
            M'.edgeFinset.filter (fun e ↦ x ∈ e) ∪ M'.edgeFinset.filter (fun e ↦ y ∈ e) := by
          intro e he
          obtain ⟨heM, v, hve, hvxy⟩ := Finset.mem_filter.mp he
          have hv' : v = x ∨ v = y := by simpa [Sym2.mem_iff] using hvxy
          rcases hv' with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heM, hve⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM, hve⟩)
        have hdeg_le : ∀ z : V, (M'.edgeFinset.filter (fun e ↦ z ∈ e)).card ≤ 1 := by
          intro z
          rw [Finset.card_le_one]
          intro e₁ he₁ e₂ he₂
          obtain ⟨he₁M, hze₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨he₂M, hze₂⟩ := Finset.mem_filter.mp he₂
          induction e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with
            | _ a₂ b₂ =>
              have h1 : M'.Adj a₁ b₁ := SimpleGraph.mem_edgeFinset.mp he₁M
              have h2 : M'.Adj a₂ b₂ := SimpleGraph.mem_edgeFinset.mp he₂M
              have hz1 : z = a₁ ∨ z = b₁ := by simpa [Sym2.mem_iff] using hze₁
              have hz2 : z = a₂ ∨ z = b₂ := by simpa [Sym2.mem_iff] using hze₂
              rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
              · rw [(isMatchingGraph_iff M').mp hM z b₁ b₂ h1 h2]
              · rw [(isMatchingGraph_iff M').mp hM z b₁ a₂ h1 h2.symm, Sym2.eq_swap]
              · rw [(isMatchingGraph_iff M').mp hM z a₁ b₂ h1.symm h2, Sym2.eq_swap]
              · rw [(isMatchingGraph_iff M').mp hM z a₁ a₂ h1.symm h2.symm]
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (by linarith [hdeg_le x, hdeg_le y]))
      rw [show (∑ e ∈ M'.edgeFinset, inc e s(x, y)) =
          ∑ _e ∈ M'.edgeFinset.filter (fun e ↦ ∃ v, v ∈ e ∧ v ∈ s(x, y)),
            sym2Weight dist dist_comm u s(x, y) from by rw [Finset.sum_filter]]
      rw [Finset.sum_const, nsmul_eq_mul, sym2Weight_mk]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) dist_nonneg
  have hM_sub : M'.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono le_top he
  have hsplit_top : graphCost u (⊤ : SimpleGraph V) =
      (∑ f ∈ (⊤ : SimpleGraph V).edgeFinset \ M'.edgeFinset, sym2Weight dist dist_comm u f) +
        graphCost u M' := by
    rw [graphCost_eq_sum, graphCost_eq_sum, Finset.sum_sdiff hM_sub]
  have hsum_tri : ((Fintype.card V : ℝ) - 2) * graphCost u M' ≤ ∑ e ∈ M'.edgeFinset, triSum e := by
    rw [graphCost_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum htri_edge
  rw [hu_cost] at hsum_tri hsplit_top
  linarith

/-- **Proposition 5 (`prop:cliques`, `main.tex:776-817`)**: For any clique (`⊤ : SimpleGraph V`)
in any pseudometric space, `c^{max}(G) ≤ 2 c(G)`. -/
theorem prop_cliques [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) :
    costMax U (⊤ : SimpleGraph V) ≤ 2 * robustCost U (⊤ : SimpleGraph V) := by
  classical
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have _hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hbot : (⊤ : SimpleGraph V) = ⊥ := by ext v; exact isEmptyElim v
    rw [hbot]; simp
  · have hiso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) :=
      { toEquiv := Fintype.equivFin V
        map_rel_iff' := by intro a b; simp }
    have hcol : (⊤ : SimpleGraph V).EdgeColorable n :=
      (SimpleGraph.edgeColorable_congr hiso).mpr (top_edgeColorable_self n)
    obtain ⟨c⟩ := hcol
    have hcover : (⊤ : SimpleGraph V) =
        (Finset.univ : Finset (Fin n)).sup (colorClassGraph ⊤ c) := by
      ext u v
      rw [finset_sup_adj]
      simp only [Finset.mem_univ, true_and, colorClassGraph_adj]
      exact ⟨fun hadj ↦ ⟨c ⟨s(u, v), hadj⟩, hadj, rfl⟩, fun ⟨_, hadj, _⟩ ↦ hadj⟩
    have hsum_le : costMax U (⊤ : SimpleGraph V) ≤
        ∑ col : Fin n, costMax U (colorClassGraph ⊤ c col) := by
      conv_lhs => rw [hcover]
      exact costMax_finset_sup_le U Finset.univ (colorClassGraph ⊤ c)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    obtain ⟨col0, _, hcol0_max⟩ :=
      Finset.exists_mem_eq_sup' hne (fun col : Fin n ↦ costMax U (colorClassGraph ⊤ c col))
    have hbest : costMax U (⊤ : SimpleGraph V) ≤
        (n : ℝ) * costMax U (colorClassGraph ⊤ c col0) := by
      calc costMax U (⊤ : SimpleGraph V)
          ≤ ∑ col : Fin n, costMax U (colorClassGraph ⊤ c col) := hsum_le
        _ ≤ ∑ _col : Fin n, costMax U (colorClassGraph ⊤ c col0) := by
            refine Finset.sum_le_sum fun col _ ↦ ?_
            rw [← hcol0_max]
            exact Finset.le_sup' (fun col : Fin n ↦ costMax U (colorClassGraph ⊤ c col))
              (Finset.mem_univ col)
        _ = (n : ℝ) * costMax U (colorClassGraph ⊤ c col0) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmatch := card_mul_costMax_matching_le_two_mul_robustCost_top hU
      (isMatchingGraph_colorClassGraph ⊤ c col0)
    exact hbest.trans hmatch

/-- Sharper upper bound for even-order cliques (`n ≥ 2` even), using the `(n - 1)`-edge-coloring
of `K_n`: `c^{max}(K_n) ≤ (2 (n - 1) / n) * c(K_n)`. -/
theorem clique_costMax_le_even [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) (hn : 2 ≤ Fintype.card V) (heven : Even (Fintype.card V)) :
    costMax U (⊤ : SimpleGraph V) ≤
      (2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) *
        robustCost U (⊤ : SimpleGraph V) := by
  classical
  set n := Fintype.card V
  have hiso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) :=
    { toEquiv := Fintype.equivFin V
      map_rel_iff' := by intro a b; simp }
  have hcol : (⊤ : SimpleGraph V).EdgeColorable (n - 1) :=
    (SimpleGraph.edgeColorable_congr hiso).mpr (top_edgeColorable_even hn heven)
  obtain ⟨c⟩ := hcol
  have hcover : (⊤ : SimpleGraph V) =
      (Finset.univ : Finset (Fin (n - 1))).sup (colorClassGraph ⊤ c) := by
    ext u v
    rw [finset_sup_adj]
    simp only [Finset.mem_univ, true_and, colorClassGraph_adj]
    exact ⟨fun hadj ↦ ⟨c ⟨s(u, v), hadj⟩, hadj, rfl⟩, fun ⟨_, hadj, _⟩ ↦ hadj⟩
  have hsum_le : costMax U (⊤ : SimpleGraph V) ≤
      ∑ col : Fin (n - 1), costMax U (colorClassGraph ⊤ c col) := by
    conv_lhs => rw [hcover]
    exact costMax_finset_sup_le U Finset.univ (colorClassGraph ⊤ c)
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨col0, _, hcol0_max⟩ :=
    Finset.exists_mem_eq_sup' hne (fun col : Fin (n - 1) ↦ costMax U (colorClassGraph ⊤ c col))
  have hbest : costMax U (⊤ : SimpleGraph V) ≤
      ((n : ℝ) - 1) * costMax U (colorClassGraph ⊤ c col0) := by
    have h1 : costMax U (⊤ : SimpleGraph V) ≤
        ((n - 1 : ℕ) : ℝ) * costMax U (colorClassGraph ⊤ c col0) := by
      calc costMax U (⊤ : SimpleGraph V)
          ≤ ∑ col : Fin (n - 1), costMax U (colorClassGraph ⊤ c col) := hsum_le
        _ ≤ ∑ _col : Fin (n - 1), costMax U (colorClassGraph ⊤ c col0) := by
            refine Finset.sum_le_sum fun col _ ↦ ?_
            rw [← hcol0_max]
            exact Finset.le_sup' (fun col : Fin (n - 1) ↦ costMax U (colorClassGraph ⊤ c col))
              (Finset.mem_univ col)
        _ = ((n - 1 : ℕ) : ℝ) * costMax U (colorClassGraph ⊤ c col0) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
  have hmatch := card_mul_costMax_matching_le_two_mul_robustCost_top hU
    (isMatchingGraph_colorClassGraph ⊤ c col0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  calc costMax U (⊤ : SimpleGraph V) * (n : ℝ)
      ≤ ((n : ℝ) - 1) * ((n : ℝ) * costMax U (colorClassGraph ⊤ c col0)) := by nlinarith
    _ ≤ ((n : ℝ) - 1) * (2 * robustCost U (⊤ : SimpleGraph V)) :=
        mul_le_mul_of_nonneg_left hmatch hn1_nonneg
    _ = 2 * ((n : ℝ) - 1) * robustCost U (⊤ : SimpleGraph V) := by ring

/-- **Formalization note disproof (`prop:tight-cliques`, `main.tex:822`)**: The literal even-`k`
clause of Proposition 6 (`c^{max}(K_k) = (2 k / (k + 1)) c(K_k)` for even `k`) is impossible for
every even `k ≥ 2` and every non-degenerate uncertainty set (`c(K_k) > 0`) in any metric space,
because `clique_costMax_le_even` forces `c^{max}(K_k) ≤ (2 (k - 1) / k) c(K_k) < (2 k / (k + 1))
c(K_k)`. -/
theorem not_tight_cliques_even_literal [PseudoMetricSpace M] {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {U : Fin k → Finset M} (hU : ∀ v, (U v).Nonempty)
    (hpos : 0 < robustCost U (⊤ : SimpleGraph (Fin k))) :
    costMax U (⊤ : SimpleGraph (Fin k)) ≠
      (2 * (k : ℝ) / ((k : ℝ) + 1)) * robustCost U (⊤ : SimpleGraph (Fin k)) := by
  have hle := clique_costMax_le_even hU (by simpa using hk) (by simpa using heven)
  simp only [Fintype.card_fin] at hle
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hstrict : 2 * ((k : ℝ) - 1) / (k : ℝ) < 2 * (k : ℝ) / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hk_pos hk1_pos]
    nlinarith
  have hlt : costMax U (⊤ : SimpleGraph (Fin k)) <
      (2 * (k : ℝ) / ((k : ℝ) + 1)) * robustCost U (⊤ : SimpleGraph (Fin k)) :=
    lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hstrict hpos)
  exact ne_of_lt hlt

/-- **Proposition 6 (repaired parities matching `main.tex:824-828`, `prop:tight-cliques`)**: For
every `k`-clique (`k ≥ 2`), setting `U_i = {0, 1} ⊆ ℝ` gives `c(K_k) > 0` and
`c^{max}(K_k) = (2 (k - 1) / k) c(K_k)` when `k` is **even**, and
`c^{max}(K_k) = (2 k / (k + 1)) c(K_k)` when `k` is **odd**. -/
theorem prop_tight_cliques {k : ℕ} (hk : 2 ≤ k) :
    ∃ U : Fin k → Finset ℝ, (∀ v, (U v).Nonempty) ∧
      0 < robustCost U (⊤ : SimpleGraph (Fin k)) ∧
      (Even k → costMax U (⊤ : SimpleGraph (Fin k)) =
        (2 * ((k : ℝ) - 1) / (k : ℝ)) * robustCost U (⊤ : SimpleGraph (Fin k))) ∧
      (Odd k → costMax U (⊤ : SimpleGraph (Fin k)) =
        (2 * (k : ℝ) / ((k : ℝ) + 1)) * robustCost U (⊤ : SimpleGraph (Fin k))) := by
  classical
  let U : Fin k → Finset ℝ := fun _ ↦ {0, 1}
  have hU : ∀ v, (U v).Nonempty := fun _ ↦ by simp [U]
  have hdmax : ∀ i j : Fin k, dmax U i j = 1 := by
    intro i j
    apply le_antisymm
    · rw [dmax_le_iff (hU i) (hU j)]
      intro x hx y hy
      have hx' : x = 0 ∨ x = 1 := by simpa [U] using hx
      have hy' : y = 0 ∨ y = 1 := by simpa [U] using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> norm_num [Real.dist_eq]
    · exact (by norm_num [Real.dist_eq] : (1 : ℝ) = dist (0 : ℝ) 1).trans_le
        (dist_le_dmax (by simp [U]) (by simp [U]))
  have hcard_top : ((⊤ : SimpleGraph (Fin k)).edgeFinset).card = k * (k - 1) / 2 := by
    have hsum : ∑ v : Fin k, (⊤ : SimpleGraph (Fin k)).degree v =
        2 * ((⊤ : SimpleGraph (Fin k)).edgeFinset).card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges ⊤
    have hdeg : ∀ v : Fin k, (⊤ : SimpleGraph (Fin k)).degree v = k - 1 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hEq : (⊤ : SimpleGraph (Fin k)).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [ne_comm]
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hcostMax : costMax U (⊤ : SimpleGraph (Fin k)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [costMax_eq_sum]
    have h1 : ∀ e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset,
        Sym2.lift ⟨dmax U, dmax_comm U⟩ e = 1 := by
      intro e _
      induction e using Sym2.ind with
      | _ i j => exact hdmax i j
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_top]
    have h2dvd : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩
        rw [Nat.add_sub_cancel]; ring
    have h2mul : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hnat : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' h2dvd
      have hcast : ((2 * (k * (k - 1) / 2) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hcast
      exact hcast
    linarith
  have hcost_u : ∀ u, IsRealization U u →
      let a := (Finset.univ.filter (fun v : Fin k ↦ u v = 1)).card
      graphCost u (⊤ : SimpleGraph (Fin k)) = (a : ℝ) * ((k : ℝ) - (a : ℝ)) := by
    intro u hu
    dsimp only
    set A := Finset.univ.filter (fun v : Fin k ↦ u v = 1)
    set B := Finset.univ.filter (fun v : Fin k ↦ u v ≠ 1)
    have hu01 : ∀ v, u v = 0 ∨ u v = 1 := fun v ↦ by simpa [U] using (isRealization_iff U u).mp hu v
    have hB_card : B.card = k - A.card := by
      have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : A ∪ B = Finset.univ := by
        ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em _
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have h2sum : 2 * graphCost u (⊤ : SimpleGraph (Fin k)) =
        ∑ i : Fin k, ∑ j : Fin k, dist (u i) (u j) := by
      rw [graphCost_eq_sum]
      let Eord : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
      have hmap : ∑ p ∈ Eord, dist (u p.1) (u p.2) =
          2 * ∑ e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset, sym2Weight dist dist_comm u e := by
        rw [Finset.mul_sum]
        have hfiber := Finset.sum_fiberwise_of_maps_to
          (s := Eord) (t := (⊤ : SimpleGraph (Fin k)).edgeFinset)
          (g := fun p : Fin k × Fin k ↦ s(p.1, p.2))
          (f := fun p : Fin k × Fin k ↦ dist (u p.1) (u p.2))
          (fun p hp ↦ by
            rw [SimpleGraph.mem_edgeFinset]
            exact (Finset.mem_filter.mp hp).2)
        rw [← hfiber]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ i j =>
          have hij : i ≠ j := SimpleGraph.mem_edgeFinset.mp he
          have hfilt : Eord.filter (fun p ↦ s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} := by
            ext ⟨x, y⟩
            simp only [Eord, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨hij, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨hij.symm, Or.inr ⟨rfl, rfl⟩⟩
          rw [hfilt, Finset.sum_pair (fun h ↦ hij (Prod.mk.inj h).1),
            dist_comm (u j) (u i), sym2Weight_mk]
          ring
      have hdiag : ∑ p : Fin k × Fin k, dist (u p.1) (u p.2) =
          ∑ p ∈ Eord, dist (u p.1) (u p.2) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun ⟨x, y⟩ _ hxy ↦ ?_
        have heq : x = y := by
          by_contra hne
          exact hxy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [heq]
      rw [← hmap, ← hdiag, Fintype.sum_prod_type]
    have hpair_sum : ∑ i : Fin k, ∑ j : Fin k, dist (u i) (u j) =
        2 * ((A.card : ℝ) * (B.card : ℝ)) := by
      have hdist_val : ∀ i j : Fin k, dist (u i) (u j) =
          (if i ∈ A ∧ j ∈ B then 1 else 0) + (if i ∈ B ∧ j ∈ A then 1 else 0) := by
        intro i j
        rcases hu01 i with hi | hi <;> rcases hu01 j with hj | hj
        · simp [A, B, hi, hj]
        · simp [A, B, hi, hj]
        · simp [A, B, hi, hj]
        · simp [A, B, hi, hj]
      simp_rw [hdist_val, Finset.sum_add_distrib]
      have hAB : ∑ i : Fin k, ∑ j : Fin k, (if i ∈ A ∧ j ∈ B then (1 : ℝ) else 0) =
          (A.card : ℝ) * (B.card : ℝ) := by
        have hinner : ∀ i : Fin k,
            ∑ j : Fin k, (if i ∈ A ∧ j ∈ B then (1 : ℝ) else 0) =
              if i ∈ A then (B.card : ℝ) else 0 := fun i ↦ by
          by_cases hi : i ∈ A <;> simp [hi]
        simp_rw [hinner]
        simp
      have hBA : ∑ i : Fin k, ∑ j : Fin k, (if i ∈ B ∧ j ∈ A then (1 : ℝ) else 0) =
          (B.card : ℝ) * (A.card : ℝ) := by
        have hinner : ∀ i : Fin k,
            ∑ j : Fin k, (if i ∈ B ∧ j ∈ A then (1 : ℝ) else 0) =
              if i ∈ B then (A.card : ℝ) else 0 := fun i ↦ by
          by_cases hi : i ∈ B <;> simp [hi]
        simp_rw [hinner]
        simp
      rw [hAB, hBA]
      ring
    have hAle : A.card ≤ k := (Finset.card_le_univ A).trans (by simp)
    have hBcast : (B.card : ℝ) = (k : ℝ) - (A.card : ℝ) := by
      rw [hB_card, Nat.cast_sub hAle]
    rw [hBcast] at hpair_sum
    linarith
  let uHalf : Fin k → ℝ := fun v ↦ if v.1 < k / 2 then 1 else 0
  have huHalf : IsRealization U uHalf := (isRealization_iff U uHalf).mpr fun v ↦ by
    dsimp [uHalf]; split_ifs <;> simp [U]
  have hcard_half : (Finset.univ.filter (fun v : Fin k ↦ uHalf v = 1)).card = k / 2 := by
    have hfilt : Finset.univ.filter (fun v : Fin k ↦ uHalf v = 1) =
        Finset.univ.filter (fun v : Fin k ↦ v.1 < k / 2) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, uHalf]
      split_ifs with h <;> simp [h]
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun v : Fin k ↦ v.1 < k / 2)).card =
        (Finset.univ : Finset (Fin (k / 2))).card := by
      refine Finset.card_bij (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hrobust_even : Even k → robustCost U (⊤ : SimpleGraph (Fin k)) = (k : ℝ) ^ 2 / 4 := by
    rintro ⟨m, rfl⟩
    apply le_antisymm
    · rw [robustCost_le_iff hU]
      intro u hu
      rw [hcost_u u hu]
      push_cast
      nlinarith [sq_nonneg ((Finset.univ.filter (fun v : Fin (m + m) ↦ u v = 1)).card - (m : ℝ))]
    · have hle := graphCost_le_robustCost huHalf (⊤ : SimpleGraph (Fin (m + m)))
      rw [hcost_u uHalf huHalf, hcard_half] at hle
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv] at hle
      push_cast at hle ⊢
      linarith
  have hrobust_odd : Odd k →
      robustCost U (⊤ : SimpleGraph (Fin k)) = ((k : ℝ) - 1) * ((k : ℝ) + 1) / 4 := by
    rintro ⟨m, rfl⟩
    apply le_antisymm
    · rw [robustCost_le_iff hU]
      intro u hu
      rw [hcost_u u hu]
      set a := (Finset.univ.filter (fun v : Fin (2 * m + 1) ↦ u v = 1)).card
      have hsq : (1 : ℝ) ≤ (2 * (a : ℝ) - (2 * (m : ℝ) + 1)) ^ 2 := by
        have hint : (1 : ℤ) ≤ (2 * (a : ℤ) - (2 * (m : ℤ) + 1)) ^ 2 := by
          have hne : 2 * (a : ℤ) - (2 * (m : ℤ) + 1) ≠ 0 := by omega
          have hpos : 0 < (2 * (a : ℤ) - (2 * (m : ℤ) + 1)) ^ 2 := sq_pos_of_ne_zero hne
          omega
        exact_mod_cast hint
      push_cast
      nlinarith
    · have hle := graphCost_le_robustCost huHalf (⊤ : SimpleGraph (Fin (2 * m + 1)))
      rw [hcost_u uHalf huHalf, hcard_half] at hle
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv] at hle
      push_cast at hle ⊢
      linarith
  have hpos : 0 < robustCost U (⊤ : SimpleGraph (Fin k)) := by
    rcases Nat.even_or_odd k with he | ho
    · rw [hrobust_even he]
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    · rw [hrobust_odd ho]
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  refine ⟨U, hU, hpos, fun he ↦ ?_, fun ho ↦ ?_⟩
  · rw [hcostMax, hrobust_even he]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  · rw [hcostMax, hrobust_odd ho]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      linarith
    field_simp; ring

end Cliques

/-! ### 2. Stars (Section 2.3.4, `main.tex:830-870`) -/

section Stars

variable {V M : Type*}

/-- A graph `G` is a **star subgraph centered at `r`** if every edge of `G` is incident to `r`. -/
def IsStarCenteredAt (G : SimpleGraph V) (r : V) : Prop :=
  ∀ u v : V, G.Adj u v → u = r ∨ v = r

/-- Characterization of `IsStarCenteredAt`. -/
theorem isStarCenteredAt_iff (G : SimpleGraph V) (r : V) :
    IsStarCenteredAt G r ↔ ∀ u v : V, G.Adj u v → u = r ∨ v = r :=
  Iff.rfl

/-- A graph `G` is a **spanning star** on `V` if there is a center `r : V` adjacent to every
other vertex and no edges between non-center vertices (`main.tex:357, 832`). -/
def IsStar (G : SimpleGraph V) : Prop :=
  ∃ r : V, ∀ u v : V, G.Adj u v ↔ (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r)

/-- Characterization of `IsStar`. -/
theorem isStar_iff (G : SimpleGraph V) :
    IsStar G ↔ ∃ r : V, ∀ u v : V, G.Adj u v ↔ (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r) :=
  Iff.rfl

/-- Every spanning star `G` is a star subgraph centered at some vertex `r`. -/
theorem isStar_implies_centered {G : SimpleGraph V} (hG : IsStar G) :
    ∃ r, IsStarCenteredAt G r := by
  obtain ⟨r, hr⟩ := (isStar_iff G).mp hG
  refine ⟨r, (isStarCenteredAt_iff G r).mpr fun u v hadj ↦ ?_⟩
  rcases (hr u v).mp hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Shared proof for Proposition 7 and Corollary 4 on any star subgraph centered at `r`. -/
private theorem star_costMax_le_of_bound [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) {G : SimpleGraph V} {r : V} (hr : IsStarCenteredAt G r)
    {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ (a b c o : M), max (dist a b) (dist a c) ≤ dist b c →
      dist o a ≤ β * (dist o b + dist o c)) :
    costMax U G ≤ 2 * β * robustCost U G := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, hdiam⟩ := exists_diameter_pair (hU r)
  have hleaf : ∀ i : V, ∃ x ∈ U r, ∃ y ∈ U i, dist x y = dmax U r i :=
    fun i ↦ exists_dmax_attained U (hU r) (hU i)
  let v₁ : V → M := fun i ↦ if i = r then u₁ else (hleaf i).choose_spec.2.choose
  let v₂ : V → M := fun i ↦ if i = r then u₂ else (hleaf i).choose_spec.2.choose
  have hv₁ : IsRealization U v₁ := (isRealization_iff U v₁).mpr fun i ↦ by
    dsimp [v₁]; split_ifs with h
    · subst h; exact hu₁
    · exact (hleaf i).choose_spec.2.choose_spec.1
  have hv₂ : IsRealization U v₂ := (isRealization_iff U v₂).mpr fun i ↦ by
    dsimp [v₂]; split_ifs with h
    · subst h; exact hu₂
    · exact (hleaf i).choose_spec.2.choose_spec.1
  have hedge : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨dmax U, dmax_comm U⟩ e ≤
        β * (sym2Weight dist dist_comm v₁ e + sym2Weight dist dist_comm v₂ e) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      have hab : a ≠ b := G.ne_of_adj hadj
      have hcore : ∀ i : V, i ≠ r →
          dmax U r i ≤ β * (dist (v₁ r) (v₁ i) + dist (v₂ r) (v₂ i)) := by
        intro i hir
        set xr := (hleaf i).choose
        set yi := (hleaf i).choose_spec.2.choose
        have hxr : xr ∈ U r := (hleaf i).choose_spec.1
        have hEq : dist xr yi = dmax U r i := (hleaf i).choose_spec.2.choose_spec.2
        have htri := hβ xr u₁ u₂ yi (hdiam xr hxr)
        rw [dist_comm yi xr, dist_comm yi u₁, dist_comm yi u₂, hEq] at htri
        simpa [v₁, v₂, hir] using htri
      rcases (isStarCenteredAt_iff G r).mp hr a b hadj with rfl | rfl
      · rw [Sym2.lift_mk, sym2Weight_mk, sym2Weight_mk]
        exact hcore b hab.symm
      · rw [Sym2.lift_mk, sym2Weight_mk, sym2Weight_mk]
        dsimp only
        rw [dmax_comm U a b, dist_comm (v₁ a) (v₁ b), dist_comm (v₂ a) (v₂ b)]
        exact hcore a hab
  calc costMax U G
      = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨dmax U, dmax_comm U⟩ e := costMax_eq_sum U G
    _ ≤ ∑ e ∈ G.edgeFinset,
          β * (sym2Weight dist dist_comm v₁ e + sym2Weight dist dist_comm v₂ e) :=
        Finset.sum_le_sum hedge
    _ = β * (graphCost v₁ G + graphCost v₂ G) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← graphCost_eq_sum, ← graphCost_eq_sum]
    _ ≤ β * (robustCost U G + robustCost U G) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (graphCost_le_robustCost hv₁ G) (graphCost_le_robustCost hv₂ G)) hβ0
    _ = 2 * β * robustCost U G := by ring

/-- **Proposition 7 (`prop:stars`, `main.tex:834-842`)**: For any star (or star subgraph) `G` in a
Ptolemaic pseudometric space, `c^{max}(G) ≤ 2 c(G)`. -/
theorem prop_stars_ptolemaic [Fintype V] [PseudoMetricSpace M] (hpto : IsPtolemaic M)
    {U : V → Finset M} (hU : ∀ v, (U v).Nonempty) {G : SimpleGraph V} {r : V}
    (hr : IsStarCenteredAt G r) :
    costMax U G ≤ 2 * robustCost U G := by
  have h := star_costMax_le_of_bound hU hr (β := 1) (by norm_num) fun a b c o hbc ↦ by
    simpa using lemma_ptolemaic_triangle hpto hbc o
  simpa using h

/-- **Corollary 4 (`cor:star`, `main.tex:844-849`)**: For any star (or star subgraph) `G` in an
arbitrary pseudometric space, `c^{max}(G) ≤ 3 c(G)`. -/
theorem cor_stars [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) {G : SimpleGraph V} {r : V} (hr : IsStarCenteredAt G r) :
    costMax U G ≤ 3 * robustCost U G := by
  have h := star_costMax_le_of_bound hU hr (β := 3 / 2) (by norm_num) fun a b c o hbc ↦
    lemma_triangle_any_distance hbc o
  linarith

/-- Points of the finite metric space for Proposition 8 (`prop:tight-stars`, `main.tex:853-870`):
`Sum.inl i` models `u_1^i` (center positions) and `Sum.inr i` models `u_i` (leaf positions) for
`i ∈ Fin m` (`m = n - 1`). -/
abbrev TightStarPoint (m : ℕ) : Type := Fin m ⊕ Fin m

/-- Distance function on `TightStarPoint m` (`main.tex:861-864`): `2/3` between distinct points on
the same side, `1` between paired points `(inl i, inr i)`, and `1/3` between unpaired points
`(inl j, inr i)` (`j ≠ i`). -/
noncomputable def tightStarDist {m : ℕ} : TightStarPoint m → TightStarPoint m → ℝ
  | .inl i, .inl j => if i = j then 0 else 2 / 3
  | .inr i, .inr j => if i = j then 0 else 2 / 3
  | .inl i, .inr j => if i = j then 1 else 1 / 3
  | .inr i, .inl j => if i = j then 1 else 1 / 3

private theorem tightStarDist_self {m : ℕ} (x : TightStarPoint m) : tightStarDist x x = 0 := by
  cases x <;> simp [tightStarDist]

private theorem tightStarDist_comm {m : ℕ} (x y : TightStarPoint m) :
    tightStarDist x y = tightStarDist y x := by
  cases x <;> cases y <;> simp only [tightStarDist, eq_comm]

private theorem tightStarDist_triangle {m : ℕ} (x y z : TightStarPoint m) :
    tightStarDist x z ≤ tightStarDist x y + tightStarDist y z := by
  cases x <;> cases y <;> cases z <;> simp only [tightStarDist] <;>
    split_ifs <;> first | (norm_num; done) | grind

private theorem tightStarDist_eq_zero {m : ℕ} {x y : TightStarPoint m}
    (h : tightStarDist x y = 0) : x = y := by
  cases x <;> cases y <;> simp only [tightStarDist] at h <;>
    split_ifs at h <;> simp_all

/-- Metric space structure on `TightStarPoint m` (`main.tex:865`). -/
noncomputable instance instMetricSpaceTightStarPoint (m : ℕ) : MetricSpace (TightStarPoint m) where
  dist := tightStarDist
  dist_self := by exact tightStarDist_self
  dist_comm := by exact tightStarDist_comm
  dist_triangle := by exact tightStarDist_triangle
  eq_of_dist_eq_zero := by exact tightStarDist_eq_zero

/-- **Proposition 8 (`prop:tight-stars`, `main.tex:853-870`)**: For any spanning star `G` on
`n ≥ 2` vertices, there exists a finite metric space `TightStarPoint (n - 1)` and nonempty
uncertainty sets `U` such that `c(G) = (n + 1) / 3 > 0`, `c^{max}(G) = n - 1`, and
`c^{max}(G) = (3 (n - 1) / (n + 1)) c(G)`. -/
theorem prop_tight_stars [Fintype V] {G : SimpleGraph V} (hG : IsStar G)
    (hn : 2 ≤ Fintype.card V) :
    ∃ U : V → Finset (TightStarPoint (Fintype.card V - 1)), (∀ v, (U v).Nonempty) ∧
      robustCost U G = ((Fintype.card V : ℝ) + 1) / 3 ∧
      costMax U G = (Fintype.card V : ℝ) - 1 ∧
      costMax U G = (3 * ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) + 1)) *
        robustCost U G := by
  classical
  obtain ⟨r, hr⟩ := (isStar_iff G).mp hG
  set n := Fintype.card V
  set m := n - 1
  have hm_pos : 0 < m := by omega
  have hcard_leaves : Fintype.card {v : V // v ≠ r} = m := by
    rw [Fintype.card_subtype_compl, show Fintype.card {v : V // v = r} = 1 from Fintype.card_unique]
  let leafEquiv : {v : V // v ≠ r} ≃ Fin m :=
    (Fintype.equivFin _).trans (finCongr hcard_leaves)
  let U : V → Finset (TightStarPoint m) := fun v ↦
    if hv : v = r then (Finset.univ : Finset (Fin m)).image Sum.inl
    else {Sum.inr (leafEquiv ⟨v, hv⟩)}
  have hU : ∀ v, (U v).Nonempty := fun v ↦ by
    dsimp [U]
    split_ifs
    · exact ⟨Sum.inl ⟨0, hm_pos⟩, Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩⟩
    · exact Finset.singleton_nonempty _
  have hdist_eq : ∀ x y : TightStarPoint m, dist x y = tightStarDist x y := fun _ _ ↦ rfl
  have hedgeFinset : G.edgeFinset =
      (Finset.univ : Finset {v : V // v ≠ r}).image (fun v ↦ s(r, v.1)) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, hr a b, Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
        · exact ⟨⟨b, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨a, ha⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨v, hv⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, hv⟩
        · exact Or.inr ⟨rfl, hv⟩
  have hsum_edges : ∀ f : Sym2 V → ℝ,
      ∑ e ∈ G.edgeFinset, f e = ∑ v : {v : V // v ≠ r}, f s(r, v.1) := by
    intro f
    rw [hedgeFinset, Finset.sum_image]
    intro a _ b _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact Subtype.ext h
    · exact (b.2 h1.symm).elim
  have hdmax_leaf : ∀ v : {v : V // v ≠ r}, dmax U r v.1 = 1 := by
    intro v
    apply le_antisymm
    · rw [dmax_le_iff (hU r) (hU v.1)]
      intro x hx y hy
      simp only [U, ↓reduceDIte, v.2, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx hy
      obtain ⟨j, rfl⟩ := hx
      subst hy
      rw [hdist_eq]; dsimp [tightStarDist]; split_ifs <;> norm_num
    · have hx : Sum.inl (leafEquiv v) ∈ U r := by
        simp only [U, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨leafEquiv v, rfl⟩
      have hy : Sum.inr (leafEquiv v) ∈ U v.1 := by simp [U, v.2]
      calc (1 : ℝ) = dist (Sum.inl (leafEquiv v)) (Sum.inr (leafEquiv v)) := by
              rw [hdist_eq]; simp [tightStarDist]
        _ ≤ dmax U r v.1 := dist_le_dmax hx hy
  have hcostMax : costMax U G = (n : ℝ) - 1 := by
    rw [costMax_eq_sum, hsum_edges]
    simp_rw [Sym2.lift_mk, hdmax_leaf]
    rw [Finset.sum_const, Finset.card_univ, hcard_leaves, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcost_u : ∀ u, IsRealization U u → graphCost u G = ((n : ℝ) + 1) / 3 := by
    intro u hu
    have hu' := (isRealization_iff U u).mp hu
    have hur : u r ∈ U r := hu' r
    simp only [U, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hur
    obtain ⟨k, hk⟩ := hur
    have hul : ∀ v : {v : V // v ≠ r}, u v.1 = Sum.inr (leafEquiv v) := fun v ↦ by
      simpa [U, v.2] using hu' v.1
    rw [graphCost_eq_sum, hsum_edges]
    simp_rw [sym2Weight_mk, ← hk, hul, hdist_eq, tightStarDist]
    rw [Fintype.sum_equiv leafEquiv _ (fun i : Fin m ↦ if k = i then (1 : ℝ) else 1 / 3)
      (fun _ ↦ rfl)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hfilt1 : (Finset.univ.filter (fun i : Fin m ↦ k = i)).card = 1 := by
      have hEq : Finset.univ.filter (fun i : Fin m ↦ k = i) = {k} := by
        ext i; simp [eq_comm]
      rw [hEq, Finset.card_singleton]
    have hfilt2 : (Finset.univ.filter (fun i : Fin m ↦ ¬ k = i)).card = m - 1 := by
      have hEq : Finset.univ.filter (fun i : Fin m ↦ ¬ k = i) = Finset.univ.erase k := by
        ext i; simp [ne_comm]
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    rw [hfilt1, hfilt2, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hrobust : robustCost U G = ((n : ℝ) + 1) / 3 := by
    apply le_antisymm
    · rw [robustCost_le_iff hU]
      intro u hu; exact (hcost_u u hu).le
    · obtain ⟨u, hu, hEq⟩ := exists_robustCost_attained hU G
      rw [← hEq, hcost_u u hu]
  refine ⟨U, hU, hrobust, hcostMax, ?_⟩
  rw [hcostMax, hrobust]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    linarith
  field_simp

end Stars

/-! ### 3. Trees (Section 2.3.5, `main.tex:873-887`) -/

section Trees

variable {V M : Type*}

/-- The star subgraph `S^w` in a rooted tree `(G, o)` consisting of edges from `w` to its
children (`main.tex:884`). -/
private def treeChildStar {G : SimpleGraph V} (hG : G.IsTree) (o w : V) : SimpleGraph V where
  Adj u v := (u = w ∧ hG.IsChild o w v) ∨ (v = w ∧ hG.IsChild o w u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> exact hc.ne rfl⟩

private theorem isStarCenteredAt_treeChildStar {G : SimpleGraph V} (hG : G.IsTree) (o w : V) :
    IsStarCenteredAt (treeChildStar hG o w) w := by
  rw [isStarCenteredAt_iff]
  rintro u v (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem disjoint_support_treeChildStar_same_parity {G : SimpleGraph V} (hG : G.IsTree)
    (o w₁ w₂ : V) (hne : w₁ ≠ w₂)
    (hpar : G.vertexLength o w₁ % 2 = G.vertexLength o w₂ % 2) :
    Disjoint (treeChildStar hG o w₁).support (treeChildStar hG o w₂).support := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨x₁, hx₁⟩ := hv₁
  obtain ⟨x₂, hx₂⟩ := hv₂
  rcases hx₁ with ⟨rfl, hc₁⟩ | ⟨rfl, hc₁⟩ <;> rcases hx₂ with ⟨rfl, hc₂⟩ | ⟨rfl, hc₂⟩
  · exact hne rfl
  · have hlen := hc₂.vertexLength_eq
    omega
  · have hlen := hc₁.vertexLength_eq
    omega
  · exact hne (hc₁.unique_parent hc₂)

/-- **Proposition 9 (`prop:tree`, `main.tex:879-887`)**: For any finite tree `G` in an arbitrary
pseudometric space, `c^{max}(G) ≤ 6 c(G)`. -/
theorem prop_tree [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) {G : SimpleGraph V} (hG : G.IsTree) :
    costMax U G ≤ 6 * robustCost U G := by
  classical
  obtain ⟨o⟩ := hG.connected.nonempty
  let S_even : Finset V := Finset.univ.filter (fun w ↦ G.vertexLength o w % 2 = 0)
  let S_odd : Finset V := Finset.univ.filter (fun w ↦ G.vertexLength o w % 2 = 1)
  let E_even : SimpleGraph V := S_even.sup (treeChildStar hG o)
  let E_odd : SimpleGraph V := S_odd.sup (treeChildStar hG o)
  have hcover : G = E_even ⊔ E_odd := by
    ext u v
    simp only [E_even, E_odd, S_even, S_odd, SimpleGraph.sup_adj, finset_sup_adj,
      Finset.mem_filter, Finset.mem_univ, true_and, treeChildStar]
    rw [hG.adj_iff_isChild_or_isChild (o := o)]
    constructor
    · rintro (hc | hc)
      · rcases Nat.mod_two_eq_zero_or_one (G.vertexLength o u) with h0 | h1
        · exact Or.inl ⟨u, h0, Or.inl ⟨rfl, hc⟩⟩
        · exact Or.inr ⟨u, h1, Or.inl ⟨rfl, hc⟩⟩
      · rcases Nat.mod_two_eq_zero_or_one (G.vertexLength o v) with h0 | h1
        · exact Or.inl ⟨v, h0, Or.inr ⟨rfl, hc⟩⟩
        · exact Or.inr ⟨v, h1, Or.inr ⟨rfl, hc⟩⟩
    · rintro (⟨w, _, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ | ⟨w, _, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩)
      · exact Or.inl hc
      · exact Or.inr hc
      · exact Or.inl hc
      · exact Or.inr hc
  have hstar_forest : ∀ (S : Finset V) (p : ℕ),
      (∀ w ∈ S, G.vertexLength o w % 2 = p) →
      costMax U (S.sup (treeChildStar hG o)) ≤ 3 * robustCost U (S.sup (treeChildStar hG o)) := by
    intro S p hSp
    by_cases hS : S.Nonempty
    · have hle := prop_graph_union_disjoint hU S hS (treeChildStar hG o) (fun _ ↦ 3)
        (fun w _ ↦ cor_stars hU (isStarCenteredAt_treeChildStar hG o w))
        (fun w₁ hw₁ w₂ hw₂ hne ↦
          disjoint_support_treeChildStar_same_parity hG o w₁ w₂ hne
            ((hSp w₁ hw₁).trans (hSp w₂ hw₂).symm))
      have hsup3 : S.sup' hS (fun _ ↦ (3 : ℝ)) = 3 := by
        apply le_antisymm
        · exact Finset.sup'_le hS _ fun _ _ ↦ le_rfl
        · obtain ⟨w, hw⟩ := hS
          exact Finset.le_sup' (fun _ : V ↦ (3 : ℝ)) hw
      rwa [hsup3] at hle
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hEmpty; simp
  have heven_le : costMax U E_even ≤ 3 * robustCost U E_even :=
    hstar_forest S_even 0 fun w hw ↦ (Finset.mem_filter.mp hw).2
  have hodd_le : costMax U E_odd ≤ 3 * robustCost U E_odd :=
    hstar_forest S_odd 1 fun w hw ↦ (Finset.mem_filter.mp hw).2
  rw [hcover]
  have h1 := costMax_sup_le U E_even E_odd
  have h2 := robustCost_mono hU (le_sup_left : E_even ≤ E_even ⊔ E_odd)
  have h3 := robustCost_mono hU (le_sup_right : E_odd ≤ E_even ⊔ E_odd)
  linarith

end Trees

end Papers.arxiv_2206_08187
