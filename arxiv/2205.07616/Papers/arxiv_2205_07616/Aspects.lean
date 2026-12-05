module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Hall, Liam P. Shaw, "The logic of
   planetary combination in Vettius Valens", arXiv:2205.07616 (v1),
   https://arxiv.org/abs/2205.07616. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2205_07616.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.FinCases

/-!
# Minimum Aspectual Relationships in Seven-Planet Horoscopes (`arXiv:2205.07616v1`)

Formalization of Fact 1 and the extremal aspect-count theorem $I_{\mathrm{aspect}}^{\min} = 9$
($I_{\mathrm{non\text{-}aspect}}^{\max} = 12$) for placements of seven planets in the twelve
signs of the zodiac, from Claire Hall and Liam P. Shaw,
*The logic of planetary combination in Vettius Valens* (`arXiv:2205.07616v1`,
`valens.tex`).

## Main declarations

* `Papers.arxiv_2205_07616.fact1_aspect_of_nonAspect`: Fact 1 (`valens.tex`, lines 605–608):
  if planet $A$ is not in aspect with planets $B$ and $C$, then $B$ and $C$ are in aspect.
* `Papers.arxiv_2205_07616.nonAspectGraph_cliqueFree_three`: the non-aspectual graph of any
  zodiac configuration is triangle-free.
* `Papers.arxiv_2205_07616.nonAspectGraph_isBipartiteWith`: the non-aspectual graph is
  bipartite between even and odd zodiac signs.
* `Papers.arxiv_2205_07616.nonAspectCount_le_twelve`,
  `Papers.arxiv_2205_07616.nine_le_aspectCount`: any seven-planet configuration has at most
  `12` non-aspectual pairs and at least `9` aspectual pairs (`valens.tex`, lines 157, 596–628),
  proved via the paper's degree case split (`Case 1` and `Case 2`) as well as Turán/Mantel.
* `Papers.arxiv_2205_07616.sharpHoroscope`,
  `Papers.arxiv_2205_07616.aspectCount_min_eq_nine`,
  `Papers.arxiv_2205_07616.nonAspectCount_max_eq_twelve`: explicit sharpness witness showing
  that $I_{\mathrm{aspect}}^{\min} = 9$ and $I_{\mathrm{non\text{-}aspect}}^{\max} = 12$.

## Source correspondence

* Section 2.2 (`valens.tex`, line 157) & Appendix (`valens.tex`, lines 596–628):
  `fact1_aspect_of_nonAspect`, `nonAspectCount_le_ten_of_forall_degree_le_three`,
  `nonAspectCount_le_twelve_of_exists_four_le_degree`, `nonAspectCount_le_twelve`,
  `nine_le_aspectCount`, `aspectCount_min_eq_nine`, `nonAspectCount_max_eq_twelve`.

## Formalization notes

In `valens.tex` line 618 (Case 1), when $e$ links to $w,x,y,z$, the seventh planet $f$ may
simultaneously have non-aspectual links to both $a$ and $e$ (2 links $\le 4$), so the $+4$
bound still holds (`case1_subcase_ten_ae_witness`). In line 620, after observing that $f$ adds
at most $+5$ links, the text writes $4 + 1 + 4 = 9$ instead of $4 + 1 + 5 = 10$ (still $\le 12$;
see `case1_subcase_ten_witness` and `README.md#formalization-notes`).
-/

public section

open Finset

namespace Papers.arxiv_2205_07616

/-! ### Fact 1: Triangle-freeness and bipartiteness of the non-aspect relation -/

/-- **Fact 1** (`valens.tex`, lines 605–608): if zodiac position `a` is non-aspectual with
both `b` and `c`, then `b` and `c` are in aspect with each other. -/
theorem fact1_aspect_of_nonAspect {a b c : ZMod 12}
    (hab : IsNonAspectual a b) (hac : IsNonAspectual a c) :
    IsAspectual b c := by
  have hb := (isNonAspectual_iff_sub_mem a b).1 hab
  have hc := (isNonAspectual_iff_sub_mem a c).1 hac
  have hbc : IsAspectual (b - a) (c - a) := by
    rcases hb with hb | hb | hb | hb <;> rcases hc with hc | hc | hc | hc <;>
      simp only [hb, hc] <;> decide
  simpa [isAspectual_iff, zodiacDist_sub_right] using hbc

/-- Equivalent graph formulation of Fact 1: for any planet set `α` and configuration
`z : α → ZMod 12`, `nonAspectGraph z` is triangle-free (`CliqueFree 3`). -/
theorem nonAspectGraph_cliqueFree_three {α : Type*} (z : α → ZMod 12) :
    (nonAspectGraph z).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.1 hs.card_eq
  have hab : (nonAspectGraph z).Adj a b := hs.isClique (by simp) (by simp) hab_ne
  have hac : (nonAspectGraph z).Adj a c := hs.isClique (by simp) (by simp) hac_ne
  have hbc : (nonAspectGraph z).Adj b c := hs.isClique (by simp) (by simp) hbc_ne
  have hfact := fact1_aspect_of_nonAspect
    ((nonAspectGraph_adj z a b).1 hab).2 ((nonAspectGraph_adj z a c).1 hac).2
  exact (isNonAspectual_iff_not_isAspectual (z b) (z c)).1
    ((nonAspectGraph_adj z b c).1 hbc).2 hfact

/-- Every non-aspectual graph is bipartite between planets in even zodiac signs and planets in
odd zodiac signs. -/
theorem nonAspectGraph_isBipartiteWith {α : Type*} (z : α → ZMod 12) :
    (nonAspectGraph z).IsBipartiteWith {p | (z p).val % 2 = 0} {p | (z p).val % 2 = 1} where
  disjoint := by
    rw [Set.disjoint_left]
    intro p hp0 hp1
    simp only [Set.mem_ofPred_eq] at hp0 hp1
    omega
  mem_of_adj p q hpq := by
    have hpar := parity_ne_of_isNonAspectual ((nonAspectGraph_adj z p q).1 hpq).2
    simp only [Set.mem_ofPred_eq]
    rcases Nat.mod_two_eq_zero_or_one (z p).val with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one (z q).val with hq | hq <;>
      omega

/-! ### Paper's Case 1 / Case 2 proof of `nonAspectCount z ≤ 12` -/

section TwoCaseProof

private lemma card_filter_incidence_le {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) (T : Finset α)
    (H : Finset (Sym2 α))
    (hH : ∀ ed ∈ H, ed ∈ G.edgeFinset ∧ u ∈ ed ∧ ∀ w ∈ ed, w ≠ u → w ∈ T) :
    #H ≤ #(T.filter (G.Adj u ·)) := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun ed ↦ if hu : u ∈ ed then hu.other else u) ?_ ?_
  · intro ed hed
    obtain ⟨heG, hu, hT⟩ := hH ed hed
    have hmk : s(u, hu.other) = ed := Sym2.other_spec hu
    have hadj : G.Adj u hu.other := by
      rw [SimpleGraph.mem_edgeFinset, ← hmk] at heG
      exact (G.mem_edgeSet).1 heG
    have hmem : hu.other ∈ T :=
      hT hu.other (Sym2.other_mem hu) hadj.ne.symm
    dsimp only
    split_ifs
    exact Finset.mem_filter.2 ⟨hmem, hadj⟩
  · intro ed₁ hed₁ ed₂ hed₂ heq
    have hu₁ : u ∈ ed₁ := (hH ed₁ hed₁).2.1
    have hu₂ : u ∈ ed₂ := (hH ed₂ hed₂).2.1
    dsimp only at heq
    split_ifs at heq
    calc
      ed₁ = s(u, hu₁.other) := (Sym2.other_spec hu₁).symm
      _ = s(u, hu₂.other) := congrArg (fun w ↦ s(u, w)) heq
      _ = ed₂ := Sym2.other_spec hu₂

/-- **Case 2** (`valens.tex`, lines 622–625): if every planet has at most 3 non-aspectual
links, then $2 I_{\mathrm{non\text{-}aspect}} \le 3 \times 7 = 21$, so
$I_{\mathrm{non\text{-}aspect}} \le 10$. -/
theorem nonAspectCount_le_ten_of_forall_degree_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 7) (z : α → ZMod 12)
    (hdeg : ∀ v : α, (nonAspectGraph z).degree v ≤ 3) :
    nonAspectCount z ≤ 10 := by
  classical
  have hsum := (nonAspectGraph z).sum_degrees_eq_twice_card_edges
  have hle : ∑ v : α, (nonAspectGraph z).degree v ≤ ∑ _v : α, 3 :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hle
  rw [nonAspectCount_eq_card_edgeFinset]
  omega

/-- **Case 1** (`valens.tex`, lines 612–620): if some planet has at least 4 non-aspectual
links, then $I_{\mathrm{non\text{-}aspect}} \le 12$. -/
theorem nonAspectCount_le_twelve_of_exists_four_le_degree {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 7) (z : α → ZMod 12)
    (hex : ∃ a : α, 4 ≤ (nonAspectGraph z).degree a) :
    nonAspectCount z ≤ 12 := by
  classical
  let G := nonAspectGraph z
  obtain ⟨a, ha⟩ := hex
  rw [← G.card_neighborFinset_eq_degree] at ha
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq ha
  have haS : a ∉ S := fun h ↦ G.notMem_neighborFinset_self a (hSsub h)
  have hSa : ∀ v ∈ S, G.Adj a v := fun v hv ↦ (G.mem_neighborFinset a v).1 (hSsub hv)
  have hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hf := fact1_aspect_of_nonAspect
      ((nonAspectGraph_adj z a u).1 (hSa u hu)).2
      ((nonAspectGraph_adj z a v).1 (hSa v hv)).2
    exact (isNonAspectual_iff_not_isAspectual (z u) (z v)).1
      ((nonAspectGraph_adj z u v).1 huv).2 hf
  have hInsCard : #(insert a S) = 5 := by
    rw [Finset.card_insert_of_notMem haS, hScard]
  let R : Finset α := Finset.univ \ insert a S
  have hRcard : #R = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hInsCard]
  obtain ⟨e, f, hef, hRef⟩ := Finset.card_eq_two.1 hRcard
  have he_not : e ∉ insert a S :=
    (Finset.mem_sdiff.1 (hRef ▸ Finset.mem_insert_self e {f})).2
  have hf_not : f ∉ insert a S :=
    (Finset.mem_sdiff.1 (hRef ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f))).2
  have hfS : f ∉ S := fun h ↦ hf_not (Finset.mem_insert_of_mem h)
  let E := G.edgeFinset
  let Ea := E.filter (fun ed ↦ a ∈ ed)
  let Ee := (E \ Ea).filter (fun ed ↦ e ∈ ed)
  let Ef := ((E \ Ea) \ Ee).filter (fun ed ↦ f ∈ ed)
  have hEcover : E ⊆ Ea ∪ (Ee ∪ Ef) := by
    intro ed hed
    induction ed using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.1 hed
      have hu_mem : u = a ∨ u ∈ S ∨ u = e ∨ u = f := by
        by_cases hua : u ∈ insert a S
        · exact (Finset.mem_insert.1 hua).imp id Or.inl
        · have huR : u ∈ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hua⟩
          rw [hRef, Finset.mem_insert, Finset.mem_singleton] at huR
          exact Or.inr (Or.inr huR)
      have hv_mem : v = a ∨ v ∈ S ∨ v = e ∨ v = f := by
        by_cases hva : v ∈ insert a S
        · exact (Finset.mem_insert.1 hva).imp id Or.inl
        · have hvR : v ∈ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hva⟩
          rw [hRef, Finset.mem_insert, Finset.mem_singleton] at hvR
          exact Or.inr (Or.inr hvR)
      by_cases haed : a ∈ s(u, v)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hed, haed⟩)
      · have hed_sdiff : s(u, v) ∈ E \ Ea :=
          Finset.mem_sdiff.2 ⟨hed, fun h ↦ haed (Finset.mem_filter.1 h).2⟩
        by_cases heed : e ∈ s(u, v)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hed_sdiff, heed⟩))
        · have hfed : f ∈ s(u, v) := by
            have hua : u ≠ a := fun h ↦ haed (h ▸ Sym2.mem_mk_left u v)
            have hva : v ≠ a := fun h ↦ haed (h ▸ Sym2.mem_mk_right u v)
            have hue : u ≠ e := fun h ↦ heed (h ▸ Sym2.mem_mk_left u v)
            have hve : v ≠ e := fun h ↦ heed (h ▸ Sym2.mem_mk_right u v)
            rcases hu_mem with rfl | huS | rfl | rfl
            · exact absurd rfl hua
            · rcases hv_mem with rfl | hvS | rfl | rfl
              · exact absurd rfl hva
              · exact absurd hadj (hS_indep u huS v hvS)
              · exact absurd rfl hve
              · exact Sym2.mem_mk_right u v
            · exact absurd rfl hue
            · exact Sym2.mem_mk_left u v
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hed_sdiff,
              fun h ↦ heed (Finset.mem_filter.1 h).2⟩, hfed⟩))
  have hEcard : #E ≤ #Ea + #Ee + #Ef := by
    calc
      #E ≤ #(Ea ∪ (Ee ∪ Ef)) := Finset.card_le_card hEcover
      _ ≤ #Ea + #(Ee ∪ Ef) := Finset.card_union_le _ _
      _ ≤ #Ea + (#Ee + #Ef) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = #Ea + #Ee + #Ef := by omega
  have hEa_le : #Ea ≤ 4 + (if G.Adj a e then 1 else 0) + (if G.Adj a f then 1 else 0) := by
    have hsub : #Ea ≤ #((insert e (insert f S)).filter (G.Adj a ·)) := by
      refine card_filter_incidence_le G a (insert e (insert f S)) Ea fun ed hed ↦ ?_
      obtain ⟨heG, ha⟩ := Finset.mem_filter.1 hed
      refine ⟨heG, ha, fun w hw hwa ↦ ?_⟩
      by_cases hwS : w ∈ S
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)
      · have hwR : w ∈ R :=
          Finset.mem_sdiff.2 ⟨Finset.mem_univ w, by simp [Finset.mem_insert, hwa, hwS]⟩
        rw [hRef, Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hsplit : #((insert e (insert f S)).filter (G.Adj a ·)) ≤
        #(S.filter (G.Adj a ·)) + (if G.Adj a e then 1 else 0) +
          (if G.Adj a f then 1 else 0) := by
      have hf1 : ((insert e (insert f S)).filter (G.Adj a ·)) ⊆
          (S.filter (G.Adj a ·)) ∪ (if G.Adj a e then {e} else ∅) ∪
            (if G.Adj a f then {f} else ∅) := by
        intro w hw
        obtain ⟨hwmem, hadj⟩ := Finset.mem_filter.1 hw
        rcases Finset.mem_insert.1 hwmem with rfl | hwmem
        · simp [hadj]
        · rcases Finset.mem_insert.1 hwmem with rfl | hwS
          · simp [hadj]
          · simp [hwS, hadj]
      calc
        #((insert e (insert f S)).filter (G.Adj a ·))
            ≤ #((S.filter (G.Adj a ·)) ∪ (if G.Adj a e then {e} else ∅) ∪
                (if G.Adj a f then {f} else ∅)) := Finset.card_le_card hf1
        _ ≤ #(S.filter (G.Adj a ·) ∪ (if G.Adj a e then {e} else ∅)) +
              #(if G.Adj a f then ({f} : Finset α) else ∅) := Finset.card_union_le _ _
        _ ≤ #(S.filter (G.Adj a ·)) + #(if G.Adj a e then ({e} : Finset α) else ∅) +
              #(if G.Adj a f then ({f} : Finset α) else ∅) :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = #(S.filter (G.Adj a ·)) + (if G.Adj a e then 1 else 0) +
              (if G.Adj a f then 1 else 0) := by
            split_ifs <;> simp
    have hSfil : #(S.filter (G.Adj a ·)) ≤ 4 :=
      (Finset.card_filter_le S _).trans_eq hScard
    omega
  have hEe_le : #Ee ≤ #((insert f S).filter (G.Adj e ·)) := by
    refine card_filter_incidence_le G e (insert f S) Ee fun ed hed ↦ ?_
    obtain ⟨hed_sdiff, he⟩ := Finset.mem_filter.1 hed
    obtain ⟨heG, hed_not_a⟩ := Finset.mem_sdiff.1 hed_sdiff
    refine ⟨heG, he, fun w hw hwe ↦ ?_⟩
    have hwa : w ≠ a := fun h ↦ hed_not_a (Finset.mem_filter.2 ⟨heG, h ▸ hw⟩)
    by_cases hwS : w ∈ S
    · exact Finset.mem_insert_of_mem hwS
    · have hwR : w ∈ R :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ w, by simp [Finset.mem_insert, hwa, hwS]⟩
      rw [hRef, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · exact absurd rfl hwe
      · exact Finset.mem_insert_self _ _
  have hEf_le : #Ef ≤ #(S.filter (G.Adj f ·)) := by
    refine card_filter_incidence_le G f S Ef fun ed hed ↦ ?_
    obtain ⟨hed_sdiff, hf⟩ := Finset.mem_filter.1 hed
    obtain ⟨hed_sdiff2, hed_not_e⟩ := Finset.mem_sdiff.1 hed_sdiff
    obtain ⟨heG, hed_not_a⟩ := Finset.mem_sdiff.1 hed_sdiff2
    refine ⟨heG, hf, fun w hw hwf ↦ ?_⟩
    have hwa : w ≠ a := fun h ↦ hed_not_a (Finset.mem_filter.2 ⟨heG, h ▸ hw⟩)
    have hwe : w ≠ e := fun h ↦ hed_not_e (Finset.mem_filter.2 ⟨hed_sdiff2, h ▸ hw⟩)
    by_contra hwS
    have hwR : w ∈ R :=
      Finset.mem_sdiff.2 ⟨Finset.mem_univ w, by simp [Finset.mem_insert, hwa, hwS]⟩
    rw [hRef, Finset.mem_insert, Finset.mem_singleton] at hwR
    rcases hwR with rfl | rfl <;> contradiction
  have h_no_tri : ∀ u ∈ S, ¬ (G.Adj a e ∧ G.Adj e u) := by
    intro u hu ⟨hae, heu⟩
    have hfa := fact1_aspect_of_nonAspect
      ((nonAspectGraph_adj z a e).1 hae).2 ((nonAspectGraph_adj z a u).1 (hSa u hu)).2
    exact (isNonAspectual_iff_not_isAspectual (z e) (z u)).1
      ((nonAspectGraph_adj z e u).1 heu).2 hfa
  have h_no_trif : ∀ u ∈ S, ¬ (G.Adj a f ∧ G.Adj f u) := by
    intro u hu ⟨haf, hfu⟩
    have hfa := fact1_aspect_of_nonAspect
      ((nonAspectGraph_adj z a f).1 haf).2 ((nonAspectGraph_adj z a u).1 (hSa u hu)).2
    exact (isNonAspectual_iff_not_isAspectual (z f) (z u)).1
      ((nonAspectGraph_adj z f u).1 hfu).2 hfa
  have h_no_tri_aef : ¬ (G.Adj a e ∧ G.Adj a f ∧ G.Adj e f) := by
    rintro ⟨hae, haf, hef_adj⟩
    have hfa := fact1_aspect_of_nonAspect
      ((nonAspectGraph_adj z a e).1 hae).2 ((nonAspectGraph_adj z a f).1 haf).2
    exact (isNonAspectual_iff_not_isAspectual (z e) (z f)).1
      ((nonAspectGraph_adj z e f).1 hef_adj).2 hfa
  have h_efS_disj : G.Adj e f → Disjoint (S.filter (G.Adj e ·)) (S.filter (G.Adj f ·)) := by
    intro hef_adj
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have heu : G.Adj e u := (Finset.mem_filter.1 hu1).2
    have hfu : G.Adj f u := (Finset.mem_filter.1 hu2).2
    have hfa := fact1_aspect_of_nonAspect
      ((nonAspectGraph_adj z e u).1 heu).2 ((nonAspectGraph_adj z e f).1 hef_adj).2
    exact (isNonAspectual_iff_not_isAspectual (z u) (z f)).1
      ((nonAspectGraph_adj z u f).1 hfu.symm).2 hfa
  rw [nonAspectCount_eq_card_edgeFinset]
  change #E ≤ 12
  by_cases hae : G.Adj a e <;> by_cases haf : G.Adj a f
  · have he_fil : (insert f S).filter (G.Adj e ·) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hwmem, hew⟩ := Finset.mem_filter.1 hw
      rcases Finset.mem_insert.1 hwmem with rfl | hwS
      · exact h_no_tri_aef ⟨hae, haf, hew⟩
      · exact h_no_tri w hwS ⟨hae, hew⟩
    have hf_fil : S.filter (G.Adj f ·) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact h_no_trif w (Finset.mem_filter.1 hw).1 ⟨haf, (Finset.mem_filter.1 hw).2⟩
    rw [he_fil, Finset.card_empty] at hEe_le
    rw [hf_fil, Finset.card_empty] at hEf_le
    simp only [hae, haf, ↓reduceIte] at hEa_le
    omega
  · have he_fil : (insert f S).filter (G.Adj e ·) ⊆ {f} := by
      intro w hw
      obtain ⟨hwmem, hew⟩ := Finset.mem_filter.1 hw
      rcases Finset.mem_insert.1 hwmem with rfl | hwS
      · exact Finset.mem_singleton_self w
      · exact absurd ⟨hae, hew⟩ (h_no_tri w hwS)
    have he_le1 : #Ee ≤ 1 := hEe_le.trans ((Finset.card_le_card he_fil).trans_eq (by simp))
    have hf_le4 : #Ef ≤ 4 := hEf_le.trans ((Finset.card_filter_le S _).trans_eq hScard)
    simp only [hae, haf, ↓reduceIte] at hEa_le
    omega
  · have hf_fil : S.filter (G.Adj f ·) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact h_no_trif w (Finset.mem_filter.1 hw).1 ⟨haf, (Finset.mem_filter.1 hw).2⟩
    have he_le5 : #Ee ≤ 5 := by
      refine hEe_le.trans ((Finset.card_filter_le (insert f S) _).trans_eq ?_)
      rw [Finset.card_insert_of_notMem hfS, hScard]
    rw [hf_fil, Finset.card_empty] at hEf_le
    simp only [hae, haf, ↓reduceIte] at hEa_le
    omega
  · simp only [hae, haf, ↓reduceIte] at hEa_le
    by_cases hef_adj : G.Adj e f
    · have he_split : #((insert f S).filter (G.Adj e ·)) ≤ 1 + #(S.filter (G.Adj e ·)) := by
        calc
          #((insert f S).filter (G.Adj e ·))
              ≤ #({f} ∪ S.filter (G.Adj e ·)) := by
                refine Finset.card_le_card fun w hw ↦ ?_
                obtain ⟨hwmem, hew⟩ := Finset.mem_filter.1 hw
                rcases Finset.mem_insert.1 hwmem with rfl | hwS
                · simp
                · simp [hwS, hew]
          _ ≤ #({f} : Finset α) + #(S.filter (G.Adj e ·)) := Finset.card_union_le _ _
          _ = 1 + #(S.filter (G.Adj e ·)) := by simp
      have h_disj_sum : #(S.filter (G.Adj e ·)) + #(S.filter (G.Adj f ·)) ≤ 4 := by
        rw [← Finset.card_union_of_disjoint (h_efS_disj hef_adj)]
        exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))).trans_eq hScard
      omega
    · have he_fil : (insert f S).filter (G.Adj e ·) = S.filter (G.Adj e ·) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hwS, hew⟩
          · exact absurd hew hef_adj
          · exact ⟨hwS, hew⟩
        · rintro ⟨hwS, hew⟩
          exact ⟨Or.inr hwS, hew⟩
      have he_le4 : #Ee ≤ 4 :=
        hEe_le.trans (he_fil ▸ (Finset.card_filter_le S _).trans_eq hScard)
      have hf_le4 : #Ef ≤ 4 := hEf_le.trans ((Finset.card_filter_le S _).trans_eq hScard)
      omega

end TwoCaseProof

/-! ### Main bounds, Turán/bipartite corroboration, and sharpness (`I_aspect^{min} = 9`) -/

/-- Main upper bound via the paper's Case 1 / Case 2 proof (`valens.tex`, lines 599, 610–628):
every seven-planet configuration has at most `12` non-aspectual pairs. -/
theorem nonAspectCount_le_twelve {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 7) (z : α → ZMod 12) :
    nonAspectCount z ≤ 12 := by
  by_cases hex : ∃ a : α, 4 ≤ (nonAspectGraph z).degree a
  · exact nonAspectCount_le_twelve_of_exists_four_le_degree hcard z hex
  · push Not at hex
    have hdeg : ∀ v : α, (nonAspectGraph z).degree v ≤ 3 := fun v ↦ Nat.lt_succ_iff.1 (hex v)
    exact (nonAspectCount_le_ten_of_forall_degree_le_three hcard z hdeg).trans (by decide)

/-- Alternative proof via Fact 1 (`nonAspectGraph_cliqueFree_three`) and Mantel/Turán's theorem
(`turanNumber 7 2 = 7^2 / 4 = 12`). -/
theorem nonAspectCount_le_twelve_turan {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 7) (z : α → ZMod 12) :
    nonAspectCount z ≤ 12 := by
  classical
  rw [nonAspectCount_eq_card_edgeFinset]
  calc
    #(nonAspectGraph z).edgeFinset
        ≤ SimpleGraph.turanNumber (Fintype.card α) 2 :=
          (nonAspectGraph_cliqueFree_three z).card_edgeFinset_le
    _ = Fintype.card α ^ 2 / 4 := SimpleGraph.turanNumber_two
    _ = 12 := by rw [hcard]; decide

/-- **Main Theorem** (`valens.tex`, lines 157, 596, 628): every placement of seven planets in the
twelve zodiac signs produces at least `9` aspectual relationships. -/
theorem nine_le_aspectCount {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 7) (z : α → ZMod 12) :
    9 ≤ aspectCount z := by
  have hsum := aspectCount_add_nonAspectCount_of_card_seven hcard z
  have hle := nonAspectCount_le_twelve hcard z
  omega

/-- Specialization of `nonAspectCount_le_twelve` to `Planet`. -/
theorem nonAspectCount_planet_le_twelve (z : Planet → ZMod 12) : nonAspectCount z ≤ 12 :=
  nonAspectCount_le_twelve card_planet z

/-- Specialization of `nine_le_aspectCount` to `Planet`. -/
theorem nine_le_aspectCount_planet (z : Planet → ZMod 12) : 9 ≤ aspectCount z :=
  nine_le_aspectCount card_planet z

/-- Explicit extremal seven-planet configuration (`0101010`: four planets in Aries `0` and three
in Taurus `1`) achieving $I_{\mathrm{non\text{-}aspect}} = 12$ and $I_{\mathrm{aspect}} = 9$. -/
def sharpHoroscope (p : Planet) : ZMod 12 :=
  match p with
  | .saturn => 0
  | .jupiter => 1
  | .mars => 0
  | .sun => 1
  | .venus => 0
  | .mercury => 1
  | .moon => 0

/-- `sharpHoroscope` attains the maximum `12` non-aspectual pairs. -/
theorem sharpHoroscope_nonAspectCount : nonAspectCount sharpHoroscope = 12 := by
  rw [nonAspectCount_eq_card_edgeFinset]
  decide

/-- `sharpHoroscope` attains the minimum `9` aspectual pairs. -/
theorem sharpHoroscope_aspectCount : aspectCount sharpHoroscope = 9 := by
  have hsum := aspectCount_add_nonAspectCount_of_card_seven card_planet sharpHoroscope
  rw [sharpHoroscope_nonAspectCount] at hsum
  omega

/-- Exact minimum theorem: $I_{\mathrm{aspect}}^{\min} = 9$ (`valens.tex`, line 596). -/
theorem aspectCount_min_eq_nine :
    (∀ z : Planet → ZMod 12, 9 ≤ aspectCount z) ∧
      ∃ z : Planet → ZMod 12, aspectCount z = 9 :=
  ⟨nine_le_aspectCount_planet, sharpHoroscope, sharpHoroscope_aspectCount⟩

/-- Exact maximum theorem: $I_{\mathrm{non\text{-}aspect}}^{\max} = 12$ (`valens.tex`, line 599). -/
theorem nonAspectCount_max_eq_twelve :
    (∀ z : Planet → ZMod 12, nonAspectCount z ≤ 12) ∧
      ∃ z : Planet → ZMod 12, nonAspectCount z = 12 :=
  ⟨nonAspectCount_planet_le_twelve, sharpHoroscope, sharpHoroscope_nonAspectCount⟩

/-! ### Case 1 subcase witnesses (`valens.tex`, lines 618–620) -/

/-- Witness for `valens.tex` line 618: placing `a, e` in sign `0` and `w, x, y, z, f` in sign `1`
(`0111101`) gives `e` linking to `{w, x, y, z}` (`+4`), and `f` simultaneously linking to **both**
`a` and `e` (`+2 ≤ 4`, total `10 ≤ 12`). -/
def case1AeWitness (p : Planet) : ZMod 12 :=
  match p with
  | .saturn => 0
  | .jupiter => 1
  | .mars => 1
  | .sun => 1
  | .venus => 1
  | .mercury => 0
  | .moon => 1

/-- In `case1AeWitness`, `moon` (`f`) is non-aspectually linked to both `saturn` (`a`) and
`mercury` (`e`), while the total non-aspect count is `10 ≤ 12`. -/
theorem case1_subcase_ten_ae_witness :
    (nonAspectGraph case1AeWitness).Adj .moon .saturn ∧
    (nonAspectGraph case1AeWitness).Adj .moon .mercury ∧
    nonAspectCount case1AeWitness = 10 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [nonAspectCount_eq_card_edgeFinset]
  decide

/-- Witness for `valens.tex` line 620: placing `a, f` in sign `0` and `w, x, y, z, e` in sign `1`
(`0111110`) realizes the subcase where `e` links to `a` (`+1`) and `f` links to `{e, w, x, y, z}`
(`+5`), giving `4 + 1 + 5 = 10` non-aspectual pairs rather than `4 + 1 + 4 = 9`. -/
def case1TenWitness (p : Planet) : ZMod 12 :=
  match p with
  | .saturn => 0
  | .jupiter => 1
  | .mars => 1
  | .sun => 1
  | .venus => 1
  | .mercury => 1
  | .moon => 0

/-- `case1TenWitness` realizes `4 + 1 + 5 = 10` non-aspectual links (`> 9`, `≤ 12`). -/
theorem case1_subcase_ten_witness :
    (nonAspectGraph case1TenWitness).degree .saturn = 5 ∧
    (nonAspectGraph case1TenWitness).degree .moon = 5 ∧
    nonAspectCount case1TenWitness = 10 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [nonAspectCount_eq_card_edgeFinset]
  decide

end Papers.arxiv_2205_07616
