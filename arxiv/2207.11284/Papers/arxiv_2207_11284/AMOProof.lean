module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Naifeng Zhang, Marijn J. H.
   Heule, "Towards the shortest DRAT proof of the Pigeonhole Principle", arXiv:2207.11284,
   https://arxiv.org/abs/2207.11284. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11284.AMOEncoding

/-!
# Validity of the Grosof–Zhang–Heule $O(n^3)$ DRAT Proof

This module proves that the explicit DRAT proof `amoDRATProof n` constructed in
`Papers.arxiv_2207_11284.AMOEncoding` (Section 4 of `arXiv:2207.11284`) is a valid DRAT
refutation of `phpCNF n` for every `n ≥ 1`, under standard Lean axioms.

## Main results

* `Papers.arxiv_2207_11284.isRAT_derived_clause` and
  `Papers.arxiv_2207_11284.validDRATSteps_allDerivedClauses`: Phase-3 derived pairwise clauses
  are valid RAT steps (`main.tex:569-665`).
* `Papers.arxiv_2207_11284.validDRATSteps_amoIterClauses`: full iteration validity.
* `Papers.arxiv_2207_11284.amoDRATProof_valid`: for all `n ≥ 1`, `amoDRATProof n` is a valid
  DRAT refutation of `phpCNF n`.
* `Papers.arxiv_2207_11284.not_satisfiable_pigeonhole_via_amoDRAT`: unsatisfiability of
  `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` derived directly from `amoDRATProof_valid`.
* `Papers.arxiv_2207_11284.unnegated_group0_clause_not_isRAT`: compiling counterexample to the
  un-negated literal typo in `main.tex:590-591`.
-/

public section

namespace Papers.arxiv_2207_11284

open Cslib.Logic.PL

/-! ### Phase 3: Unified RAT Validity of Derived Pairwise Clauses (`main.tex:569-665`) -/

/-- Unified RAT validity lemma for every Phase-3 derived clause `[¬x(k, r, h), ¬u]`:
* Case A: `u = +x(k, q, h)` with `q < r ≤ k`;
* Case B: `u = ¬y(k, f₀, h)` with `2 * f₀ + 2 < r ≤ k` and `auxDefPos k f h ∈ F` for `f ≤ f₀`.
The hypothesis `hpos_occ` accounts for every clause `D ∈ F` containing `+x(k, r, h)`: it must be
`defPos1 k r h`, `defPos2 k r h`, or a clause already containing `u` (namely `auxDefPos k g h`
for the non-final group `g` containing both `u` and `x(k, r, h)`). -/
theorem isRAT_derived_clause {F : CNF PHPVar} {k r h : ℕ} {u : Literal PHPVar}
    (hr : r ≤ k) (hh : h < k)
    (hamo : HasLevelAMOProp F (k + 1))
    (hneg1 : ∀ q < r, defNeg1 k q h ∈ F)
    (hneg2 : ∀ q < r, defNeg2 k q h ∈ F)
    (hu_spec : (∃ q < r, u = (.x k q h, true)) ∨
      (∃ f₀, 2 * f₀ + 2 < r ∧ u = (.y k f₀ h, false) ∧ ∀ f ≤ f₀, auxDefPos k f h ∈ F))
    (hpos_occ : ∀ D ∈ F, (.x k r h, true) ∈ D →
      D = defPos1 k r h ∨ D = defPos2 k r h ∨ u ∈ D) :
    IsRAT F [(.x k r h, false), u.negate] (.x k r h, false) := by
  have hu_ne : u ≠ (.x k r h, true) := by
    rcases hu_spec with ⟨q, hqr, rfl⟩ | ⟨f₀, -, rfl, -⟩
    · simp only [ne_eq, Prod.mk.injEq, PHPVar.x.injEq]; omega
    · simp
  have hu_neg_ne : u.negate ≠ (.x k r h, false) := fun heq ↦ by
    apply hu_ne
    have := congrArg Std.Sat.Literal.negate heq
    simpa [Std.Sat.Literal.negate] using this
  have finish : ∀ (φ : CNF PHPVar), (∀ D ∈ F, D ∈ φ) → [] ∉ φ.unitPropagate →
      u ∈ φ.unitTrail → (∀ q < r, (.x k q h, false) ∈ φ.unitTrail) → False := by
    intro φ hFφ hno hu_tr hneg_x'
    rcases hu_spec with ⟨q, hqr, rfl⟩ | ⟨f₀, hf₀r, rfl, haux⟩
    · exact unitTrail_contradiction hu_tr (hneg_x' q hqr)
    · have hy_pos : ∀ f ≤ f₀, (.y k f h, true) ∈ φ.unitTrail := by
        intro f
        induction f with
        | zero =>
          intro h0
          have hc := hFφ _ (haux 0 h0)
          have hnd := auxDefPos_nodup k 0 h
          rw [auxDefPos_eq_list, groupFirstLit_zero] at hc hnd
          exact mem_unitTrail_of_quad_first hc hnd
            (hneg_x' 0 (by omega)) (hneg_x' 1 (by omega)) (hneg_x' 2 (by omega)) hno
        | succ f' ih =>
          intro hle
          have hy' : (.y k f' h, true) ∈ φ.unitTrail := ih (by omega)
          have hc := hFφ _ (haux (f' + 1) hle)
          have hnd := auxDefPos_nodup k (f' + 1) h
          rw [auxDefPos_eq_list, groupFirstLit_succ] at hc hnd
          exact mem_unitTrail_of_quad_first hc hnd (by simpa [Std.Sat.Literal.negate] using hy')
            (hneg_x' (2 * (f' + 1) + 1) (by omega)) (hneg_x' (2 * (f' + 1) + 2) (by omega)) hno
      exact unitTrail_contradiction (hy_pos f₀ le_rfl) hu_tr
  refine ⟨List.mem_cons_self, fun D hD hneg ↦ ?_⟩
  have hpos_in : (.x k r h, true) ∈ D := by simpa [Std.Sat.Literal.negate] using hneg
  rcases hpos_occ D hD hpos_in with rfl | rfl | huD
  · refine unitImplies_of_contradiction fun φ hFφ htrail hno ↦ ?_
    have hu_tr : u ∈ φ.unitTrail := by
      have hm := htrail u.negate
        (mem_resolvent.mpr (Or.inl ⟨by simp, hu_neg_ne⟩))
      simpa using hm
    have hx_rh : (.x (k + 1) r h, true) ∈ φ.unitTrail := by
      have hm := htrail (.x (k + 1) r h, false)
        (mem_resolvent.mpr (Or.inr ⟨mem_defPos1_iff.mpr (Or.inr rfl),
          by simp [Std.Sat.Literal.negate]⟩))
      simpa [Std.Sat.Literal.negate] using hm
    have hneg_k1h : (.x (k + 1) (k + 1) h, false) ∈ φ.unitTrail :=
      hamo φ hFφ hno h (by omega) r (by omega) (k + 1) le_rfl (by omega) hx_rh
    have hneg_x' : ∀ q < r, (.x k q h, false) ∈ φ.unitTrail := fun q hqr ↦ by
      have hneg_qh : (.x (k + 1) q h, false) ∈ φ.unitTrail :=
        hamo φ hFφ hno h (by omega) r (by omega) q (by omega) (by omega) hx_rh
      exact mem_unitTrail_of_triple_first (hFφ _ (hneg2 q hqr)) (defNeg2_nodup (by omega))
        hneg_qh hneg_k1h hno
    exact finish φ hFφ hno hu_tr hneg_x'
  · refine unitImplies_of_contradiction fun φ hFφ htrail hno ↦ ?_
    have hu_tr : u ∈ φ.unitTrail := by
      have hm := htrail u.negate
        (mem_resolvent.mpr (Or.inl ⟨by simp, hu_neg_ne⟩))
      simpa using hm
    have hx_rk : (.x (k + 1) r k, true) ∈ φ.unitTrail := by
      have hm := htrail (.x (k + 1) r k, false)
        (mem_resolvent.mpr (Or.inr ⟨mem_defPos2_iff.mpr (Or.inr (Or.inl rfl)),
          by simp [Std.Sat.Literal.negate]⟩))
      simpa [Std.Sat.Literal.negate] using hm
    have hx_k1h : (.x (k + 1) (k + 1) h, true) ∈ φ.unitTrail := by
      have hm := htrail (.x (k + 1) (k + 1) h, false)
        (mem_resolvent.mpr (Or.inr ⟨mem_defPos2_iff.mpr (Or.inr (Or.inr rfl)),
          by simp [Std.Sat.Literal.negate]⟩))
      simpa [Std.Sat.Literal.negate] using hm
    have hneg_x' : ∀ q < r, (.x k q h, false) ∈ φ.unitTrail := fun q hqr ↦ by
      have hneg_qk : (.x (k + 1) q k, false) ∈ φ.unitTrail :=
        hamo φ hFφ hno k (Nat.lt_succ_self k) r (by omega) q (by omega) (by omega) hx_rk
      have hneg_qh : (.x (k + 1) q h, false) ∈ φ.unitTrail :=
        hamo φ hFφ hno h (by omega) (k + 1) le_rfl q (by omega) (by omega) hx_k1h
      exact mem_unitTrail_of_triple_first (hFφ _ (hneg1 q hqr)) (defNeg1_nodup hh)
        hneg_qh hneg_qk hno
    exact finish φ hFφ hno hu_tr hneg_x'
  · refine unitImplies_of_tautology (l := u) ?_ ?_
    · exact mem_resolvent.mpr (Or.inr ⟨huD, by simpa [Std.Sat.Literal.negate] using hu_ne⟩)
    · exact mem_resolvent.mpr (Or.inl ⟨by simp, hu_neg_ne⟩)

/-- Adding all Phase-3 derived clauses `allDerivedClauses k` after Phase 1 and Phase 2 is a valid
DRAT step sequence of RAT steps (`main.tex:569-665`). -/
theorem validDRATSteps_allDerivedClauses {F : CNF PHPVar} {k : ℕ} (hk : 1 ≤ k)
    (hF : AllVarsAbove F k) (hamo : HasLevelAMOProp F (k + 1)) :
    ValidDRATSteps (F ++ allBaseDefClausesOpt k ++ allAuxDefClauses k)
      (dratAddClauses (allDerivedClauses k)) := by
  set F₂ := F ++ allBaseDefClausesOpt k ++ allAuxDefClauses k
  have hnotF₂ : ∀ c ∈ allDerivedClauses k, c ∉ F₂ := by
    intro c hc hmem
    obtain ⟨h, r, u, -, rfl, -, -, -⟩ := mem_allDerivedClauses_spec hk hc
    rcases List.mem_append.mp hmem with hF1 | hAux
    · rcases List.mem_append.mp hF1 with hF0 | hBase
      · have hlt := hF _ hF0 (.x k r h, false) List.mem_cons_self
        rw [PHPVar.level_x] at hlt
        omega
      · exact pair_neg_notMem_allBaseDefClausesOpt u.negate hBase
    · exact pair_neg_notMem_allAuxDefClauses u.negate hAux
  have hgen : ∀ (cs pre : CNF PHPVar),
      cs.Nodup →
      (∀ c ∈ cs, c ∈ allDerivedClauses k) →
      (∀ c ∈ pre, c ∈ allDerivedClauses k) →
      (∀ c ∈ cs, c ∉ pre) →
      ValidDRATSteps (F₂ ++ pre) (dratAddClauses cs) := by
    intro cs
    induction cs with
    | nil => intro _ _ _ _ _; trivial
    | cons c cs ih =>
      intro pre hnd hcs hpre hdisj
      rw [List.nodup_cons] at hnd
      have hc_all : c ∈ allDerivedClauses k := hcs c List.mem_cons_self
      obtain ⟨h, r, u, hh, rfl, hr, hu_spec, hu_aux⟩ := mem_allDerivedClauses_spec hk hc_all
      have hc_not : [(.x k r h, false), u.negate] ∉ F₂ ++ pre := by
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hnotF₂ _ hc_all h1
        · exact hdisj _ List.mem_cons_self h2
      have hrat : IsRAT (F₂ ++ pre) [(.x k r h, false), u.negate] (.x k r h, false) := by
        refine isRAT_derived_clause hr hh
          (hamo.mono fun d hd ↦
            List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd)))
          (fun q hqr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (mem_allBaseDefClausesOpt_neg1 (by omega) hh))))
          (fun q hqr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (mem_allBaseDefClausesOpt_neg2 (by omega) hh))))
          ?_ ?_
        · rcases hu_spec with ⟨q, hqr, rfl⟩ | ⟨f₀, hf₀r, hf₀lt, rfl⟩
          · exact Or.inl ⟨q, hqr, rfl⟩
          · refine Or.inr ⟨f₀, hf₀r, rfl, fun f hf ↦ List.mem_append_left _ (List.mem_append_right _
              (mem_allAuxDefClauses_auxDefPos (by omega) hh))⟩
        · intro D hD hpos
          rcases List.mem_append.mp hD with hD2 | hDpre
          · rcases List.mem_append.mp hD2 with hD1 | hDAux
            · rcases List.mem_append.mp hD1 with hDF | hDBase
              · have hlt := hF D hDF (.x k r h, true) hpos
                rw [PHPVar.level_x] at hlt
                omega
              · rcases mem_allBaseDefClausesOpt_pos_occ hDBase hpos with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
            · obtain ⟨g', hg', rfl⟩ := mem_allAuxDefClauses_pos_occ hDAux hpos
              exact Or.inr (Or.inr (hu_aux g' hg' hpos))
          · exact absurd hpos (allDerivedClauses_no_pos_x (hpre D hDpre))
      refine ⟨⟨hc_not, Or.inr ⟨(.x k r h, false), hrat⟩⟩, ?_⟩
      simp only [DRATStep.apply_add, List.append_assoc]
      exact ih (pre ++ [[(.x k r h, false), u.negate]]) hnd.2
        (fun d hd ↦ hcs d (List.mem_cons_of_mem _ hd))
        (fun d hd ↦ (List.mem_append.mp hd).elim (hpre d)
          (fun hs ↦ (List.mem_singleton.mp hs) ▸ hc_all))
        (fun d hd hm ↦ (List.mem_append.mp hm).elim
          (hdisj d (List.mem_cons_of_mem _ hd))
          (fun hs ↦ hnd.1 ((List.mem_singleton.mp hs) ▸ hd)))
  simpa using hgen (allDerivedClauses k) [] (allDerivedClauses_nodup k) (fun _ h ↦ h)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ _ h ↦ absurd h List.not_mem_nil)

/-! ### Full Iteration Validity and Main Theorem (`main.tex:447-706`) -/

/-- A single full iteration `amoIterClauses k` (`k ≥ 1`) is a valid DRAT step sequence when added
to any formula `F` satisfying `AllVarsAbove F k`, `HasLevelAMOProp F (k + 1)`, and containing the
level-`(k + 1)` pigeon clauses. -/
theorem validDRATSteps_amoIterClauses {F : CNF PHPVar} {k : ℕ} (hk : 1 ≤ k)
    (hF : AllVarsAbove F k)
    (hamo : HasLevelAMOProp F (k + 1))
    (hpig : ∀ q ≤ k + 1, levelPigeonClause (k + 1) q ∈ F) :
    ValidDRATSteps F (dratAddClauses (amoIterClauses k)) := by
  rw [amoIterClauses_split]
  have hp1 : ValidDRATSteps F (dratAddClauses (allBaseDefClausesOpt k)) :=
    validDRATSteps_allBaseDefClausesOpt hF
  have hp2 : ValidDRATSteps (F ++ allBaseDefClausesOpt k)
      (dratAddClauses (allAuxDefClauses k)) := by
    refine validDRATSteps_allAuxDefClauses fun c hc g h b hm ↦ ?_
    rcases List.mem_append.mp hc with hcF | hcB
    · have hlt := hF c hcF (.y k g h, b) hm
      rw [PHPVar.level_y] at hlt
      omega
    · exact no_y_mem_allBaseDefClausesOpt hcB hm
  have hp3 : ValidDRATSteps (F ++ allBaseDefClausesOpt k ++ allAuxDefClauses k)
      (dratAddClauses (allDerivedClauses k)) :=
    validDRATSteps_allDerivedClauses hk hF hamo
  have hp4 : ValidDRATSteps
      (F ++ allBaseDefClausesOpt k ++ allAuxDefClauses k ++ allDerivedClauses k)
      (dratAddClauses (allLevelPigeonClauses k)) := by
    refine validDRATSteps_allLevelPigeonClauses hk
      (hamo.mono fun d hd ↦ List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hd)))
      (fun q hq ↦ List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (hpig q hq))))
      (fun p hp h hh ↦ List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (mem_allBaseDefClausesOpt_pos1 hp hh))))
      (fun p hp h hh ↦ List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (mem_allBaseDefClausesOpt_pos2 hp hh))))
      fun p _ hmem ↦ ?_
    have hmem0 : (.x k p 0, true) ∈ levelPigeonClause k p :=
      mem_levelPigeonClause_iff.mpr ⟨0, hk, rfl⟩
    simp only [List.mem_append] at hmem
    rcases hmem with ((hF0 | hBase) | hAux) | hDer
    · have hlt := hF _ hF0 (.x k p 0, true) hmem0
      rw [PHPVar.level_x] at hlt
      omega
    · exact levelPigeonClause_notMem_allBaseDefClausesOpt hBase
    · exact levelPigeonClause_notMem_allAuxDefClauses hAux
    · exact allDerivedClauses_no_pos_x hDer hmem0
  refine validDRATSteps_append (validDRATSteps_append (validDRATSteps_append hp1 ?_) ?_) ?_
  · rw [foldl_apply_dratAddClauses]; exact hp2
  · rw [List.foldl_append, foldl_apply_dratAddClauses, foldl_apply_dratAddClauses]; exact hp3
  · rw [List.foldl_append, List.foldl_append, foldl_apply_dratAddClauses,
      foldl_apply_dratAddClauses, foldl_apply_dratAddClauses]
    exact hp4

/-- **Main Theorem (Section 4 of `arXiv:2207.11284`)**: for every `n ≥ 1`, `amoDRATProof n` is a
valid DRAT refutation of the standard Pigeonhole Principle formula `phpCNF n`. -/
theorem amoDRATProof_valid {n : ℕ} (hn : 1 ≤ n) :
    IsDRATRefutation (phpCNF n) (amoDRATProof n) := by
  have hind : ∀ (m : ℕ), 1 ≤ m → ∀ (F : CNF PHPVar),
      AllVarsGe F m →
      HasLevelAMOProp F m →
      (∀ q ≤ m, levelPigeonClause m q ∈ F) →
      [] ∉ F →
      ValidDRATSteps F (dratAddClauses ((iterLevels m).flatMap amoIterClauses ++ [[]])) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ F hge hamo hpig hnil
      cases m with
      | zero =>
        simp only [Nat.zero_add, iterLevels_one, List.flatMap_nil, List.nil_append,
          dratAddClauses_singleton]
        exact ⟨⟨hnil, Or.inl (isRUP_nil_of_level1 hamo (hpig 0 (by omega)) (hpig 1 le_rfl))⟩,
          trivial⟩
      | succ k =>
        rw [iterLevels_succ (k + 1) (by omega), List.flatMap_cons, List.append_assoc,
          dratAddClauses_append]
        have hiter := validDRATSteps_amoIterClauses (k := k + 1) (by omega)
          (allVarsAbove_of_allVarsGe hge) hamo hpig
        refine validDRATSteps_append hiter ?_
        rw [foldl_apply_dratAddClauses]
        refine ih (by omega) (F ++ amoIterClauses (k + 1)) ?_ ?_ ?_ ?_
        · exact allVarsGe_append
            (fun c hc l hl ↦ le_trans (Nat.le_succ _) (hge c hc l hl))
            (allVarsGe_amoIterClauses (k + 1))
        · exact hasLevelAMOProp_of_amoGroupClauses (by omega)
            (fun _ hc ↦ List.mem_append_right _ (mem_amoIterClauses_of_aux hc))
            (fun _ hc ↦ List.mem_append_right _ (mem_amoIterClauses_of_der hc))
        · intro q hq
          exact List.mem_append_right _ (mem_amoIterClauses_of_pig hq)
        · intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hnil h1
          · exact nil_notMem_amoIterClauses (by omega) h2
  refine ⟨?_, amoDRATProof_getLast? n⟩
  rw [amoDRATProof_eq]
  exact hind n hn (phpCNF n) (allVarsGe_phpCNF n) (hasLevelAMOProp_phpCNF n)
    (fun _ hq ↦ mem_phpCNF_levelPigeonClause hq) (nil_notMem_phpCNF hn)

/-- **Unsatisfiability of the Pigeonhole Principle via our DRAT proof**: derived directly from
`amoDRATProof_valid`, DRAT soundness (`not_satisfiable_of_isDRATRefutation`), and
`satisfiable_phpCNF_iff`. -/
theorem not_satisfiable_pigeonhole_via_amoDRAT {n : ℕ} (hn : 1 ≤ n) :
    ¬ (CNF.pigeonhole (n + 1) n).Satisfiable := by
  rw [← satisfiable_phpCNF_iff]
  exact not_satisfiable_of_isDRATRefutation (amoDRATProof_valid hn)

/-- Witness for the sign typo in `main.tex:590-591`: at `n = 3, k = 2, h = 0`, after adding the
level-2 base-variable definitions to `PHP(3)`, the un-negated clause
`[¬x(2, 1, 0), +x(2, 0, 0)]` fails `IsRAT` on `¬x(2, 1, 0)` (its resolvent with `defPos1 2 1 0`
is not implied by unit propagation), whereas the negated clause `[¬x(2, 1, 0), ¬x(2, 0, 0)]` is
valid. -/
theorem unnegated_group0_clause_not_isRAT :
    ¬ IsRAT (phpCNF 3 ++ allBaseDefClausesOpt 2)
      [(.x 2 1 0, false), (.x 2 0 0, true)] (.x 2 1 0, false) := by
  intro hrat
  have hmem : defPos1 2 1 0 ∈ phpCNF 3 ++ allBaseDefClausesOpt 2 :=
    List.mem_append_right _ (mem_allBaseDefClausesOpt_pos1 (by omega) (by omega))
  have hrup := hrat.2 (defPos1 2 1 0) hmem (mem_defPos1_iff.mpr (Or.inl rfl))
  have hres : resolvent [(.x 2 1 0, false), (.x 2 0 0, true)] (defPos1 2 1 0) (.x 2 1 0, false) =
      [(.x 2 0 0, true), (.x 3 1 0, false)] :=
    resolvent_pair_pair (by decide) rfl (by decide)
  rw [hres] at hrup
  exact not_unitImplies_of_notMem (by decide) hrup

end Papers.arxiv_2207_11284
