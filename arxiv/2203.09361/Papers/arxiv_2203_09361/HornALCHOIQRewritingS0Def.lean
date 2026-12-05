module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingSize

/-!
# Bit-Vector Datalog¬ Rewriting for Horn-ALCHOIQ: Stratum-0 Exact Equivalence

Proves that Stratum 0 (`evalStrata R strat O_dom { a | a ∈ s } 1`) of `hornALCHOIQProg` computes
the exact bit-vector encodings of the primitive helpers (`pBit`, `pMax`, `pNextCol`, `pAnonLe`)
and the saturation closure `SatFact T s O` (`pActive`, `pNamed`, `pEq`, `pConcept`, `pRole`,
`pRoles`, `pBot`), while leaving all original EDB predicates (`id < rewFreshId T sigList`) equal
to `s`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Block Substitution & Bit-Vector Algebra Helpers -/

/-- Dot-notation alias for `Atom.ground`, definitionally equal to `a.ground θ`. -/
abbrev Atom.instantiate (a : Atom) (θ : ℕ → ℕ) : GroundAtom :=
  ⟨a.pred, a.args.map (Term.eval θ)⟩

/-- Override substitution `σ` on `[base, base + vals.length)` with `vals`. -/
@[expose]
def setBlock (base : ℕ) (vals : List ℕ) (σ : ℕ → ℕ) : ℕ → ℕ :=
  fun v => if h : base ≤ v ∧ v < base + vals.length then vals[v - base]'(by omega) else σ v

theorem setBlock_mem {O : Finset ℕ} {base : ℕ} {vals : List ℕ} {σ : ℕ → ℕ}
    (hv : ∀ x ∈ vals, x ∈ O) (hσ : ∀ v, σ v ∈ O) : ∀ v, setBlock base vals σ v ∈ O := by
  intro v; unfold setBlock
  split_ifs with h
  · exact hv _ (List.getElem_mem _)
  · exact hσ v

theorem eval_vBlock_setBlock {base len : ℕ} {vals : List ℕ} {σ : ℕ → ℕ}
    (hlen : vals.length = len) :
    (vBlock base len).map (Term.eval (setBlock base vals σ)) = vals := by
  apply List.ext_getElem (by simp [vBlock_def, hlen])
  intro i h1 h2
  simp only [vBlock_def, List.getElem_map, List.getElem_range, Term.eval_eq1, setBlock]
  have hcond : base ≤ base + i ∧ base + i < base + vals.length := by omega
  simp [hcond]

theorem eval_vBlock_setBlock_disj {b₁ b₂ len₂ : ℕ} {vals : List ℕ} {σ : ℕ → ℕ}
    (hdisj : b₂ + len₂ ≤ b₁ ∨ b₁ + vals.length ≤ b₂) :
    (vBlock b₂ len₂).map (Term.eval (setBlock b₁ vals σ)) =
    (vBlock b₂ len₂).map (Term.eval σ) := by
  apply List.ext_getElem (by simp [vBlock_def])
  intro i h1 h2
  simp only [vBlock_def, List.getElem_map, List.getElem_range, Term.eval_eq1, setBlock]
  have hi : i < len₂ := by simp only [vBlock_def, List.length_map,
    List.length_range] at h1; exact h1
  have hnot : ¬ (b₁ ≤ b₂ + i ∧ b₂ + i < b₁ + vals.length) := by omega
  simp [hnot]

theorem eval_var_setBlock_of_not_mem {base : ℕ} {vals : List ℕ} {σ : ℕ → ℕ} {v : ℕ}
    (hnot : v < base ∨ base + vals.length ≤ v) :
    setBlock base vals σ v = σ v := by
  unfold setBlock
  have h : ¬ (base ≤ v ∧ v < base + vals.length) := by omega
  simp [h]

theorem eval_list_set_const {ts : List Term} {idx c : ℕ} {σ : ℕ → ℕ} :
    (ts.set idx (.const c)).map (Term.eval σ) = (ts.map (Term.eval σ)).set idx c := by
  induction ts generalizing idx with
  | nil => simp
  | cons hd tl ih =>
    cases idx with
    | zero => simp [Term.eval_eq2]
    | succ n => simp [ih]

theorem eval_cList (cs : List ℕ) (σ : ℕ → ℕ) : (cList cs).map (Term.eval σ) = cs := by
  induction cs with
  | nil => simp [cList_def]
  | cons hd tl ih =>
    simp only [cList_def, List.map_cons, Term.eval_eq2, List.cons.injEq, true_and]
    exact ih

theorem eval_indVec (t : Term) (m : ℕ) (σ : ℕ → ℕ) :
    (indVec t m).map (Term.eval σ) = encNode (.ind (m := m) (t.eval σ)) := by
  simp [indVec_def, encNode_eq1, Term.eval_eq2]

theorem eval_anonVec (bits : List Term) (σ : ℕ → ℕ) :
    (anonVec bits).map (Term.eval σ) = [0, 0] ++ bits.map (Term.eval σ) := by
  simp [anonVec_def, Term.eval_eq2]

theorem eval_coNamedVec (u : List Term) (k : ℕ) (σ : ℕ → ℕ) :
    (coNamedVec u k).map (Term.eval σ) =
      [1] ++ u.map (Term.eval σ) ++ List.replicate k 0 ++ [0] := by
  simp [coNamedVec_def, Term.eval_eq2]

theorem eval_coAnonVec (x r : List Term) (c : Term) (σ : ℕ → ℕ) :
    (coAnonVec x r c).map (Term.eval σ) =
      [0, 0, 0] ++ x.map (Term.eval σ) ++ r.map (Term.eval σ) ++ [c.eval σ] := by
  simp [coAnonVec_def, Term.eval_eq2]

theorem encCSet_bits {m : ℕ} (X : Finset (Fin m)) : ∀ b ∈ encCSet X, b = 0 ∨ b = 1 := by
  intro b hb; simp only [encCSet_def, List.mem_map, encBool_def] at hb
  obtain ⟨_, _, rfl⟩ := hb; split_ifs <;> simp

theorem encRSet_bits {k : ℕ} (R : Finset (Fin k)) : ∀ b ∈ encRSet R, b = 0 ∨ b = 1 :=
  encCSet_bits R

theorem encCSet_getElem {m : ℕ} (X : Finset (Fin m)) (i : Fin m) :
    (encCSet X)[i.val]'(by rw [encCSet_length]; exact i.isLt) =
      if i ∈ X then 1 else 0 := by
  simp [encCSet_def, encBool_def]

theorem encRSet_getElem {k : ℕ} (R : Finset (Fin k)) (j : Fin k) :
    (encRSet R)[j.val]'(by rw [encRSet_length]; exact j.isLt) =
      if j ∈ R then 1 else 0 :=
  encCSet_getElem R j

theorem encCSet_set_eq_insert {m : ℕ} (X : Finset (Fin m)) (i : Fin m) :
    (encCSet X).set i.val 1 = encCSet (insert i X) := by
  apply List.ext_getElem (by simp [encCSet_length])
  intro idx h1 h2
  have hi : idx < m := by rw [encCSet_length] at h2; exact h2
  rw [List.getElem_set]
  have hget2 := encCSet_getElem (insert i X) ⟨idx, hi⟩
  rw [hget2]
  by_cases heq : i.val = idx
  · have hfin : (⟨idx, hi⟩ : Fin m) = i := Fin.ext heq.symm
    simp [heq, hfin]
  · have hne : (⟨idx, hi⟩ : Fin m) ≠ i := fun h => heq (congrArg Fin.val h).symm
    have hget1 := encCSet_getElem X ⟨idx, hi⟩
    simp [heq, hne, hget1]

theorem encCSet_set_eq_self_iff {m : ℕ} {X : Finset (Fin m)} {i : Fin m} {l : List ℕ}
    (hl : l.length = m) (hset : l.set i.val 1 = encCSet X) : i ∈ X := by
  have h1 : (l.set i.val 1)[i.val]'(by simp [hl]) =
      (encCSet X)[i.val]'(by rw [encCSet_length]; exact i.isLt) := by
    simp [hset]
  rw [List.getElem_set_self, encCSet_getElem] at h1
  by_contra hni; simp [hni] at h1

theorem encCSet_mem_of_getElem_one {m : ℕ} {X : Finset (Fin m)} {i : Fin m}
    (h : (encCSet X)[i.val]'(by rw [encCSet_length]; exact i.isLt) = 1) : i ∈ X := by
  rw [encCSet_getElem] at h
  by_contra hni; simp [hni] at h

theorem encCSet_set_of_mem {m : ℕ} {X : Finset (Fin m)} {i : Fin m} (hi : i ∈ X) :
    (encCSet X).set i.val 1 = encCSet X := by
  rw [encCSet_set_eq_insert, Finset.insert_eq_of_mem hi]

theorem encCSet_union_max {m : ℕ} (X Y : Finset (Fin m)) (i : Fin m) :
    max ((encCSet X)[i.val]'(by rw [encCSet_length]; exact i.isLt))
        ((encCSet Y)[i.val]'(by rw [encCSet_length]; exact i.isLt)) =
    (encCSet (X ∪ Y))[i.val]'(by rw [encCSet_length]; exact i.isLt) := by
  rw [encCSet_getElem, encCSet_getElem, encCSet_getElem]
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy]

theorem eval_invRoleVars_eq {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {base : ℕ} {R : Finset (Fin T.roles.length)} {σ : ℕ → ℕ}
    (hR : (vBlock base T.roles.length).map (Term.eval σ) = encRSet R) :
    (invRoleVars T base).map (Term.eval σ) = encRSet (T.invFinset R) := by
  apply List.ext_getElem (by simp [invRoleVars_def, encRSet_length])
  intro i h1 h2
  have hi : i < T.roles.length := by rw [encRSet_length] at h2; exact h2
  simp only [invRoleVars_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Term.eval_eq1]
  have hget := congrArg (fun l => l[(T.invFin ⟨i, hi⟩).val]?) hR
  have hlt1 : (T.invFin ⟨i, hi⟩).val < (vBlock base T.roles.length).length := by
    simp [vBlock_def]
  have hlt2 : (T.invFin ⟨i, hi⟩).val < (encRSet R).length := by
    rw [encRSet_length]; exact (T.invFin ⟨i, hi⟩).isLt
  rw [List.getElem?_eq_getElem (by simp [hlt1]), List.getElem?_eq_getElem hlt2] at hget
  simp only [List.getElem_map, vBlock_def, List.getElem_range, Term.eval_eq1,
    Option.some.injEq] at hget
  rw [hget, encRSet_getElem R (T.invFin ⟨i, hi⟩), encRSet_getElem (T.invFinset R) ⟨i, hi⟩]
  simp [T.mem_invFinset hwf]

theorem encRSet_invFinset_getElem {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (R : Finset (Fin T.roles.length)) (j : Fin T.roles.length) :
    (encRSet (T.invFinset R))[j.val]'(by rw [encRSet_length]; exact j.isLt) =
      (encRSet R)[(T.invFin j).val]'(by rw [encRSet_length]; exact (T.invFin j).isLt) := by
  rw [encRSet_getElem, encRSet_getElem]
  simp [T.mem_invFinset hwf]

/-! ### Bit-Vector Characterization of `anonLe` -/

private theorem getElem_encRSet_append_left {m k : ℕ} (R : Finset (Fin k)) (X : Finset (Fin m))
    {j : ℕ} (hjk : j < k) (h : j < (encRSet R ++ encCSet X).length) :
    (encRSet R ++ encCSet X)[j]'h = if (⟨j, hjk⟩ : Fin k) ∈ R then 1 else 0 := by
  rw [List.getElem_append_left (by rw [encRSet_length]; exact hjk)]
  exact encRSet_getElem R ⟨j, hjk⟩

private theorem getElem_encRSet_append_right {m k : ℕ} (R : Finset (Fin k)) (X : Finset (Fin m))
    {j : ℕ} (hjk : k ≤ j) (h : j < (encRSet R ++ encCSet X).length) :
    (encRSet R ++ encCSet X)[j]'h =
      if (⟨j - k, by simp [encRSet_length, encCSet_length] at h; omega⟩ : Fin m) ∈ X
      then 1 else 0 := by
  rw [List.getElem_append_right (by rw [encRSet_length]; exact hjk)]
  simp only [encRSet_length]
  exact encCSet_getElem X ⟨j - k, by simp [encRSet_length, encCSet_length] at h; omega⟩

theorem anonLe_iff_bitVec {m k : ℕ} (R₁ R₂ : Finset (Fin k)) (X₁ X₂ : Finset (Fin m)) :
    anonLe (R₁, X₁) (R₂, X₂) ↔
      let v₁ := encRSet R₁ ++ encCSet X₁
      let v₂ := encRSet R₂ ++ encCSet X₂
      v₁ = v₂ ∨ ∃ pos, ∃ hpos : pos < k + m,
        (∀ i, ∀ hi : i < pos,
          v₁[i]'(by simp [v₁, encRSet_length, encCSet_length]; omega) =
          v₂[i]'(by simp [v₂, encRSet_length, encCSet_length]; omega)) ∧
        v₁[pos]'(by simp [v₁, encRSet_length, encCSet_length]; omega) = 0 ∧
        v₂[pos]'(by simp [v₂, encRSet_length, encCSet_length]; omega) = 1 := by
  dsimp only
  constructor
  · intro hle
    rcases hle with ⟨hne, hR⟩ | ⟨rfl, hX⟩
    · rcases hR with rfl | ⟨i, hi1, hi2, hlt⟩
      · exact False.elim (hne rfl)
      · right
        refine ⟨i.val, by omega, fun j hj => ?_, ?_, ?_⟩
        · have hj' : j < k := by omega
          rw [getElem_encRSet_append_left R₁ X₁ hj', getElem_encRSet_append_left R₂ X₂ hj']
          have hiff := hlt ⟨j, hj'⟩ (Fin.mk_lt_mk.mpr hj)
          by_cases h1 : (⟨j, hj'⟩ : Fin k) ∈ R₁
          · simp [h1, hiff.mp h1]
          · simp [h1, mt hiff.mpr h1]
        · rw [getElem_encRSet_append_left R₁ X₁ i.isLt]; simp [hi1]
        · rw [getElem_encRSet_append_left R₂ X₂ i.isLt]; simp [hi2]
    · rcases hX with rfl | ⟨i, hi1, hi2, hlt⟩
      · exact Or.inl rfl
      · right
        refine ⟨k + i.val, by omega, fun j hj => ?_, ?_, ?_⟩
        · by_cases hjk : j < k
          · rw [getElem_encRSet_append_left R₁ X₁ hjk, getElem_encRSet_append_left R₁ X₂ hjk]
          · have hsub : j - k < m := by omega
            rw [getElem_encRSet_append_right R₁ X₁ (by omega),
                getElem_encRSet_append_right R₁ X₂ (by omega)]
            have hiff := hlt ⟨j - k, hsub⟩ (Fin.mk_lt_mk.mpr (by omega))
            by_cases h1 : (⟨j - k, hsub⟩ : Fin m) ∈ X₁
            · simp [h1, hiff.mp h1]
            · simp [h1, mt hiff.mpr h1]
        · rw [getElem_encRSet_append_right R₁ X₁ (by omega)]
          have hfi : (⟨k + i.val - k, by omega⟩ : Fin m) = i := Fin.ext (by simp)
          rw [hfi]; simp [hi1]
        · rw [getElem_encRSet_append_right R₁ X₂ (by omega)]
          have hfi : (⟨k + i.val - k, by omega⟩ : Fin m) = i := Fin.ext (by simp)
          rw [hfi]; simp [hi2]
  · rintro (heq | ⟨pos, hpos, hpref, hp0, hp1⟩)
    · have hsplit := List.append_inj heq (by simp [encRSet_length])
      have hR := encRSet_injective hsplit.1
      have hX := encCSet_injective hsplit.2
      subst hR; subst hX; exact anonLe_refl _
    · by_cases hpk : pos < k
      · left
        have hp1_not : (⟨pos, hpk⟩ : Fin k) ∉ R₁ := by
          intro hm; rw [getElem_encRSet_append_left R₁ X₁ hpk] at hp0; simp [hm] at hp0
        have hp2_mem : (⟨pos, hpk⟩ : Fin k) ∈ R₂ := by
          by_contra hm; rw [getElem_encRSet_append_left R₂ X₂ hpk] at hp1; simp [hm] at hp1
        refine ⟨fun heq => hp1_not (by dsimp only at heq; exact heq ▸ hp2_mem),
          Or.inr ⟨⟨pos, hpk⟩, hp1_not, hp2_mem, ?_⟩⟩
        intro j hj
        have hjeq := hpref j.val hj
        rw [getElem_encRSet_append_left R₁ X₁ j.isLt,
            getElem_encRSet_append_left R₂ X₂ j.isLt] at hjeq
        by_cases h1 : j ∈ R₁ <;> by_cases h2 : j ∈ R₂ <;> simp [h1, h2] at hjeq ⊢
      · right
        have hReq : R₁ = R₂ := by
          apply encRSet_injective
          apply List.ext_getElem (by simp [encRSet_length])
          intro j h1 h2
          have hjk : j < k := by rw [encRSet_length] at h1; exact h1
          have hjeq := hpref j (by omega)
          rw [getElem_encRSet_append_left R₁ X₁ hjk, getElem_encRSet_append_left R₂ X₂ hjk] at hjeq
          rw [encRSet_getElem R₁ ⟨j, hjk⟩, encRSet_getElem R₂ ⟨j, hjk⟩]
          exact hjeq
        have hsub : pos - k < m := by omega
        have hp1_not : (⟨pos - k, hsub⟩ : Fin m) ∉ X₁ := by
          intro hm; rw [getElem_encRSet_append_right R₁ X₁ (by omega)] at hp0; simp [hm] at hp0
        have hp2_mem : (⟨pos - k, hsub⟩ : Fin m) ∈ X₂ := by
          by_contra hm; rw [getElem_encRSet_append_right R₂ X₂ (by omega)] at hp1; simp [hm] at hp1
        refine ⟨hReq, Or.inr ⟨⟨pos - k, hsub⟩, hp1_not, hp2_mem, ?_⟩⟩
        intro j hj
        have hjlt : j.val < pos - k := Fin.lt_def.mp hj
        have hjeq := hpref (k + j.val) (by omega)
        rw [getElem_encRSet_append_right R₁ X₁ (by omega),
            getElem_encRSet_append_right R₂ X₂ (by omega)] at hjeq
        have hfj : (⟨k + j.val - k, by omega⟩ : Fin m) = j := Fin.ext (by simp)
        rw [hfj] at hjeq
        by_cases h1 : j ∈ X₁ <;> by_cases h2 : j ∈ X₂ <;> simp [h1, h2] at hjeq ⊢

/-! ### Domain Closure of `SatFact` Nodes -/

/-- All constants in `encNode u` belong to `O` whenever `u = .ind a → a ∈ O` (and `0, 1 ∈ O`). -/
theorem encNode_mem_O {m : ℕ} {O : Finset ℕ} (h0 : 0 ∈ O) (h1 : 1 ∈ O)
    {u : SatNode m} (hu : ∀ a, u = .ind a → a ∈ O) :
    ∀ x ∈ encNode u, x ∈ O := by
  cases u with
  | ind a =>
    intro x hx
    simp only [encNode_eq1, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_replicate] at hx
    rcases hx with rfl | hx | ⟨_, rfl⟩
    · exact h1
    · subst hx; exact hu x rfl
    · exact h0
  | anon X =>
    intro x hx
    simp only [encNode_eq2, List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact h0
    · exact h0
    · rcases encCSet_bits X x hx with rfl | rfl <;> assumption

private theorem mem_nominals_of_nomR {T : HornALCHOIQTBox} {c a₀ : ℕ}
    (hax : .nomR c a₀ ∈ T.axioms) : a₀ ∈ T.nominals := by
  rcases T with ⟨cs, rs, is, axs⟩
  dsimp only [HornALCHOIQTBox.nominals_def]
  induction axs with
  | nil => cases hax
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hax with rfl | htl
    · exact Finset.mem_insert_self _ _
    · cases hd <;> try exact ih htl
      all_goals exact Finset.mem_insert_of_mem (ih htl)

private theorem mem_nominals_of_nomL {T : HornALCHOIQTBox} {a₀ c : ℕ}
    (hax : .nomL a₀ c ∈ T.axioms) : a₀ ∈ T.nominals := by
  rcases T with ⟨cs, rs, is, axs⟩
  dsimp only [HornALCHOIQTBox.nominals_def]
  induction axs with
  | nil => cases hax
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hax with rfl | htl
    · exact Finset.mem_insert_self _ _
    · cases hd <;> try exact ih htl
      all_goals exact Finset.mem_insert_of_mem (ih htl)

/-- Every named individual appearing inside a `SatFact T s O` derivation lies in `O` (assuming
`s.adom ⊆ O` and `T.nominals ⊆ O`). -/
theorem satFact_nodes_in_O {T : HornALCHOIQTBox} {s : State} {O : Finset ℕ}
    (hsO : s.adom ⊆ O) (hTO : T.nominals ⊆ O) {q : SatQuery T.concepts.length T.roles.length}
    (h : SatFact T s O q) :
    match q with
    | .active u | .named u | .concept _ u => ∀ a, u = .ind a → a ∈ O
    | .eq u v | .role _ u v | .roles _ u v => (∀ a, u = .ind a → a ∈ O) ∧ (∀ a, v = .ind a → a ∈ O)
    | .bot => True := by
  induction h with
  | active_ind ha | named_ind ha => intro a h; cases h; exact ha
  | abox_concept hm _ =>
    intro a h; cases h
    exact hsO (mem_adom_of_mem_state hm List.mem_cons_self)
  | abox_role hm _ =>
    refine ⟨fun a h => ?_, fun b h => ?_⟩ <;> cases h
    · exact hsO (mem_adom_of_mem_state hm List.mem_cons_self)
    · exact hsO (mem_adom_of_mem_state hm (List.mem_cons_of_mem _ List.mem_cons_self))
  | role_of_roles _ _ ih | roles_of_role _ ih => exact ih
  | roles_inv_named _ _ ih _ => exact ⟨ih.2, ih.1⟩
  | roles_active_r _ ih => exact ih.2
  | anon_mem_concept _ _ => intro _ h; cases h
  | eq_symm _ ih => exact ⟨ih.2, ih.1⟩
  | eq_trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | concept_eq _ _ _ ih2 => exact ih2.2
  | named_eq _ _ _ ih2 => exact ih2.2
  | roles_eq_l _ _ ih1 ih2 => exact ⟨ih2.2, ih1.2⟩
  | roles_eq_r _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | ax_conj_pos _ _ _ _ ih _ => exact ih
  | ax_conj_bot _ _ _ _ _ => trivial
  | ax_exR _ _ _ _ _ ih => exact ⟨ih, fun _ h => by cases h⟩
  | ax_exL_fwd _ _ _ _ _ _ ih _ => exact ih.1
  | ax_exL_anon _ _ _ _ _ _ _ ih _ => exact ⟨ih, fun _ h => by cases h⟩
  | ax_func_eq _ _ _ _ _ _ _ _ _ _ ih1 _ _ _ _ ih2 => exact ⟨ih1, ih2⟩
  | ax_func_merge _ _ _ _ _ _ _ _ _ _ _ ih _ _ _ _ => exact ⟨ih, fun _ h => by cases h⟩
  | ax_func_pull_concept _ _ _ _ _ _ _ _ _ _ _ _ _ ih _ _ _ => exact ih.1
  | ax_func_pull_roles _ _ _ _ _ _ _ _ _ _ _ _ ih _ _ _ => exact ih
  | ax_func_named _ _ _ _ _ _ _ _ ih _ _ _ => exact ih
  | ax_func_named_role _ _ _ _ _ _ _ _ _ _ _ _ ih1 _ _ _ _ ih2 => exact ⟨ih1, ih2⟩
  | ax_func_named_concept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih _ => exact ih
  | ax_func_parent_eq _ _ _ _ _ _ _ _ _ _ _ ih1 _ _ _ _ ih2 => exact ⟨ih1.1, ih2⟩
  | @ax_nomR c a₀ ic u hax _ _ ih =>
    refine ⟨fun a' h => ?_, ih⟩; cases h
    exact hTO (mem_nominals_of_nomR hax)
  | @ax_nomL a₀ c ic hax _ =>
    intro a' h; cases h
    exact hTO (mem_nominals_of_nomL hax)

/-! ### Exact Stratum-0 Model Specification (`S0Model`) -/

/-- A state `s` is well-typed over signature `sig` if every ground atom has predicate in `sig`
and argument length matching its arity. -/
@[expose]
def StateOverSig (s : State) (sig : Finset PredSym) : Prop :=
  ∀ a ∈ s, a.pred ∈ sig ∧ a.args.length = a.pred.arity

/-- The exact intended Stratum-0 Herbrand model of `hornALCHOIQProg T uq freeVars sigList`
on state `s` over effective object set `O = s.adom ∪ {0, 1, 2} ∪ T.nominals ∪ uq.consts`. -/
@[expose]
def S0Model (T : HornALCHOIQTBox) (sigList : List PredSym) (s : State) (O : Finset ℕ) :
    Set GroundAtom :=
  let f := rewFreshId T sigList
  let m := T.concepts.length
  let k := T.roles.length
  { g |
    g ∈ s ∨
    (g.pred = pBit f ∧ ∃ b, g.args = [b] ∧ (b = 0 ∨ b = 1)) ∨
    (g.pred = pMax f ∧ ∃ a b c, g.args = [a, b, c] ∧
      (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = max a b) ∨
    (g.pred = pNextCol f ∧ ∃ c : Fin 3, g.args = [c.val, (nextColor c).val]) ∨
    (g.pred = pAnonLe f m k ∧ ∃ (R₁ R₂ : Finset (Fin k)) (X₁ X₂ : Finset (Fin m)),
      g.args = encRSet R₁ ++ encCSet X₁ ++ encRSet R₂ ++ encCSet X₂ ∧
      anonLe (R₁, X₁) (R₂, X₂)) ∨
    (g.pred = pActive f m ∧ ∃ u : SatNode m, g.args = encNode u ∧ SatFact T s O (.active u)) ∨
    (g.pred = pNamed f m ∧ ∃ u : SatNode m, g.args = encNode u ∧ SatFact T s O (.named u)) ∨
    (g.pred = pEq f m ∧ ∃ u v : SatNode m, g.args = encNode u ++ encNode v ∧
      SatFact T s O (.eq u v)) ∨
    (∃ ic : Fin m, g.pred = pConcept f m ic.val ∧
      ∃ u : SatNode m, g.args = encNode u ∧ SatFact T s O (.concept ic u)) ∨
    (∃ jr : Fin k, g.pred = pRole f m jr.val ∧
      ∃ u v : SatNode m, g.args = encNode u ++ encNode v ∧ SatFact T s O (.role jr u v)) ∨
    (g.pred = pRoles f m k ∧ ∃ (R : Finset (Fin k)) (u v : SatNode m),
      g.args = encRSet R ++ encNode u ++ encNode v ∧ SatFact T s O (.roles R u v)) ∨
    (g.pred = pBot f ∧ g.args = [] ∧ SatFact T s O .bot) }

/-- Every `g ∈ s` has `g.pred.id < rewFreshId T sigList` under `StateOverSig s sigList.toFinset`. -/
theorem state_pred_id_lt {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    (hsig : StateOverSig s sigList.toFinset) {g : GroundAtom} (hg : g ∈ s) :
    g.pred.id < rewFreshId T sigList := by
  have hmem : g.pred ∈ sigList := List.mem_toFinset.mp (hsig g hg).1
  have hle : ∀ ps : List PredSym, g.pred ∈ ps →
      g.pred.id ≤ ps.foldr (fun q acc => max q.id acc) 0 := by
    intro ps hp
    induction ps with
    | nil => cases hp
    | cons hd tl ih =>
      rcases List.mem_cons.mp hp with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  have := hle sigList hmem
  dsimp only [rewFreshId_def]; omega

/-- Helper: `rewPred f c₁ s₁ a₁ = rewPred f c₂ s₂ a₂` implies `c₁ = c₂`. -/
theorem rewPred_ne_of_cat {f c₁ s₁ a₁ c₂ s₂ a₂ : ℕ} (hne : c₁ ≠ c₂) :
    rewPred f c₁ s₁ a₁ ≠ rewPred f c₂ s₂ a₂ :=
  fun h => hne (rewPred_cat_of_eq h).1

/-- Helper: if `g ∈ S0Model` and `g.pred = rewPred f cat sub ar`, it cannot come from `g ∈ s`. -/
theorem not_mem_state_of_rewPred {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    (hsig : StateOverSig s sigList.toFinset) {g : GroundAtom} {cat sub ar : ℕ}
    (hp : g.pred = rewPred (rewFreshId T sigList) cat sub ar) : g ∉ s := by
  intro hg
  have hlt := state_pred_id_lt (T := T) hsig hg
  have hge := rewPred_id_ge (rewFreshId T sigList) cat sub ar
  rw [← hp] at hge; omega

/-- Projections extracting each predicate's exact characterization from `S0Model`. -/
theorem S0Model_pBit_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State} {O : Finset ℕ}
    (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pBit (rewFreshId T sigList), args⟩ ∈ S0Model T sigList s O ↔
      ∃ b, args = [b] ∧ (b = 0 ∨ b = 1) := by
  constructor
  · intro h
    rcases h with hs | ⟨_, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem S0Model_pMax_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State} {O : Finset ℕ}
    (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pMax (rewFreshId T sigList), args⟩ ∈ S0Model T sigList s O ↔
      ∃ a b c, args = [a, b, c] ∧ (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = max a b := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))

theorem S0Model_pNextCol_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pNextCol (rewFreshId T sigList), args⟩ ∈ S0Model T sigList s O ↔
      ∃ c : Fin 3, args = [c.val, (nextColor c).val] := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))

theorem S0Model_pAnonLe_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pAnonLe (rewFreshId T sigList) T.concepts.length T.roles.length, args⟩ ∈
        S0Model T sigList s O ↔
      ∃ (R₁ R₂ : Finset (Fin T.roles.length)) (X₁ X₂ : Finset (Fin T.concepts.length)),
        args = encRSet R₁ ++ encCSet X₁ ++ encRSet R₂ ++ encCSet X₂ ∧
        anonLe (R₁, X₁) (R₂, X₂) := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))

theorem S0Model_pActive_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pActive (rewFreshId T sigList) T.concepts.length, args⟩ ∈ S0Model T sigList s O ↔
      ∃ u : SatNode T.concepts.length, args = encNode u ∧ SatFact T s O (.active u) := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))

theorem S0Model_pNamed_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pNamed (rewFreshId T sigList) T.concepts.length, args⟩ ∈ S0Model T sigList s O ↔
      ∃ u : SatNode T.concepts.length, args = encNode u ∧ SatFact T s O (.named u) := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))

theorem S0Model_pEq_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pEq (rewFreshId T sigList) T.concepts.length, args⟩ ∈ S0Model T sigList s O ↔
      ∃ u v : SatNode T.concepts.length, args = encNode u ++ encNode v ∧
        SatFact T s O (.eq u v) := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))

theorem S0Model_pConcept_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) (ic : Fin T.concepts.length)
    {args : List ℕ} :
    ⟨pConcept (rewFreshId T sigList) T.concepts.length ic.val, args⟩ ∈ S0Model T sigList s O ↔
      ∃ u : SatNode T.concepts.length, args = encNode u ∧ SatFact T s O (.concept ic u) := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨ic', hp, h⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · have heq := (rewPred_cat_of_eq hp).2.1
      have hfin : ic' = ic := Fin.ext heq.symm
      subst hfin; exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨ic, rfl, h⟩))))))))

theorem S0Model_pRole_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) (jr : Fin T.roles.length)
    {args : List ℕ} :
    ⟨pRole (rewFreshId T sigList) T.concepts.length jr.val, args⟩ ∈ S0Model T sigList s O ↔
      ∃ u v : SatNode T.concepts.length, args = encNode u ++ encNode v ∧
        SatFact T s O (.role jr u v) := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨jr', hp, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · have heq := (rewPred_cat_of_eq hp).2.1
      have hfin : jr' = jr := Fin.ext heq.symm
      subst hfin; exact h
    all_goals exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨jr, rfl, h⟩)))))))))

theorem S0Model_pRoles_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pRoles (rewFreshId T sigList) T.concepts.length T.roles.length, args⟩ ∈
        S0Model T sigList s O ↔
      ∃ (R : Finset (Fin T.roles.length)) (u v : SatNode T.concepts.length),
        args = encRSet R ++ encNode u ++ encNode v ∧ SatFact T s O (.roles R u v) := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))

theorem S0Model_pBot_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pBot (rewFreshId T sigList), args⟩ ∈ S0Model T sigList s O ↔
      args = [] ∧ SatFact T s O .bot := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩
    · exact False.elim (not_mem_state_of_rewPred hsig rfl hs)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact False.elim (rewPred_ne_of_cat (by decide) hp)
    · exact h
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))))))))

theorem S0Model_edb_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} {g : GroundAtom} (hlt : g.pred.id < rewFreshId T sigList) :
    g ∈ S0Model T sigList s O ↔ g ∈ s := by
  constructor
  · intro h
    rcases h with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact hs
    all_goals
      rw [hp] at hlt
      simp only [pBit_def, pMax_def, pNextCol_def, pAnonLe_def, pActive_def, pNamed_def, pEq_def,
        pConcept_def, pRole_def, pRoles_def,
        pBot_def, rewPred_def] at hlt
      omega
  · exact Or.inl

/-! ### Helper: Extracting `maxLits` and `bitGuards` Semantics in `S0Model` -/

theorem eval_bitGuards_S0 {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {ts : List Term} {σ : ℕ → ℕ}
    (h : ∀ l ∈ bitGuards (rewFreshId T sigList) ts,
      l.atom.instantiate σ ∈ S0Model T sigList s O) :
    ∀ x ∈ ts.map (Term.eval σ), x = 0 ∨ x = 1 := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have hm := h (posLit (pBit (rewFreshId T sigList)) [t])
    (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simp only [posLit_def, Atom.instantiate, List.map_cons, List.map_nil] at hm
  obtain ⟨b, hb, h01⟩ := (S0Model_pBit_iff hsig).mp hm
  cases hb; exact h01

theorem eval_maxLits_S0 {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {a b c : List Term} {σ : ℕ → ℕ}
    (hab : a.length = b.length) (hbc : b.length = c.length)
    (h : ∀ l ∈ maxLits (rewFreshId T sigList) a b c,
      l.atom.instantiate σ ∈ S0Model T sigList s O) :
    ∀ i (hi : i < c.length),
      (c.map (Term.eval σ))[i]'(by simp [hi]) =
        max ((a.map (Term.eval σ))[i]'(by simp; omega))
            ((b.map (Term.eval σ))[i]'(by simp; omega)) := by
  intro i hi
  have ha : i < a.length := by omega
  have hb : i < b.length := by omega
  have hzip : ((a[i], b[i]), c[i]) ∈ (a.zip b).zip c := by
    have hlt : i < ((a.zip b).zip c).length := by simp [ha, hb, hi]
    have hmem := List.getElem_mem hlt
    simpa [List.getElem_zip] using hmem
  have hm := h (posLit (pMax (rewFreshId T sigList)) [a[i], b[i], c[i]])
    (List.mem_map.mpr ⟨((a[i], b[i]), c[i]), hzip, rfl⟩)
  simp only [posLit_def, Atom.instantiate, List.map_cons, List.map_nil] at hm
  obtain ⟨x, y, z, hxyz, _, _, hmax⟩ := (S0Model_pMax_iff hsig).mp hm
  simp only [List.cons.injEq, and_true] at hxyz
  simp only [List.getElem_map]
  rw [hxyz.1, hxyz.2.1, hxyz.2.2, hmax]

theorem eval_split_node_pair {m : ℕ} {u₁ u₂ : List ℕ} {x y : SatNode m}
    (hu : u₁.length = nodeAr m) (heq : u₁ ++ u₂ = encNode x ++ encNode y) :
    u₁ = encNode x ∧ u₂ = encNode y :=
  List.append_inj heq (by rw [hu, encNode_length])

theorem eval_split_roles {m k : ℕ} {r u v : List ℕ}
    {R : Finset (Fin k)} {x y : SatNode m}
    (hr : r.length = k) (hu : u.length = nodeAr m)
    (heq : r ++ u ++ v = encRSet R ++ encNode x ++ encNode y) :
    r = encRSet R ∧ u = encNode x ∧ v = encNode y := by
  have h1 := List.append_inj heq (by simp [hr, hu, encRSet_length, encNode_length])
  have h2 := List.append_inj h1.1 (by rw [hr, encRSet_length])
  exact ⟨h2.1, h2.2, h1.2⟩

theorem eval_anonVec_eq_encNode {m : ℕ} {bits : List ℕ} {u : SatNode m}
    (h : [0, 0] ++ bits = encNode u) : ∃ X : Finset (Fin m), u = .anon X ∧ bits = encCSet X := by
  cases u with
  | ind a => simp [encNode_eq1] at h
  | anon X =>
    simp only [encNode_eq2, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨X, rfl, h⟩

theorem eval_indVec_eq_encNode {m : ℕ} {a : ℕ} {u : SatNode m}
    (h : encNode (.ind (m := m) a) = encNode u) : u = .ind a :=
  (encNode_injective h).symm

theorem eval_cList_encRSet_eq {k : ℕ} {R₁ R₂ : Finset (Fin k)}
    (h : encRSet R₁ = encRSet R₂) : R₁ = R₂ :=
  encRSet_injective h

theorem Atom.instantiate_def (a : Atom) (θ : ℕ → ℕ) :
    Atom.instantiate a θ = ⟨a.pred, a.args.map (Term.eval θ)⟩ := rfl

theorem setBlock_def (base : ℕ) (vals : List ℕ) (σ : ℕ → ℕ) :
    setBlock base vals σ = (
  fun v => if h : base ≤ v ∧ v < base + vals.length then vals[v - base]'(by omega) else σ v
) := rfl

end Papers.arxiv_2203_09361
