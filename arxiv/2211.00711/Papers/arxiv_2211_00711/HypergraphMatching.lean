module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.HypergraphGame

/-!
# Balanced Hypergraph Matchings via the Game `𝒢(H', v₀)` (Section 3.2)

This module proves Propositions 5 and 6 and Theorem 4 (`main.tex:291-325`) of Sylvain Guillemot,
*"Alternative polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`), building on
the hypergraph game `𝒢(H', v₀)` and Lemma 3 from `Papers.«arxiv-2211.00711».HypergraphGame` and on
Theorem 3 (Berge–Las Vergnas) from `Papers.«arxiv-2211.00711».BergeLasVergnas`.

## Main results

* `Papers.«arxiv-2211.00711».prop5_player1`, `Papers.«arxiv-2211.00711».prop5_player2`, and
  `Papers.«arxiv-2211.00711».prop5` (`\label{prop5}`, `main.tex:291-296`): winning strategies from
  hypergraph assignments.
* `Papers.«arxiv-2211.00711».prop6_matching`, `Papers.«arxiv-2211.00711».prop6_no_matching`, and
  `Papers.«arxiv-2211.00711».prop6` (`\label{prop6}`, `main.tex:313-318`): existence of hypergraph
  assignments in both cases via Theorem 3 and complementary slackness.
* `Papers.«arxiv-2211.00711».thm4` (`\label{thm4}`, `main.tex:308-309`): a finite balanced
  hypergraph `H` with independent transversal `U` has a matching covering `U` iff Player 2 has a
  winning strategy in `𝒢(H', v₀)`.
-/

public section

namespace Papers.arxiv_2211_00711

section Proposition5

variable {W : Type*}

/-- Strategy induced by a hypergraph assignment `A`: from a play `P` ending in `(v_k, e_k)`,
select any `v ∈ (N_{H'}(e_k) \ {v_k}) ∩ R` with `σ(v) = some e` and return `(v, e)`
(`main.tex:298`). -/
private noncomputable def hyperAssignStrategy {H : SimpleGraph W} {V E U : Set W}
    (A : HyperAssignment H V E U)
    (P : List (AugHyperNode W U × AugHyperNode W U)) :
    Option (AugHyperNode W U × AugHyperNode W U) := by
  classical
  exact if hpos : 0 < P.length then
    let last := P[P.length - 1]'(by omega)
    if h : ∃ v e, v ∈ A.R ∧ (augHyperGraph H U).Adj last.2 v ∧ v ≠ last.1 ∧ A.σ v = some e then
      some (h.choose, h.choose_spec.choose)
    else none
  else none

/-- **Proposition 5(1)** (`\label{prop5}`, `main.tex:291-293`): if `(R, σ)` is an assignment for
`(H', v₀)` with `σ(v₀) = ⊥`, then Player 1 has a winning strategy in `𝒢(H', v₀)`. -/
theorem prop5_player1 {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hUV : U ⊆ V)
    (A : HyperAssignment H V E U) (hσ0 : A.σ .v₀ = none) :
    HyperPlayer1HasWinningStrategy H V E U := by
  classical
  refine hyperPlayer1HasWinningStrategy_of (hyperAssignStrategy A) ?_
  have hInv : ∀ P, HyperPlayer1Reachable H V E U (hyperAssignStrategy A) P →
      IsCompatiblePlay H V E U A P := by
    intro P hreach
    induction hreach with
    | base =>
      refine isCompatiblePlay_iff.mpr ⟨isHyperPlay_initial H V E U, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact A.v₀_mem
      · intro i hi hodd; simp at hi; omega
      · intro i hi _
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hσ0
    | @p1_step P v e _ hpar hf hmov ih =>
      rcases isCompatiblePlay_iff.mp ih with ⟨hplay, hR, hodd, heven⟩
      have hpos : 0 < P.length := hplay.length_pos
      simp only [hyperAssignStrategy, hpos, ↓reduceDIte] at hf
      split_ifs at hf with hex
      have hpair := Option.some.inj hf
      have hv_eq : hex.choose = v := congrArg Prod.fst hpair
      have he_eq : hex.choose_spec.choose = e := congrArg Prod.snd hpair
      have hspec := hex.choose_spec.choose_spec
      have hvR : v ∈ A.R := hv_eq ▸ hspec.1
      have hσv : A.σ v = some e := by
        have h := hspec.2.2.2
        rw [he_eq] at h
        rwa [hv_eq] at h
      refine isCompatiblePlay_iff.mpr ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hvR
      · intro i hi ho
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hodd i hilt ho
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hσv
      · intro i hi he
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact heven i hilt he
        · exfalso; simp at hi; omega
    | @p2_step P v e _ hpar hmov ih =>
      rcases isCompatiblePlay_iff.mp ih with ⟨hplay, hR, hodd, heven⟩
      have hpos : 0 < P.length := hplay.length_pos
      have hk_lt : P.length - 1 < P.length := by omega
      have hσk : A.σ P[P.length - 1].1 = some P[P.length - 1].2 := hodd (P.length - 1) hk_lt hpar
      have hsp' := (isHyperLegalMove_iff.mp hmov).2.2
      rw [flattenHyperPlay_append, flattenHyperPlay_cons, flattenHyperPlay_nil] at hsp'
      dsimp only at hsp'
      rcases isStrongPath_iff.mp hsp' with ⟨hnodup', hadj'⟩
      have hlenL : (flattenHyperPlay P).length = 2 * P.length := flattenHyperPlay_length P
      have hlen2 : (flattenHyperPlay P ++ [v, e]).length = 2 * P.length + 2 := by simp [hlenL]
      have hadj_kv : (augHyperGraph H U).Adj P[P.length - 1].2 v := by
        have h1 : (flattenHyperPlay P ++ [v, e])[2 * (P.length - 1) + 1]'(by omega) =
            P[P.length - 1].2 := by
          rw [List.getElem_append_left (by omega)]
          exact flattenHyperPlay_getElem_odd P (P.length - 1) hk_lt
        have h2 : (flattenHyperPlay P ++ [v, e])[2 * P.length]'(by omega) = v := by
          rw [List.getElem_append_right (by omega)]
          simp [hlenL]
        have h := (hadj' ⟨2 * (P.length - 1) + 1, by omega⟩
          ⟨2 * P.length, by omega⟩).mpr (Or.inl (by dsimp only; omega))
        simpa [h1, h2] using h
      have hne_kv : v ≠ P[P.length - 1].1 := by
        intro heq
        have h1 : (flattenHyperPlay P ++ [v, e])[2 * (P.length - 1)]'(by omega) =
            P[P.length - 1].1 := by
          rw [List.getElem_append_left (by omega)]
          exact flattenHyperPlay_getElem_even P (P.length - 1) hk_lt
        have h2 : (flattenHyperPlay P ++ [v, e])[2 * P.length]'(by omega) = v := by
          rw [List.getElem_append_right (by omega)]
          simp [hlenL]
        have hidx := (List.Nodup.getElem_inj_iff hnodup').mp (h2.trans (heq.trans h1.symm))
        omega
      have hc1 := (A.c1 P[P.length - 1].1 (hR _ hk_lt) P[P.length - 1].2 hσk).2 v hadj_kv hne_kv
      refine isCompatiblePlay_iff.mpr ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc1.1
      · intro i hi ho
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hodd i hilt ho
        · exfalso; simp at hi; omega
      · intro i hi he
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact heven i hilt he
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc1.2
  intro P hreach hpar
  have hcomp := hInv P hreach
  rcases isCompatiblePlay_iff.mp hcomp with ⟨hplay, hR, _, heven⟩
  have hpos : 0 < P.length := hplay.length_pos
  have hk_lt : P.length - 1 < P.length := by omega
  have hsp := (isHyperPlay_iff.mp hplay).2.2
  have hlenL : (flattenHyperPlay P).length = 2 * P.length := flattenHyperPlay_length P
  have hadj_kk : (augHyperGraph H U).Adj P[P.length - 1].1 P[P.length - 1].2 := by
    rw [← flattenHyperPlay_getElem_even P (P.length - 1) hk_lt,
      ← flattenHyperPlay_getElem_odd P (P.length - 1) hk_lt]
    exact ((isStrongPath_iff.mp hsp).2 ⟨2 * (P.length - 1), by omega⟩
      ⟨2 * (P.length - 1) + 1, by omega⟩).mpr (Or.inl rfl)
  obtain ⟨u, hadj_u, huR, hσu_ne⟩ := A.c2 P[P.length - 1].1 (hR _ hk_lt)
    (heven _ hk_lt hpar) P[P.length - 1].2 hadj_kk
  obtain ⟨e_u, hσu⟩ := Option.ne_none_iff_exists'.mp hσu_ne
  have hu_ne : u ≠ P[P.length - 1].1 := fun h ↦ by
    rw [h, heven _ hk_lt hpar] at hσu; cases hσu
  have hex : ∃ v e, v ∈ A.R ∧ (augHyperGraph H U).Adj P[P.length - 1].2 v ∧
      v ≠ P[P.length - 1].1 ∧ A.σ v = some e := ⟨u, e_u, huR, hadj_u, hu_ne, hσu⟩
  set v := hex.choose
  set e := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec
  refine ⟨v, e, ?_, lem3 hH hBal hUV A hcomp hpar hspec.2.1 hspec.2.2.1 hspec.1 hspec.2.2.2⟩
  simp only [hyperAssignStrategy, hpos, ↓reduceDIte, hex]
  rfl

/-- **Proposition 5(2)** (`\label{prop5}`, `main.tex:291,294`): if `(R, σ)` is an assignment for
`(H', v₀)` with `σ(v₀) ≠ ⊥`, then Player 2 has a winning strategy in `𝒢(H', v₀)`. -/
theorem prop5_player2 {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hUV : U ⊆ V)
    (A : HyperAssignment H V E U) (hσ0 : A.σ .v₀ ≠ none) :
    HyperPlayer2HasWinningStrategy H V E U := by
  classical
  have hσ0_e0 : A.σ .v₀ = some .e₀ := by
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hσ0
    have hadj := (A.c1 .v₀ A.v₀_mem e he).1
    rw [augHyperGraph_adj_v₀_iff] at hadj
    rwa [hadj] at he
  refine hyperPlayer2HasWinningStrategy_of (hyperAssignStrategy A) ?_
  have hInv : ∀ P, HyperPlayer2Reachable H V E U (hyperAssignStrategy A) P →
      IsDualCompatiblePlay H V E U A P := by
    intro P hreach
    induction hreach with
    | base =>
      refine isDualCompatiblePlay_iff.mpr ⟨isHyperPlay_initial H V E U, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact A.v₀_mem
      · intro i hi _
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hσ0_e0
      · intro i hi hodd; simp at hi; omega
    | @p1_step P v e _ hpar hmov ih =>
      rcases isDualCompatiblePlay_iff.mp ih with ⟨hplay, hR, heven, hodd⟩
      have hpos : 0 < P.length := hplay.length_pos
      have hk_lt : P.length - 1 < P.length := by omega
      have hσk : A.σ P[P.length - 1].1 = some P[P.length - 1].2 := heven (P.length - 1) hk_lt hpar
      have hsp' := (isHyperLegalMove_iff.mp hmov).2.2
      rw [flattenHyperPlay_append, flattenHyperPlay_cons, flattenHyperPlay_nil] at hsp'
      dsimp only at hsp'
      rcases isStrongPath_iff.mp hsp' with ⟨hnodup', hadj'⟩
      have hlenL : (flattenHyperPlay P).length = 2 * P.length := flattenHyperPlay_length P
      have hlen2 : (flattenHyperPlay P ++ [v, e]).length = 2 * P.length + 2 := by simp [hlenL]
      have hadj_kv : (augHyperGraph H U).Adj P[P.length - 1].2 v := by
        have h1 : (flattenHyperPlay P ++ [v, e])[2 * (P.length - 1) + 1]'(by omega) =
            P[P.length - 1].2 := by
          rw [List.getElem_append_left (by omega)]
          exact flattenHyperPlay_getElem_odd P (P.length - 1) hk_lt
        have h2 : (flattenHyperPlay P ++ [v, e])[2 * P.length]'(by omega) = v := by
          rw [List.getElem_append_right (by omega)]
          simp [hlenL]
        have h := (hadj' ⟨2 * (P.length - 1) + 1, by omega⟩
          ⟨2 * P.length, by omega⟩).mpr (Or.inl (by dsimp only; omega))
        simpa [h1, h2] using h
      have hne_kv : v ≠ P[P.length - 1].1 := by
        intro heq
        have h1 : (flattenHyperPlay P ++ [v, e])[2 * (P.length - 1)]'(by omega) =
            P[P.length - 1].1 := by
          rw [List.getElem_append_left (by omega)]
          exact flattenHyperPlay_getElem_even P (P.length - 1) hk_lt
        have h2 : (flattenHyperPlay P ++ [v, e])[2 * P.length]'(by omega) = v := by
          rw [List.getElem_append_right (by omega)]
          simp [hlenL]
        have hidx := (List.Nodup.getElem_inj_iff hnodup').mp (h2.trans (heq.trans h1.symm))
        omega
      have hc1 := (A.c1 P[P.length - 1].1 (hR _ hk_lt) P[P.length - 1].2 hσk).2 v hadj_kv hne_kv
      refine isDualCompatiblePlay_iff.mpr ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc1.1
      · intro i hi he
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact heven i hilt he
        · exfalso; simp at hi; omega
      · intro i hi ho
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hodd i hilt ho
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc1.2
    | @p2_step P v e _ hpar hf hmov ih =>
      rcases isDualCompatiblePlay_iff.mp ih with ⟨hplay, hR, heven, hodd⟩
      have hpos : 0 < P.length := hplay.length_pos
      simp only [hyperAssignStrategy, hpos, ↓reduceDIte] at hf
      split_ifs at hf with hex
      have hpair := Option.some.inj hf
      have hv_eq : hex.choose = v := congrArg Prod.fst hpair
      have he_eq : hex.choose_spec.choose = e := congrArg Prod.snd hpair
      have hspec := hex.choose_spec.choose_spec
      have hvR : v ∈ A.R := hv_eq ▸ hspec.1
      have hσv : A.σ v = some e := by
        have h := hspec.2.2.2
        rw [he_eq] at h
        rwa [hv_eq] at h
      refine isDualCompatiblePlay_iff.mpr ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hvR
      · intro i hi he
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact heven i hilt he
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hσv
      · intro i hi ho
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hodd i hilt ho
        · exfalso; simp at hi; omega
  intro P hreach hpar
  have hcomp := hInv P hreach
  rcases isDualCompatiblePlay_iff.mp hcomp with ⟨hplay, hR, _, hodd⟩
  have hpos : 0 < P.length := hplay.length_pos
  have hk_lt : P.length - 1 < P.length := by omega
  have hsp := (isHyperPlay_iff.mp hplay).2.2
  have hlenL : (flattenHyperPlay P).length = 2 * P.length := flattenHyperPlay_length P
  have hadj_kk : (augHyperGraph H U).Adj P[P.length - 1].1 P[P.length - 1].2 := by
    rw [← flattenHyperPlay_getElem_even P (P.length - 1) hk_lt,
      ← flattenHyperPlay_getElem_odd P (P.length - 1) hk_lt]
    exact ((isStrongPath_iff.mp hsp).2 ⟨2 * (P.length - 1), by omega⟩
      ⟨2 * (P.length - 1) + 1, by omega⟩).mpr (Or.inl rfl)
  obtain ⟨u, hadj_u, huR, hσu_ne⟩ := A.c2 P[P.length - 1].1 (hR _ hk_lt)
    (hodd _ hk_lt hpar) P[P.length - 1].2 hadj_kk
  obtain ⟨e_u, hσu⟩ := Option.ne_none_iff_exists'.mp hσu_ne
  have hu_ne : u ≠ P[P.length - 1].1 := fun h ↦ by
    rw [h, hodd _ hk_lt hpar] at hσu; cases hσu
  have hex : ∃ v e, v ∈ A.R ∧ (augHyperGraph H U).Adj P[P.length - 1].2 v ∧
      v ≠ P[P.length - 1].1 ∧ A.σ v = some e := ⟨u, e_u, huR, hadj_u, hu_ne, hσu⟩
  set v := hex.choose
  set e := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec
  refine ⟨v, e, ?_, lem3_dual hH hBal hUV A hcomp hpar hspec.2.1 hspec.2.2.1 hspec.1 hspec.2.2.2⟩
  simp only [hyperAssignStrategy, hpos, ↓reduceDIte, hex]
  rfl

/-- **Proposition 5** (`\label{prop5}`, `main.tex:291-296`): combined statement for both players. -/
theorem prop5 {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hUV : U ⊆ V)
    (A : HyperAssignment H V E U) :
    (A.σ .v₀ = none → HyperPlayer1HasWinningStrategy H V E U) ∧
    (A.σ .v₀ ≠ none → HyperPlayer2HasWinningStrategy H V E U) :=
  ⟨prop5_player1 hH hBal hUV A, prop5_player2 hH hBal hUV A⟩

end Proposition5

section Proposition6AndTheorem4

variable {W : Type*}

/-- **Proposition 6(1)** (`\label{prop6}`, `main.tex:313-315`): if `H` has a matching covering `U`,
there exists an assignment `(V', σ)` for `(H', v₀)` with `σ(v₀) ≠ ⊥`. -/
theorem prop6_matching {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E)
    (hU_ind : IsHyperIndep H V E U) (hU_tr : IsHyperTransversal H V E U)
    (hmatch : ∃ M, IsHyperMatching H V E M ∧ Covers H M U) :
    ∃ A : HyperAssignment H V E U, A.σ .v₀ ≠ none := by
  classical
  obtain ⟨M, hM, hMcov⟩ := hmatch
  obtain ⟨hM_sub, hM_splits⟩ := isHyperMatching_iff.mp hM
  obtain ⟨hUV, hU_splits⟩ := isHyperIndep_iff.mp hU_ind
  obtain ⟨_, hU_cov⟩ := isHyperTransversal_iff.mp hU_tr
  have hpick : ∀ u, u ∈ U → ∃ e ∈ M, H.Adj u e := fun u hu ↦ by
    obtain ⟨e, heN, heM⟩ := covers_iff.mp hMcov u hu
    exact ⟨e, heM, heN⟩
  let σ : AugHyperNode W U → Option (AugHyperNode W U) := fun x ↦
    match x with
    | .v₀ => some .e₀
    | .orig w => if hw : w ∈ U then some (.orig (hpick w hw).choose) else none
    | _ => none
  have hσ_cases : ∀ x e, σ x = some e →
      (x = .v₀ ∧ e = .e₀) ∨
      (∃ (w : W) (hw : w ∈ U) (e_w : W), x = .orig w ∧ e = .orig e_w ∧ e_w ∈ M ∧ H.Adj w e_w) := by
    intro x e he
    cases x with
    | v₀ => cases he; exact Or.inl ⟨rfl, rfl⟩
    | orig w =>
      dsimp only [σ] at he
      split_ifs at he with hw
      cases he
      exact Or.inr ⟨w, hw, _, rfl, rfl, (hpick w hw).choose_spec.1, (hpick w hw).choose_spec.2⟩
    | v₁ => cases he
    | e₀ => cases he
    | f u => cases he
  refine ⟨⟨augHyperVerts V U, σ, Set.Subset.rfl, mem_augHyperVerts_v₀, ?_, ?_, ?_, ?_, ?_⟩,
    by simp [σ]⟩
  · intro v _ e he
    rcases hσ_cases v e he with ⟨_, rfl⟩ | ⟨_, _, e_w, _, rfl, heM, _⟩
    · exact mem_augHyperEdges_e₀
    · exact mem_augHyperEdges_orig.mpr (hM_sub heM)
  · intro v _ e he
    rcases hσ_cases v e he with ⟨rfl, rfl⟩ | ⟨w, hw, e_w, rfl, rfl, heM, hadj⟩
    · refine ⟨augHyperGraph_adj_v₀_e₀ H U, fun u hu hne ↦ ?_⟩
      rcases augHyperGraph_adj_e₀_iff.mp hu with rfl | rfl
      · exact False.elim (hne rfl)
      · exact ⟨mem_augHyperVerts_v₁, rfl⟩
    · refine ⟨(augHyperGraph_adj_orig_orig H U w e_w).mpr hadj, fun u hu hne ↦ ?_⟩
      rcases augHyperGraph_adj_orig_iff.mp hu with ⟨w', rfl, hw'⟩ | ⟨u', rfl, heu⟩
      · have hw'V : w' ∈ V := hH.symm.mem_of_mem_adj (hM_sub heM) hw'
        have hw'nU : w' ∉ U := fun hw'U ↦
          hne (congrArg AugHyperNode.orig (splits_iff.mp hU_splits e_w (hM_sub heM)
            ⟨hw', hw'U⟩ ⟨hadj.symm, hw⟩))
        exact ⟨mem_augHyperVerts_orig.mpr hw'V, by simp [σ, hw'nU]⟩
      · exact False.elim (Set.disjoint_left.mp hH.disjoint (hUV (heu ▸ u'.2)) (hM_sub heM))
  · intro v hv hnone e he
    cases v with
    | v₀ => simp [σ] at hnone
    | v₁ =>
      rcases augHyperGraph_adj_v₁_iff.mp he with rfl | ⟨u', rfl⟩
      · exact ⟨.v₀, augHyperGraph_adj_e₀_v₀ H U, mem_augHyperVerts_v₀, by simp [σ]⟩
      · exact ⟨.orig u'.1, (augHyperGraph_adj_f_orig H U u' u'.1).mpr rfl,
          mem_augHyperVerts_orig.mpr (hUV u'.2), by simp [σ, u'.2]⟩
    | orig w =>
      have hwnU : w ∉ U := fun hwU ↦ by simp [σ, hwU] at hnone
      rcases augHyperGraph_adj_orig_iff.mp he with ⟨e', rfl, hw'⟩ | ⟨u', rfl, hwu⟩
      · have he'E : e' ∈ E := hH.mem_of_mem_adj (mem_augHyperVerts_orig.mp hv) hw'
        obtain ⟨u', hu'N, hu'U⟩ := covers_iff.mp hU_cov e' he'E
        exact ⟨.orig u', (augHyperGraph_adj_orig_orig H U e' u').mpr hu'N,
          mem_augHyperVerts_orig.mpr (hUV hu'U), by simp [σ, hu'U]⟩
      · exact False.elim (hwnU (hwu ▸ u'.2))
    | e₀ => exact False.elim (notMem_augHyperVerts_e₀ hv)
    | f u => exact False.elim (notMem_augHyperVerts_f u hv)
  · intro v hv x₁ hx₁ x₂ hx₂
    rcases mem_sigmaNeighbors.mp hx₁ with ⟨_, hne₁, e₁, hσ₁, hadj₁⟩
    rcases mem_sigmaNeighbors.mp hx₂ with ⟨_, hne₂, e₂, hσ₂, hadj₂⟩
    rcases hσ_cases x₁ e₁ hσ₁ with ⟨rfl, rfl⟩ | ⟨w₁, hw₁, e_w1, rfl, rfl, heM₁, hadj_w1⟩ <;>
      rcases hσ_cases x₂ e₂ hσ₂ with ⟨rfl, rfl⟩ | ⟨w₂, hw₂, e_w2, rfl, rfl, heM₂, hadj_w2⟩
    · rfl
    · rcases augHyperGraph_adj_e₀_iff.mp hadj₁ with rfl | rfl
      · exact False.elim (hne₁ rfl)
      · simp [augHyperGraph_adj_orig_iff] at hadj₂
    · rcases augHyperGraph_adj_e₀_iff.mp hadj₂ with rfl | rfl
      · exact False.elim (hne₂ rfl)
      · simp [augHyperGraph_adj_orig_iff] at hadj₁
    · cases v with
      | orig y =>
        have h1 : H.Adj e_w1 y := (augHyperGraph_adj_orig_orig H U e_w1 y).mp hadj₁
        have h2 : H.Adj e_w2 y := (augHyperGraph_adj_orig_orig H U e_w2 y).mp hadj₂
        have heq_e : e_w1 = e_w2 := splits_iff.mp hM_splits y
          (mem_augHyperVerts_orig.mp hv) ⟨h1.symm, heM₁⟩ ⟨h2.symm, heM₂⟩
        subst heq_e
        have heq_w : w₁ = w₂ :=
          splits_iff.mp hU_splits e_w1 (hM_sub heM₁) ⟨hadj_w1.symm, hw₁⟩ ⟨hadj_w2.symm, hw₂⟩
        rw [heq_w]
      | v₀ => simp [augHyperGraph_adj_orig_iff] at hadj₁
      | v₁ => simp [augHyperGraph_adj_orig_iff] at hadj₁
      | e₀ => exact False.elim (notMem_augHyperVerts_e₀ hv)
      | f u => exact False.elim (notMem_augHyperVerts_f u hv)
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rcases mem_sigmaNeighbors.mp hx with ⟨_, hne, e, hσ, hadj⟩
    have he0 : e = .e₀ := augHyperGraph_adj_v₀_iff.mp hadj.symm
    subst he0
    rcases hσ_cases x .e₀ hσ with ⟨rfl, _⟩ | ⟨_, _, _, _, heq, _, _⟩
    · exact hne rfl
    · cases heq

/-- **Proposition 6(2)** (`\label{prop6}`, `main.tex:313,316`): if a finite balanced hypergraph `H`
with independent transversal `U` has no matching covering `U`, there exists an assignment `(V', σ)`
for `(H', v₀)` with `σ(v₀) = ⊥`. -/
theorem prop6_no_matching [Finite W] {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H)
    (hU_ind : IsHyperIndep H V E U) (hU_tr : IsHyperTransversal H V E U)
    (hno : ¬ ∃ M, IsHyperMatching H V E M ∧ Covers H M U) :
    ∃ A : HyperAssignment H V E U, A.σ .v₀ = none := by
  classical
  obtain ⟨hUV, _⟩ := isHyperIndep_iff.mp hU_ind
  obtain ⟨_, hU_cov⟩ := isHyperTransversal_iff.mp hU_tr
  have hcov_VE : Covers H V E := covers_iff.mpr fun e he ↦ by
    obtain ⟨u, huN, huU⟩ := covers_iff.mp hU_cov e he
    exact ⟨u, huN, hUV huU⟩
  obtain ⟨M, hM, hMc⟩ := exists_max_matching H V E
  obtain ⟨T, hT, hTc⟩ := exists_min_transversal hcov_VE
  have hMT_eq : M.ncard = T.ncard := by
    rw [hMc, hTc]
    exact matchingNum_eq_transversalNum_of_isBalanced hH hBal hcov_VE
  obtain ⟨hCS_M, hCS_T⟩ := complementary_slackness hM hT hMT_eq
  obtain ⟨hM_sub, hM_splits⟩ := isHyperMatching_iff.mp hM
  obtain ⟨hT_sub, hT_cov⟩ := isHyperTransversal_iff.mp hT
  have hex_r : ∃ r ∈ U, ∀ e ∈ M, ¬ H.Adj r e := by
    by_contra hall
    push Not at hall
    exact hno ⟨M, hM, covers_iff.mpr fun u hu ↦ by
      obtain ⟨e, heM, hadj⟩ := hall u hu
      exact ⟨e, hadj, heM⟩⟩
  obtain ⟨r, hrU, hr_unm⟩ := hex_r
  have hr_notT : r ∉ T := fun hrT ↦ by
    obtain ⟨e, ⟨heM, hadj⟩, _⟩ := hCS_T r hrT
    exact hr_unm e heM hadj
  have hpickM : ∀ t, t ∈ T → ∃ e ∈ M, H.Adj t e := fun t ht ↦ by
    obtain ⟨e, ⟨heM, hadj⟩, _⟩ := hCS_T t ht
    exact ⟨e, heM, hadj⟩
  let σ : AugHyperNode W U → Option (AugHyperNode W U) := fun x ↦
    match x with
    | .v₁ => some (.f ⟨r, hrU⟩)
    | .orig w => if hw : w ∈ T then some (.orig (hpickM w hw).choose) else none
    | _ => none
  have hσ_cases : ∀ x e, σ x = some e →
      (x = .v₁ ∧ e = .f ⟨r, hrU⟩) ∨
      (∃ (t : W) (ht : t ∈ T) (e_t : W), x = .orig t ∧ e = .orig e_t ∧ e_t ∈ M ∧ H.Adj t e_t) := by
    intro x e he
    cases x with
    | v₁ => cases he; exact Or.inl ⟨rfl, rfl⟩
    | orig w =>
      dsimp only [σ] at he
      split_ifs at he with hw
      cases he
      exact Or.inr ⟨w, hw, _, rfl, rfl, (hpickM w hw).choose_spec.1, (hpickM w hw).choose_spec.2⟩
    | v₀ => cases he
    | e₀ => cases he
    | f u => cases he
  refine ⟨⟨augHyperVerts V U, σ, Set.Subset.rfl, mem_augHyperVerts_v₀, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro v _ e he
    rcases hσ_cases v e he with ⟨_, rfl⟩ | ⟨_, _, e_t, _, rfl, heM, _⟩
    · exact mem_augHyperEdges_f ⟨r, hrU⟩
    · exact mem_augHyperEdges_orig.mpr (hM_sub heM)
  · intro v _ e he
    rcases hσ_cases v e he with ⟨rfl, rfl⟩ | ⟨t, ht, e_t, rfl, rfl, heM, hadj⟩
    · refine ⟨augHyperGraph_adj_v₁_f H U ⟨r, hrU⟩, fun u hu hne ↦ ?_⟩
      rcases augHyperGraph_adj_f_iff.mp hu with rfl | rfl
      · exact False.elim (hne rfl)
      · exact ⟨mem_augHyperVerts_orig.mpr (hUV hrU), by simp [σ, hr_notT]⟩
    · refine ⟨(augHyperGraph_adj_orig_orig H U t e_t).mpr hadj, fun u hu hne ↦ ?_⟩
      rcases augHyperGraph_adj_orig_iff.mp hu with ⟨w', rfl, hw'⟩ | ⟨u', rfl, heu⟩
      · have hw'V : w' ∈ V := hH.symm.mem_of_mem_adj (hM_sub heM) hw'
        have hw'nT : w' ∉ T := fun hw'T ↦ by
          obtain ⟨t₀, _, huniq⟩ := hCS_M e_t heM
          have h1 : w' = t₀ := huniq w' ⟨hw'T, hw'⟩
          have h2 : t = t₀ := huniq t ⟨ht, hadj.symm⟩
          exact hne (congrArg AugHyperNode.orig (h1.trans h2.symm))
        exact ⟨mem_augHyperVerts_orig.mpr hw'V, by simp [σ, hw'nT]⟩
      · exact False.elim (Set.disjoint_left.mp hH.disjoint (hUV (heu ▸ u'.2)) (hM_sub heM))
  · intro v hv hnone e he
    cases v with
    | v₀ =>
      rw [augHyperGraph_adj_v₀_iff] at he; subst he
      exact ⟨.v₁, augHyperGraph_adj_e₀_v₁ H U, mem_augHyperVerts_v₁, by simp [σ]⟩
    | v₁ => simp [σ] at hnone
    | orig w =>
      rcases augHyperGraph_adj_orig_iff.mp he with ⟨e', rfl, hw'⟩ | ⟨u', rfl, _⟩
      · have he'E : e' ∈ E := hH.mem_of_mem_adj (mem_augHyperVerts_orig.mp hv) hw'
        obtain ⟨t, htN, htT⟩ := covers_iff.mp hT_cov e' he'E
        exact ⟨.orig t, (augHyperGraph_adj_orig_orig H U e' t).mpr htN,
          mem_augHyperVerts_orig.mpr (hT_sub htT), by simp [σ, htT]⟩
      · exact ⟨.v₁, augHyperGraph_adj_f_v₁ H U u', mem_augHyperVerts_v₁, by simp [σ]⟩
    | e₀ => exact False.elim (notMem_augHyperVerts_e₀ hv)
    | f u => exact False.elim (notMem_augHyperVerts_f u hv)
  · intro v hv x₁ hx₁ x₂ hx₂
    rcases mem_sigmaNeighbors.mp hx₁ with ⟨_, hne₁, e₁, hσ₁, hadj₁⟩
    rcases mem_sigmaNeighbors.mp hx₂ with ⟨_, hne₂, e₂, hσ₂, hadj₂⟩
    rcases hσ_cases x₁ e₁ hσ₁ with ⟨rfl, rfl⟩ | ⟨t₁, ht₁, e_t1, rfl, rfl, heM₁, hadj_t1⟩ <;>
      rcases hσ_cases x₂ e₂ hσ₂ with ⟨rfl, rfl⟩ | ⟨t₂, ht₂, e_t2, rfl, rfl, heM₂, hadj_t2⟩
    · rfl
    · rcases augHyperGraph_adj_f_iff.mp hadj₁ with rfl | rfl
      · exact False.elim (hne₁ rfl)
      · exact False.elim (hr_unm e_t2 heM₂
          ((augHyperGraph_adj_orig_orig H U e_t2 r).mp hadj₂).symm)
    · rcases augHyperGraph_adj_f_iff.mp hadj₂ with rfl | rfl
      · exact False.elim (hne₂ rfl)
      · exact False.elim (hr_unm e_t1 heM₁
          ((augHyperGraph_adj_orig_orig H U e_t1 r).mp hadj₁).symm)
    · cases v with
      | orig y =>
        have h1 : H.Adj e_t1 y := (augHyperGraph_adj_orig_orig H U e_t1 y).mp hadj₁
        have h2 : H.Adj e_t2 y := (augHyperGraph_adj_orig_orig H U e_t2 y).mp hadj₂
        have heq_e : e_t1 = e_t2 := splits_iff.mp hM_splits y
          (mem_augHyperVerts_orig.mp hv) ⟨h1.symm, heM₁⟩ ⟨h2.symm, heM₂⟩
        subst heq_e
        obtain ⟨t₀, _, huniq⟩ := hCS_M e_t1 heM₁
        have ht1_eq : t₁ = t₀ := huniq t₁ ⟨ht₁, hadj_t1.symm⟩
        have ht2_eq : t₂ = t₀ := huniq t₂ ⟨ht₂, hadj_t2.symm⟩
        rw [ht1_eq, ht2_eq]
      | v₀ => simp [augHyperGraph_adj_orig_iff] at hadj₁
      | v₁ => simp [augHyperGraph_adj_orig_iff] at hadj₁
      | e₀ => exact False.elim (notMem_augHyperVerts_e₀ hv)
      | f u => exact False.elim (notMem_augHyperVerts_f u hv)
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rcases mem_sigmaNeighbors.mp hx with ⟨_, _, e, hσ, hadj⟩
    have he0 : e = .e₀ := augHyperGraph_adj_v₀_iff.mp hadj.symm
    subst he0
    rcases hσ_cases x .e₀ hσ with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _, _⟩ <;> cases heq

/-- **Proposition 6** (`\label{prop6}`, `main.tex:313-318`): combined existence of hypergraph
assignments in both cases. -/
theorem prop6 [Finite W] {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H)
    (hU_ind : IsHyperIndep H V E U) (hU_tr : IsHyperTransversal H V E U) :
    ((∃ M, IsHyperMatching H V E M ∧ Covers H M U) →
      ∃ A : HyperAssignment H V E U, A.σ .v₀ ≠ none) ∧
    ((¬ ∃ M, IsHyperMatching H V E M ∧ Covers H M U) →
      ∃ A : HyperAssignment H V E U, A.σ .v₀ = none) :=
  ⟨prop6_matching hH hU_ind hU_tr, prop6_no_matching hH hBal hU_ind hU_tr⟩

/-- **Theorem 4** (`\label{thm4}`, `main.tex:308-309`): let `H` be a finite balanced hypergraph
with independent transversal `U`, and let `(H', v₀)` be the augmented hypergraph. Then `H` has a
matching covering `U` iff Player 2 has a winning strategy in `𝒢(H', v₀)`. -/
theorem thm4 [Finite W] {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H)
    (hU_ind : IsHyperIndep H V E U) (hU_tr : IsHyperTransversal H V E U) :
    (∃ M, IsHyperMatching H V E M ∧ Covers H M U) ↔
      HyperPlayer2HasWinningStrategy H V E U := by
  have hUV : U ⊆ V := (isHyperTransversal_iff.mp hU_tr).1
  constructor
  · intro hM
    obtain ⟨A, hσ⟩ := prop6_matching hH hU_ind hU_tr hM
    exact prop5_player2 hH hBal hUV A hσ
  · intro hP2
    by_contra hno
    obtain ⟨A, hσ⟩ := prop6_no_matching hH hBal hU_ind hU_tr hno
    exact not_both_hyper_winning_strategies ⟨prop5_player1 hH hBal hUV A hσ, hP2⟩

end Proposition6AndTheorem4

end Papers.arxiv_2211_00711
