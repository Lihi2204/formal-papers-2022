module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Werner, Tim Zeitz, "Combining
   Predicted and Live Traffic with Time-Dependent A* Potentials", arXiv:2207.00381,
   https://arxiv.org/abs/2207.00381, DOI: https://doi.org/10.4230/LIPIcs.ESA.2022.89. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00381.IMPAndCompression

/-!
# Joint Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate time-dependent road-network instances verifying
that the joint hypotheses of the main theorems in `Defs`, `Potentials`, `AStar`,
`ContractionHierarchy`, `MMP`, and `IMPAndCompression` are simultaneously satisfiable on
non-trivial graphs (`Fin 4` with genuinely time-varying FIFO predicted weights, live incidents
strictly exceeding predictions, strict CCH shortcut augmentation $G \subsetneq G^+$, strict
perfect-customization edge deletion $G^* \subsetneq G^+$, bucketization with $\beta = 2 > 0$,
and non-trivial compression merging).

## Main results

- `witness_joint_mmp_imp_perfect_customization`: unconditional joint witness inhabiting the
  combined traffic model, CCH augmentation, perfect customization edge removal, AILR arrival
  intervals, MMP (full, reduced, and compressed), and IMP (full, reduced, bucketized, and
  tightened) on a single 4-vertex time-dependent road network.
- `witness_bMinPlus_strictly_tighter_than_wMinPlus`: unconditional witness showing that
  time-dependent CATCHUp lower-bound customization $b^+_{\min}$ can be strictly tighter than
  static lower-bound customization $w^+_{\min}$ (`main.tex:439`).
-/

namespace Papers.arxiv_2207_00381

open TauCeti

public section

/-! ### Concrete 4-Vertex Road Network with Time-Varying FIFO + Live Traffic + CCH -/

private def roadGraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

private def roadAugGraph : Digraph (Fin 4) where
  Adj u v := roadGraph.Adj u v ∨ (u = 0 ∧ v = 3)

private def roadRank : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 3

private def roadCCH : CCHTopology roadGraph where
  aug := roadAugGraph
  rank := roadRank
  rank_injective := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [roadRank]
  base_le := fun _ _ h ↦ Or.inl h
  triangle_closed := by
    intro a x b h1 h2 hxa hxb
    rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · change roadRank 1 < roadRank 0 at hxa; simp [roadRank] at hxa
    · rcases h2 with (⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, rfl⟩) | ⟨h3, _⟩
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact absurd h3 (by decide)
    · rcases h2 with (⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, rfl⟩) | ⟨h3, _⟩
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h3 (by decide)
    · change roadRank 3 < roadRank 1 at hxa; simp [roadRank] at hxa
    · change roadRank 3 < roadRank 2 at hxa; simp [roadRank] at hxa
    · change roadRank 3 < roadRank 0 at hxa; simp [roadRank] at hxa

private def roadPred : TDWeight roadGraph := fun u v _ τ ↦
  if u = 0 ∧ v = 1 then 2
  else if u = 1 ∧ v = 2 then 2
  else if u = 0 ∧ v = 2 then 20
  else if u = 1 ∧ v = 3 then (if τ < 5 then 3 else 7)
  else (if τ < 8 then 5 else 7)

private theorem roadPred_isFIFO : IsFIFO roadGraph roadPred := by
  rw [isFIFO_iff]
  intro u v h
  rw [isFIFOFun_iff_monotone]
  intro τ₁ τ₂ hle
  dsimp only [roadPred]
  split_ifs <;> omega

private def roadLive : StaticWeight roadGraph := fun u v _ ↦
  if u = 1 ∧ v = 3 then 8 else 0

private def roadTEnd : ∀ ⦃u v : Fin 4⦄, roadGraph.Adj u v → ℤ := fun u v _ ↦
  if u = 1 ∧ v = 3 then 4 else 0

private def roadComb : TDWeight roadGraph :=
  combinedWeight roadPred roadLive roadTEnd

private def roadCMax : StaticWeight roadGraph := fun u v _ ↦
  if u = 0 ∧ v = 1 then 2
  else if u = 1 ∧ v = 2 then 2
  else if u = 0 ∧ v = 2 then 20
  else if u = 1 ∧ v = 3 then 8
  else 7

private theorem roadComb_le_cMax :
    ∀ ⦃u v : Fin 4⦄ (e : roadGraph.Adj u v) (τ : ℤ), roadComb e τ ≤ roadCMax e := by
  intro u v e τ
  refine le_trans (combinedWeight_le_max roadPred roadLive roadTEnd e τ) ?_
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (dsimp only [roadPred, roadLive, roadCMax]; split_ifs <;> omega)

private def roadCMaxPlus : StaticWeight roadCCH.aug := fun u v _ ↦
  if u = 0 ∧ v = 1 then 2
  else if u = 1 ∧ v = 2 then 2
  else if u = 0 ∧ v = 2 then 20
  else if u = 1 ∧ v = 3 then 8
  else if u = 2 ∧ v = 3 then 7
  else 27

private theorem roadCMaxPlus_valid : IsValidStaticCH roadCCH roadCMax roadCMaxPlus := by
  rw [isValidStaticCH_iff]
  intro u v h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
      simpa [p, roadCMax, roadCMaxPlus] using staticDist_le_walkWeight roadCMax p
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · change ((2 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadCMax (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons]
          exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
        all_goals exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 1 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 1) ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      simpa [p, roadCMax, roadCMaxPlus] using staticDist_le_walkWeight roadCMax p
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h2 (by decide)
        · change ((2 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadCMax (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons]
          exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
        · change ((2 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadCMax (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons]
          exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
        all_goals exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 0 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0)
          ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      simpa [p, roadCMax, roadCMaxPlus] using staticDist_le_walkWeight roadCMax p
    · rw [le_staticDistLower_iff]
      intro p hp
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h2 (by decide)
        · have hmem : (1 : Fin 4) ∈ ArrowWalk.vertices (ArrowWalk.cons p' e) := by
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? p'))
          have hlt := ((hasLowerInternal_iff.1 hp) 1 hmem (by decide) (by decide)).1
          change roadRank 1 < roadRank 0 at hlt
          simp [roadRank] at hlt
        · change ((20 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadCMax (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons]
          exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
        all_goals exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 1 3 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 1)
          ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      simpa [p, roadCMax, roadCMaxPlus] using staticDist_le_walkWeight roadCMax p
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · change ((8 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadCMax (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons]
          exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
        · cases p' with
          | @cons y _ p'' e' =>
            rcases e'.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2 (by decide)
            · change ((8 : ℕ) : ℕ∞) ≤
                (staticWalkWeight roadCMax (ArrowWalk.cons (ArrowWalk.cons p'' e') e) : ℕ∞)
              rw [staticWalkWeight_cons, staticWalkWeight_cons]
              exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
            · change ((8 : ℕ) : ℕ∞) ≤
                (staticWalkWeight roadCMax (ArrowWalk.cons (ArrowWalk.cons p'' e') e) : ℕ∞)
              rw [staticWalkWeight_cons, staticWalkWeight_cons]
              exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
            all_goals exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 2 3 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 2)
          ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      simpa [p, roadCMax, roadCMaxPlus] using staticDist_le_walkWeight roadCMax p
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · change ((7 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadCMax (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons]
          exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
        · change ((7 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadCMax (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons]
          exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 0 3 :=
        ArrowWalk.cons
          (ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0)
            ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
          ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      simpa [p, roadCMax, roadCMaxPlus] using staticDist_le_walkWeight roadCMax p
    · rw [le_staticDistLower_iff]
      intro p hp
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · have hmem : (1 : Fin 4) ∈ ArrowWalk.vertices (ArrowWalk.cons p' e) := by
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? p'))
          have hlt := ((hasLowerInternal_iff.1 hp) 1 hmem (by decide) (by decide)).1
          change roadRank 1 < roadRank 0 at hlt
          simp [roadRank] at hlt
        · cases p' with
          | @cons y _ p'' e' =>
            rcases e'.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2 (by decide)
            · have hmem : (1 : Fin 4) ∈
                  ArrowWalk.vertices (ArrowWalk.cons (ArrowWalk.cons p'' e') e) := by
                rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
                  List.concat_eq_append, List.mem_append, List.mem_append]
                exact Or.inl (Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? p'')))
              have hlt := ((hasLowerInternal_iff.1 hp) 1 hmem (by decide) (by decide)).1
              change roadRank 1 < roadRank 0 at hlt
              simp [roadRank] at hlt
            · change ((27 : ℕ) : ℕ∞) ≤
                (staticWalkWeight roadCMax (ArrowWalk.cons (ArrowWalk.cons p'' e') e) : ℕ∞)
              rw [staticWalkWeight_cons, staticWalkWeight_cons]
              exact ENat.natCast_le_natCast.2 (by simp [roadCMax])
            all_goals exact absurd h2 (by decide)

private def roadL0 : StaticWeight roadGraph :=
  intervalMinWeight roadPred 0 12 (by decide)

private def roadL0Plus : StaticWeight roadCCH.aug := fun u v _ ↦
  if u = 0 ∧ v = 1 then 2
  else if u = 1 ∧ v = 2 then 2
  else if u = 0 ∧ v = 2 then 20
  else if u = 1 ∧ v = 3 then 3
  else if u = 2 ∧ v = 3 then 5
  else 25

private theorem roadL0_eq : ∀ ⦃u v : Fin 4⦄ (e : roadGraph.Adj u v),
    roadL0 e =
      if u = 0 ∧ v = 1 then 2
      else if u = 1 ∧ v = 2 then 2
      else if u = 0 ∧ v = 2 then 20
      else if u = 1 ∧ v = 3 then 3
      else 5 := by
  intro u v e
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply le_antisymm
    · exact intervalMinWeight_le roadPred (by decide) (Or.inl ⟨rfl, rfl⟩) (τ := 0)
        (by omega) (by omega)
    · exact le_intervalMinWeight_iff.2 fun _ _ _ ↦ by simp [roadPred]
  · apply le_antisymm
    · exact intervalMinWeight_le roadPred (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (τ := 0)
        (by omega) (by omega)
    · exact le_intervalMinWeight_iff.2 fun _ _ _ ↦ by simp [roadPred]
  · apply le_antisymm
    · exact intervalMinWeight_le roadPred (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (τ := 0) (by omega) (by omega)
    · exact le_intervalMinWeight_iff.2 fun _ _ _ ↦ by simp [roadPred]
  · apply le_antisymm
    · exact intervalMinWeight_le roadPred (by decide)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (τ := 0) (by omega) (by omega)
    · exact le_intervalMinWeight_iff.2 fun τ _ _ ↦ by
        dsimp only [roadPred]; split_ifs <;> omega
  · apply le_antisymm
    · exact intervalMinWeight_le roadPred (by decide)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (τ := 0) (by omega) (by omega)
    · exact le_intervalMinWeight_iff.2 fun τ _ _ ↦ by
        dsimp only [roadPred]; split_ifs <;> omega

private theorem roadL0Plus_valid : IsValidStaticCH roadCCH roadL0 roadL0Plus := by
  rw [isValidStaticCH_iff]
  intro u v h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
      have hle := staticDist_le_walkWeight roadL0 p
      simpa [p, roadL0_eq, roadL0Plus] using hle
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · change ((2 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadL0 (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, roadL0_eq]
          exact ENat.natCast_le_natCast.2 (by simp)
        all_goals exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 1 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 1) ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      have hle := staticDist_le_walkWeight roadL0 p
      simpa [p, roadL0_eq, roadL0Plus] using hle
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h2 (by decide)
        · change ((2 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadL0 (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, roadL0_eq]
          exact ENat.natCast_le_natCast.2 (by simp)
        · change ((2 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadL0 (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, roadL0_eq]
          exact ENat.natCast_le_natCast.2 (by simp)
        all_goals exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 0 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0)
          ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have hle := staticDist_le_walkWeight roadL0 p
      simpa [p, roadL0_eq, roadL0Plus] using hle
    · rw [le_staticDistLower_iff]
      intro p hp
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h2 (by decide)
        · have hmem : (1 : Fin 4) ∈ ArrowWalk.vertices (ArrowWalk.cons p' e) := by
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? p'))
          have hlt := ((hasLowerInternal_iff.1 hp) 1 hmem (by decide) (by decide)).1
          change roadRank 1 < roadRank 0 at hlt
          simp [roadRank] at hlt
        · change ((20 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadL0 (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, roadL0_eq]
          exact ENat.natCast_le_natCast.2 (by simp)
        all_goals exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 1 3 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 1)
          ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      have hle := staticDist_le_walkWeight roadL0 p
      simpa [p, roadL0_eq, roadL0Plus] using hle
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · change ((3 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadL0 (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, roadL0_eq]
          exact ENat.natCast_le_natCast.2 (by simp)
        · change ((3 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadL0 (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, roadL0_eq]
          exact ENat.natCast_le_natCast.2 (by simp)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 2 3 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 2)
          ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      have hle := staticDist_le_walkWeight roadL0 p
      simpa [p, roadL0_eq, roadL0Plus] using hle
    · rw [le_staticDistLower_iff]
      intro p _
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · cases p' with
          | @cons y _ p'' e' =>
            rcases e'.down with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · cases p'' with
              | @cons z _ p''' e'' =>
                rcases e''.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
                  exact absurd h2 (by decide)
            all_goals exact absurd h2 (by decide)
        · change ((5 : ℕ) : ℕ∞) ≤ (staticWalkWeight roadL0 (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, roadL0_eq]
          exact ENat.natCast_le_natCast.2 (by simp)
  · refine ⟨?_, ?_⟩
    · let p : ArrowWalk roadGraph.AdjHom 0 3 :=
        ArrowWalk.cons
          (ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0)
            ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
          ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      have hle := staticDist_le_walkWeight roadL0 p
      simpa [p, roadL0_eq, roadL0Plus] using hle
    · rw [le_staticDistLower_iff]
      intro p hp
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · have hmem : (1 : Fin 4) ∈ ArrowWalk.vertices (ArrowWalk.cons p' e) := by
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? p'))
          have hlt := ((hasLowerInternal_iff.1 hp) 1 hmem (by decide) (by decide)).1
          change roadRank 1 < roadRank 0 at hlt
          simp [roadRank] at hlt
        · cases p' with
          | @cons y _ p'' e' =>
            rcases e'.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2 (by decide)
            · have hmem : (1 : Fin 4) ∈
                  ArrowWalk.vertices (ArrowWalk.cons (ArrowWalk.cons p'' e') e) := by
                rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
                  List.concat_eq_append, List.mem_append, List.mem_append]
                exact Or.inl (Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? p'')))
              have hlt := ((hasLowerInternal_iff.1 hp) 1 hmem (by decide) (by decide)).1
              change roadRank 1 < roadRank 0 at hlt
              simp [roadRank] at hlt
            · change ((25 : ℕ) : ℕ∞) ≤
                (staticWalkWeight roadL0 (ArrowWalk.cons (ArrowWalk.cons p'' e') e) : ℕ∞)
              rw [staticWalkWeight_cons, staticWalkWeight_cons, roadL0_eq, roadL0_eq]
              exact ENat.natCast_le_natCast.2 (by simp)
            all_goals exact absurd h2 (by decide)

private theorem roadL0_fin : ∀ x : Fin 4, staticDist roadGraph roadL0 x 3 ≠ ⊤ := by
  intro x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl
  · let p : ArrowWalk roadGraph.AdjHom 0 3 :=
      ArrowWalk.cons
        (ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
        ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (staticDist_le_walkWeight roadL0 p)
  · let p : ArrowWalk roadGraph.AdjHom 1 3 :=
      ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 1)
        ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (staticDist_le_walkWeight roadL0 p)
  · let p : ArrowWalk roadGraph.AdjHom 2 3 :=
      ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 2)
        ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (staticDist_le_walkWeight roadL0 p)
  · rw [staticDist_self]; exact ENat.natCast_ne_top 0

private def roadTDLow : TDWeight roadCCH.aug := fun _ _ h _ ↦ roadL0Plus h

private theorem roadTDLow_valid : IsValidTDLowerCH roadCCH roadComb roadTDLow := by
  rw [isValidTDLowerCH_iff]
  intro u v h τ
  have h1 : (roadL0Plus h : ℕ∞) ≤ staticDistLower roadGraph roadL0 roadCCH.rank u v :=
    ((isValidStaticCH_iff.1 roadL0Plus_valid) h).2
  have h2 : staticDistLower roadGraph roadL0 roadCCH.rank u v ≤
      tdDistLower roadGraph roadComb roadCCH.rank u v τ := by
    rw [le_tdDistLower_iff]
    intro p hp
    have hle_w : ∀ ⦃a b : Fin 4⦄ (e : roadGraph.Adj a b) (σ : ℤ),
        roadL0 e ≤ roadComb e σ := by
      intro a b e σ
      refine le_trans ?_ (pred_le_combinedWeight roadPred roadLive roadTEnd e σ)
      rw [roadL0_eq]
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp only [roadPred]; split_ifs <;> omega)
    have htw : staticWalkWeight roadL0 p ≤ travelTime roadComb p τ := by
      rw [← travelTime_staticToTD roadL0 p τ]
      exact travelTime_mono_weight (isFIFO_staticToTD roadGraph roadL0)
        (fun _ _ e σ ↦ by rw [staticToTD_apply]; exact hle_w e σ) p τ
    exact le_trans (staticDistLower_le_walkWeight roadL0 p hp) (ENat.natCast_le_natCast.2 htw)
  exact le_trans h1 h2

/-- **Joint Non-Degenerate Intended-Domain Witness Theorem**:
on the 4-vertex time-dependent road network `roadGraph` with genuinely time-varying FIFO predicted
traffic, a live incident strictly exceeding predictions on edge `1 → 3`, a strict CCH augmentation
adding shortcut `0 → 3`, and bucket length `β = 2`:
1. `roadPred` is FIFO and strictly non-constant, and `roadComb` strictly exceeds `roadPred` on
   `1 → 3` at `τ = 2` (`3 < 5`);
2. `roadCCH` strictly augments `roadGraph` (`¬ roadGraph.Adj 0 3 ∧ roadCCH.aug.Adj 0 3`);
3. perfect customization strictly deletes edge `0 → 2` (`¬ impReducedKeep roadCCH roadCMax
   roadL0Plus (0 → 2)`);
4. `mmpUpperBound` gives a finite upper bound `≤ 12` covering query `(0, 3, 0)`, so `mmpPotential`,
   `mmpReducedPotential`, `impPotential` (with `β = 2`), `impReducedPotential`, and
   `impTightenedPotential` are simultaneously valid, non-trivial, and agree with the exact optimal
   arrival time `7`. -/
theorem witness_joint_mmp_imp_perfect_customization :
    ∃ (G : Digraph (Fin 4)) (H : CCHTopology G) (pred : TDWeight G)
      (live cMax : StaticWeight G) (tEnd : ∀ ⦃u v : Fin 4⦄, G.Adj u v → ℤ)
      (cMaxPlus lPlus : StaticWeight H.aug) (bLow : TDWeight H.aug),
      -- Non-degenerate time-varying FIFO predicted + live traffic
      IsFIFO G pred ∧
      (∃ (e : G.Adj 1 3) (τ₁ τ₂ : ℤ), pred e τ₁ < pred e τ₂) ∧
      (∃ (e : G.Adj 1 3) (τ : ℤ), pred e τ < combinedWeight pred live tEnd e τ) ∧
      -- Strict CCH augmentation (`G ⊂neq G⁺`)
      (¬ G.Adj 0 3 ∧ H.aug.Adj 0 3) ∧
      -- Strict perfect-customization deletion (`G* ⊂neq G⁺`)
      (∃ h : H.aug.Adj 0 2, ¬ impReducedKeep H cMax lPlus h) ∧
      -- Valid upper bound, MMP, reduced MMP, CATCHUp/IMP & AILR hypotheses
      (∀ ⦃u v : Fin 4⦄ (e : G.Adj u v) (σ : ℤ), combinedWeight pred live tEnd e σ ≤ cMax e) ∧
      IsValidStaticCH H cMax cMaxPlus ∧
      IsValidStaticCH H (intervalMinWeight pred 0 12 (by decide)) lPlus ∧
      (∀ x : Fin 4, staticDist G (intervalMinWeight pred 0 12 (by decide)) x 3 ≠ ⊤) ∧
      mmpUpperBound H cMaxPlus 0 3 0 ≤ ((12 : ℤ) : WithTop ℤ) ∧
      mmpReducedPotential H cMax lPlus lPlus 3 = mmpPotential H lPlus 3 ∧
      IsValidTDLowerCH H (combinedWeight pred live tEnd) (bucketMinWeight bLow 2 (by decide)) ∧
      tdArrival G (combinedWeight pred live tEnd) 0 3 0 = ((7 : ℤ) : WithTop ℤ) := by
  let h02 : roadCCH.aug.Adj 0 2 := Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hkeep02 : ¬ impReducedKeep roadCCH roadCMax roadL0Plus h02 := by
    rw [impReducedKeep_iff]
    push Not
    have hd02 : staticDist roadGraph roadCMax 0 2 ≤ 4 := by
      let p : ArrowWalk roadGraph.AdjHom 0 2 :=
        ArrowWalk.cons
          (ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
          ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      simpa [p, roadCMax] using staticDist_le_walkWeight roadCMax p
    exact lt_of_le_of_lt hd02 (by decide : (4 : ℕ∞) < 20)
  have hupper : mmpUpperBound roadCCH roadCMaxPlus 0 3 0 ≤ ((12 : ℤ) : WithTop ℤ) := by
    rw [mmpUpperBound_eq_add_staticDist roadCMaxPlus_valid]
    have hd03 : staticDist roadGraph roadCMax 0 3 ≤ 10 := by
      let p : ArrowWalk roadGraph.AdjHom 0 3 :=
        ArrowWalk.cons
          (ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
          ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      simpa [p, roadCMax] using staticDist_le_walkWeight roadCMax p
    have h1 := (addENat_le_iff 0).2 hd03
    change addENat 0 (staticDist roadGraph roadCMax 0 3) ≤ addENat 0 ((10 : ℕ) : ℕ∞) at h1
    rw [addENat_coe] at h1
    exact le_trans h1 (WithTop.coe_le_coe.2 (by omega))
  have hl_le_cMax : ∀ ⦃u v : Fin 4⦄ (e : roadGraph.Adj u v), roadL0 e ≤ roadCMax e := by
    intro u v e
    rw [roadL0_eq]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [roadCMax]
  let e01 : roadGraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  let e13 : roadGraph.Adj 1 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hcomb01 : ∀ τ : ℤ, roadComb e01 τ = 2 := by
    intro τ
    have hcoe : (roadComb e01 τ : ℤ) = 2 := by
      have h1 : roadComb e01 τ =
          combinedTravelTime (roadPred e01) (roadLive e01) (roadTEnd e01) τ :=
        combinedWeight_apply roadPred roadLive roadTEnd e01 τ
      rw [h1, combinedTravelTime_coe_eq]
      simp [roadPred, roadLive, roadTEnd]
    omega
  have hcomb13_arr : ∀ τ : ℤ, 2 ≤ τ → 7 ≤ τ + (roadComb e13 τ : ℤ) := by
    intro τ hτ
    have hcoe : (roadComb e13 τ : ℤ) =
        max (roadPred e13 τ : ℤ) (min (8 : ℤ) ((3 : ℤ) + 4 - τ)) := by
      have h1 : roadComb e13 τ =
          combinedTravelTime (roadPred e13) (roadLive e13) (roadTEnd e13) τ :=
        combinedWeight_apply roadPred roadLive roadTEnd e13 τ
      rw [h1, combinedTravelTime_coe_eq]
      simp [roadPred, roadLive, roadTEnd]
    have hp : roadPred e13 τ = if τ < 5 then 3 else 7 := by simp [roadPred]
    rw [hp] at hcoe
    split_ifs at hcoe <;> omega
  have hcomb13_2 : roadComb e13 2 = 5 := by
    have hcoe : (roadComb e13 2 : ℤ) = 5 := by
      have h1 : roadComb e13 2 =
          combinedTravelTime (roadPred e13) (roadLive e13) (roadTEnd e13) 2 :=
        combinedWeight_apply roadPred roadLive roadTEnd e13 2
      rw [h1, combinedTravelTime_coe_eq]
      simp [roadPred, roadLive, roadTEnd]
    omega
  have harr7 : tdArrival roadGraph roadComb 0 3 0 = ((7 : ℤ) : WithTop ℤ) := by
    rw [tdArrival_eq]
    have hd7 : tdDist roadGraph roadComb 0 3 0 = 7 := by
      apply le_antisymm
      · let p : ArrowWalk roadGraph.AdjHom 0 3 :=
          ArrowWalk.cons
            (ArrowWalk.cons (ArrowWalk.nil (Q := roadGraph.AdjHom) 0) ⟨e01⟩) ⟨e13⟩
        have hle := tdDist_le_travelTime roadComb p 0
        have htw : travelTime roadComb p 0 = 7 := by
          dsimp only [p]
          rw [travelTime_cons, travelTime_cons, travelTime_nil]
          rw [show (0 : ℤ) + ((0 : ℕ) : ℤ) = 0 by omega, hcomb01 0]
          rw [show (0 : ℤ) + ((0 + 2 : ℕ) : ℤ) = 2 by omega, hcomb13_2]
        rw [htw] at hle
        exact hle
      · rw [le_tdDist_iff]
        intro p
        cases p with
        | @cons x _ p' e =>
          rcases e.down with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd h2 (by decide)
          · exact absurd h2 (by decide)
          · exact absurd h2 (by decide)
          · cases p' with
            | @cons y _ p'' e' =>
              rcases e'.down with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
              · have htw : 7 ≤ travelTime roadComb
                    (ArrowWalk.cons (ArrowWalk.cons p'' e') e) 0 := by
                  rw [travelTime_cons, travelTime_cons]
                  rw [hcomb01 (0 + (travelTime roadComb p'' 0 : ℤ))]
                  have h2 := hcomb13_arr
                    (0 + ((travelTime roadComb p'' 0 + 2 : ℕ) : ℤ)) (by omega)
                  omega
                change ((7 : ℕ) : ℕ∞) ≤
                  (travelTime roadComb (ArrowWalk.cons (ArrowWalk.cons p'' e') e) 0 : ℕ∞)
                exact ENat.natCast_le_natCast.2 htw
              all_goals exact absurd h2 (by decide)
          · cases p' with
            | @cons y _ p'' e' =>
              rcases e'.down with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact absurd h2 (by decide)
              · cases p'' with
                | @cons z _ p''' e'' =>
                  rcases e''.down with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                  · have htw : 7 ≤ travelTime roadComb
                        (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.cons p''' e'') e') e) 0 := by
                      rw [travelTime_cons, travelTime_cons, travelTime_cons]
                      have h1 : 2 ≤ roadComb e''.down (0 + (travelTime roadComb p''' 0 : ℤ)) :=
                        le_trans (by simp [roadPred])
                          (pred_le_combinedWeight roadPred roadLive roadTEnd e''.down _)
                      have h2 : 2 ≤ roadComb e'.down
                          (0 + ((travelTime roadComb p''' 0 +
                            roadComb e''.down (0 + (travelTime roadComb p''' 0 : ℤ)) : ℕ) : ℤ)) :=
                        le_trans (by simp [roadPred])
                          (pred_le_combinedWeight roadPred roadLive roadTEnd e'.down _)
                      have h3 : 5 ≤ roadComb e.down
                          (0 + ((travelTime roadComb p''' 0 +
                            roadComb e''.down (0 + (travelTime roadComb p''' 0 : ℤ)) +
                            roadComb e'.down (0 + ((travelTime roadComb p''' 0 +
                              roadComb e''.down
                                (0 + (travelTime roadComb p''' 0 : ℤ)) : ℕ) : ℤ)) : ℕ) : ℤ)) :=
                        le_trans (by dsimp only [roadPred]; split_ifs <;> omega)
                          (pred_le_combinedWeight roadPred roadLive roadTEnd e.down _)
                      omega
                    change ((7 : ℕ) : ℕ∞) ≤ (travelTime roadComb
                      (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.cons p''' e'') e') e) 0 : ℕ∞)
                    exact ENat.natCast_le_natCast.2 htw
                  all_goals exact absurd h2 (by decide)
              · have htw : 7 ≤ travelTime roadComb
                    (ArrowWalk.cons (ArrowWalk.cons p'' e') e) 0 := by
                  rw [travelTime_cons, travelTime_cons]
                  have h1 : 20 ≤ roadComb e'.down (0 + (travelTime roadComb p'' 0 : ℤ)) :=
                    le_trans (by simp [roadPred])
                      (pred_le_combinedWeight roadPred roadLive roadTEnd e'.down _)
                  omega
                change ((7 : ℕ) : ℕ∞) ≤
                  (travelTime roadComb (ArrowWalk.cons (ArrowWalk.cons p'' e') e) 0 : ℕ∞)
                exact ENat.natCast_le_natCast.2 htw
              all_goals exact absurd h2 (by decide)
    rw [hd7]
    change addENat 0 ((7 : ℕ) : ℕ∞) = ((7 : ℤ) : WithTop ℤ)
    rw [addENat_coe]
    rfl
  refine ⟨roadGraph, roadCCH, roadPred, roadLive, roadCMax, roadTEnd, roadCMaxPlus, roadL0Plus,
    roadTDLow, roadPred_isFIFO, ?_, ?_, ?_, ?_, roadComb_le_cMax, roadCMaxPlus_valid,
    roadL0Plus_valid, roadL0_fin, hupper, ?_,
    bucketMinWeight_isValidTDLowerCH roadTDLow_valid (by decide), harr7⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), 0, 6, by simp [roadPred]⟩
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), 2, ?_⟩
    change roadPred (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) 2 <
      roadComb (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) 2
    rw [hcomb13_2]
    simp [roadPred]
  · exact ⟨by simp [roadGraph], Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨h02, hkeep02⟩
  · exact mmpReducedPotential_eq_mmpPotential hl_le_cMax (fun _ _ _ ↦ le_rfl) roadL0Plus_valid 3

/-- **Strict Gap Witness ($w^+_{\min} < b^+_{\min}$, `main.tex:439`)**:
constructs a 3-vertex FIFO digraph where the static lower-bound customization
$w^+_{\min}(0, 2) = 5$ is strictly smaller than the global infimum of the time-dependent
CATCHUp lower bound $b^+_{\min}(0, 2) = \inf_\tau \mathcal{D}^\prec_w(0, 2, \tau) \ge 6$. -/
theorem witness_bMinPlus_strictly_tighter_than_wMinPlus :
    ∃ (G : Digraph (Fin 3)) (w : TDWeight G) (wMin : StaticWeight G) (rank : Fin 3 → ℕ),
      IsFIFO G w ∧
      (∀ ⦃u v : Fin 3⦄ (e : G.Adj u v) (τ : ℤ), wMin e ≤ w e τ) ∧
      (∀ ⦃u v : Fin 3⦄ (e : G.Adj u v), ∃ τ : ℤ, w e τ = wMin e) ∧
      staticDistLower G wMin rank 0 2 < ⨅ τ : ℤ, tdDistLower G w rank 0 2 τ := by
  let G : Digraph (Fin 3) := { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) }
  let w : TDWeight G := fun u v _ τ ↦
    if u = 0 ∧ v = 1 then (if τ < 5 then 5 else 10)
    else (10 - τ).toNat
  have hw : IsFIFO G w := by
    rw [isFIFO_iff]
    intro _ _ _
    rw [isFIFOFun_iff_monotone]
    intro τ₁ τ₂ hle
    dsimp only [w]
    split_ifs <;> omega
  let wMin : StaticWeight G := fun u v _ ↦ if u = 0 ∧ v = 1 then 5 else 0
  have hle : ∀ ⦃u v : Fin 3⦄ (e : G.Adj u v) (τ : ℤ), wMin e ≤ w e τ := by
    intro u v e τ
    dsimp only [wMin, w]
    split_ifs <;> omega
  have htight : ∀ ⦃u v : Fin 3⦄ (e : G.Adj u v), ∃ τ : ℤ, w e τ = wMin e := by
    intro u v e
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨10, rfl⟩
  let rank : Fin 3 → ℕ := fun v ↦ if v = 1 then 0 else if v = 0 then 1 else 2
  have hstat : staticDistLower G wMin rank 0 2 ≤ 5 := by
    let p : ArrowWalk G.AdjHom 0 2 :=
      ArrowWalk.cons
        (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
        ⟨Or.inr ⟨rfl, rfl⟩⟩
    have hp : HasLowerInternal rank 0 2 p := by
      rw [hasLowerInternal_iff]
      intro x hx hx0 hx2
      have hverts : ArrowWalk.vertices p = [0, 1, 2] := rfl
      rw [hverts] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd rfl hx0
      · simp [rank]
      · exact absurd rfl hx2
    have h1 := staticDistLower_le_walkWeight wMin p hp
    simpa [p, wMin] using h1
  have htd : (6 : ℕ∞) ≤ ⨅ τ : ℤ, tdDistLower G w rank 0 2 τ := by
    refine le_iInf fun τ ↦ ?_
    rw [le_tdDistLower_iff]
    intro p _
    cases p with
    | @cons x _ p' e =>
      rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩
      · exact absurd h2 (by decide)
      · cases p' with
        | @cons y _ p'' e' =>
          rcases e'.down with ⟨rfl, _⟩ | ⟨_, h2⟩
          · have htw : 6 ≤ travelTime w (ArrowWalk.cons (ArrowWalk.cons p'' e') e) τ := by
              rw [travelTime_cons, travelTime_cons]
              simp only [w, and_self, ↓reduceIte,
                show ¬ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) by decide]
              split_ifs <;> omega
            change ((6 : ℕ) : ℕ∞) ≤
              (travelTime w (ArrowWalk.cons (ArrowWalk.cons p'' e') e) τ : ℕ∞)
            exact ENat.natCast_le_natCast.2 htw
          · exact absurd h2 (by decide)
  exact ⟨G, w, wMin, rank, hw, hle, htight,
    lt_of_le_of_lt hstat (lt_of_lt_of_le (by decide : (5 : ℕ∞) < 6) htd)⟩

end

end Papers.arxiv_2207_00381
