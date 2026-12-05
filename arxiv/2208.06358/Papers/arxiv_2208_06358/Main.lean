module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Subdivisions with
   congruence constraints in digraphs of large chromatic number", arXiv:2208.06358,
   https://arxiv.org/abs/2208.06358, DOI: https://doi.org/10.1002/jgt.23020. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06358.LayeringLemmas
public import PaperLib.Combinatorics.Digraph.Subdivision

/-!
# Congruence-Constrained Subdivisions in Digraphs of Large Dichromatic Number (`arXiv:2208.06358`)

Formalizes the main theorems and corollaries of Raphael Steiner,
*"Subdivisions with congruence constraints in digraphs of large chromatic number"*
(`arXiv:2208.06358`, `main.tex`, lines 87–119 and 169–177):

- `thm_main`, `thm_main_echromaticNumber`: every loopless finite digraph `F`
  with arc congruence parameters `(r, q)` (`2 ≤ q e`) has a threshold `N` such that every loopless
  digraph `D` with `N ≤ D.chromaticNumber` (or `(N : ℕ∞) ≤ D.echromaticNumber`) contains a
  congruence subdivision of `F`.
- `thm_aboulker`, `thm_aboulker_echromaticNumber`: subdivision containment
  of `F` in digraphs of sufficiently large dichromatic number (special case of `thm_main`).
- `thm_thomassen`, `thm_thomassen_toNat`: Thomassen's congruence
  topological-minor theorem for undirected graphs, proved via `F.exists_isOrientationOf` and
  `thm_main_echromaticNumber` applied to `G.toDigraph`.
- `cor_linear_directedCycle_mod`, `cor_linear_directedCycle_mod_echromaticNumber`
  (`main.tex:118-119`): explicit constant `C = 82` such that `C * q < D.chromaticNumber` forces
  a directed cycle of length `≡ r [ZMOD q]`.
- Non-vacuity and joint-satisfiability witnesses: threshold realizability for every `N : ℕ` on
  `(⊤ : SimpleGraph (Fin N)).toDigraph` and `⊤ : SimpleGraph (Fin N)`, plus concrete witnesses.
-/

public section

namespace Papers.arxiv_2208_06358

open Function

section Helpers
universe u v
variable {V : Type*}

private def induceInduceIso (D : Digraph V) (S : Set V) (T : Set S) :
    ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩,
    (Subtype.ext y.2.choose_spec.2 :
      y.2.choose = ⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩) ▸ y.2.choose_spec.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Digraph.induce_adj.trans (Digraph.induce_adj.trans Digraph.induce_adj).symm

private lemma isPath_comp_of_disjoint {D : Digraph V} {s t w : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} {q : TauCeti.ArrowWalk D.AdjHom t w} (hp : p.IsPath)
    (hq : q.IsPath) (hdisj : List.Disjoint p.vertices.dropLast q.vertices) :
    (p.comp q).IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_comp, List.nodup_append]
  exact ⟨((TauCeti.ArrowWalk.isPath_def _).mp hp).sublist (List.dropLast_sublist _),
    (TauCeti.ArrowWalk.isPath_def _).mp hq, List.disjoint_iff_ne.mp hdisj⟩

private lemma exists_mem_Icc_add_modEq (a k : ℕ) (hk : 1 ≤ k) (m r₀ : ℤ) :
    ∃ ℓ ∈ Set.Icc a (a + (k - 1)), m + (ℓ : ℤ) ≡ r₀ [ZMOD (k : ℤ)] := by
  let d : ℕ := ((r₀ - m - (a : ℤ)) % (k : ℤ)).toNat
  have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hnonneg : 0 ≤ (r₀ - m - (a : ℤ)) % (k : ℤ) := Int.emod_nonneg _ hk_pos.ne'
  have hlt : (r₀ - m - (a : ℤ)) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hk_pos
  have hd_coe : (d : ℤ) = (r₀ - m - (a : ℤ)) % (k : ℤ) := Int.toNat_of_nonneg hnonneg
  have hd_le : d ≤ k - 1 := by
    have : (d : ℤ) < (k : ℤ) := hd_coe ▸ hlt
    omega
  refine ⟨a + d, ⟨Nat.le_add_right a d, Nat.add_le_add_left hd_le a⟩, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨(r₀ - m - (a : ℤ)) / (k : ℤ), ?_⟩
  have hdiv := Int.mul_ediv_add_emod (r₀ - m - (a : ℤ)) (k : ℤ)
  push_cast
  linarith [hd_coe, hdiv]

private lemma thm_main_step {W : Type u} {F' F : Digraph W} (hF : F.IsLoopless)
    {u₀ v₀ : W} (hle : F' ≤ F)
    (hcov : ∀ ⦃u v : W⦄, F.Adj u v → F'.Adj u v ∨ (u = u₀ ∧ v = v₀)) (hf : F.Adj u₀ v₀)
    {r q : F.arcSet → ℤ} (hqf : 2 ≤ q ⟨(u₀, v₀), hf⟩) {N' : ℕ}
    (ih : ∀ {V : Type v} [Finite V] (D' : Digraph V), D'.IsLoopless → N' ≤ D'.chromaticNumber →
      F'.HasCongruenceSubdivision D'
        (fun e ↦ r ⟨e.1, hle e.2⟩) (fun e ↦ q ⟨e.1, hle e.2⟩)) :
    ∀ {V : Type v} [Finite V] (D : Digraph V), D.IsLoopless →
      8 * N' + 4 * ((q ⟨(u₀, v₀), hf⟩).toNat - 1) ≤ D.chromaticNumber →
      F.HasCongruenceSubdivision D r q := by
  intro V _ D hD hD_ge
  let q_f : ℕ := (q ⟨(u₀, v₀), hf⟩).toNat
  have hq_coe : (q_f : ℤ) = q ⟨(u₀, v₀), hf⟩ := Int.toNat_of_nonneg (by omega)
  have hq_ge2 : 2 ≤ q_f := by omega
  have hD_ge4 : 4 ≤ D.chromaticNumber := by
    change 8 * N' + 4 * (q_f - 1) ≤ D.chromaticNumber at hD_ge
    omega
  have hV_ne : Nonempty V := by
    by_contra hemp
    have : IsEmpty V := not_nonempty_iff.mp hemp
    have h0 := Digraph.chromaticNumber_of_isEmpty D
    omega
  obtain ⟨X, x₀, hx₀X, hX_sc, hX_chi, hX_conn⟩ := cor_connect hD
  let x₀' : X := ⟨x₀, hx₀X⟩
  have hX_nat : 4 * N' + 2 * (q_f - 1) ≤ (D.induce X).chromaticNumber := by
    change 8 * N' + 4 * (q_f - 1) ≤ D.chromaticNumber at hD_ge
    omega
  obtain ⟨Y', a, hY'_real, hY'_paths⟩ :=
    lemma_outparity (hD.induce X) hX_sc x₀' hq_ge2 (by omega)
  let Y : Set V := Subtype.val '' Y'
  have hYX : Y ⊆ X := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  let φY : ((D.induce X).induce Y').Iso (D.induce Y) := induceInduceIso D X Y'
  have hY_nat : N' ≤ (D.induce Y).chromaticNumber := by
    rw [← φY.chromaticNumber_eq]
    have hX_real :
        4 * (N' : ℝ) + 2 * ((q_f - 1 : ℕ) : ℝ) ≤ ((D.induce X).chromaticNumber : ℝ) := by
      exact_mod_cast hX_nat
    have hN'_real : (N' : ℝ) ≤ (((D.induce X).induce Y').chromaticNumber : ℝ) := by linarith
    exact Nat.cast_le.mp hN'_real
  obtain ⟨b, hb⟩ :=
    (Digraph.hasCongruenceSubdivision_iff _ _ _ _).mp (ih (D.induce Y) (hD.induce Y) hY_nat)
  let y₁ : Y := b u₀
  let y₂ : Y := b v₀
  have hy₁₂ : y₁.1 ≠ y₂.1 := fun h ↦ hF.ne_of_adj hf (hb.injective (Subtype.ext h))
  obtain ⟨P₁, hP₁_path, hP₁_avoid⟩ := hX_conn y₁.1 (hYX y₁.2)
  obtain ⟨ℓ, hℓ, hmod_sum⟩ :=
    exists_mem_Icc_add_modEq a q_f (by omega) P₁.length (r ⟨(u₀, v₀), hf⟩)
  obtain ⟨y₂_X, hy₂_Y', hy₂_eq⟩ := y₂.2
  obtain ⟨Q', hQ'_path, hQ'_len, hQ'_avoid⟩ := hY'_paths y₂_X hy₂_Y' ℓ hℓ
  have hQ_aux : ∀ (z : V), y₂_X.1 = z →
      ∃ Q : TauCeti.ArrowWalk D.AdjHom x₀ z, Q.IsPath ∧ Q.length = ℓ ∧
        (∀ w ∈ Q.vertices, w ∈ X) ∧ (∀ w ∈ Q.vertices, w ∈ Y → w = z) := by
    intro z hz
    subst hz
    let ιX : (D.induce X).Hom D := ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩
    let Q : TauCeti.ArrowWalk D.AdjHom x₀ y₂_X.1 := ιX.mapArrowWalk Q'
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · rw [TauCeti.ArrowWalk.isPath_def, Digraph.Hom.vertices_mapArrowWalk]
      exact ((TauCeti.ArrowWalk.isPath_def _).mp hQ'_path).map Subtype.val_injective
    · rw [Digraph.Hom.length_mapArrowWalk, hQ'_len]
    · intro w hw
      rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map] at hw
      obtain ⟨t, _, rfl⟩ := hw
      exact t.2
    · intro w hw hwY
      rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      obtain ⟨t', ht', htt'⟩ := hwY
      exact congrArg Subtype.val (hQ'_avoid t ht ((Subtype.ext htt') ▸ ht'))
  obtain ⟨Q, hQ_path, hQ_len, hQ_in_X, hQ_avoid_Y⟩ := hQ_aux y₂.1 hy₂_eq
  have hP₁_drop : ∀ w ∈ P₁.vertices.dropLast, w ∈ P₁.vertices ∧ w ≠ x₀ := fun w hw ↦ by
    have hc : P₁.vertices.dropLast ++ [x₀] = P₁.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ _ _ P₁
    have hnd : (P₁.vertices.dropLast ++ [x₀]).Nodup := by
      rw [hc]; exact (TauCeti.ArrowWalk.isPath_def _).mp hP₁_path
    exact ⟨by rw [← hc]; exact List.mem_append_left _ hw, fun hwx ↦
      (List.nodup_append.mp hnd).2.2 w hw x₀ (List.mem_singleton_self x₀) hwx⟩
  have hdisj : List.Disjoint P₁.vertices.dropLast Q.vertices := fun w hw1 hw2 ↦ by
    obtain ⟨hwP₁, hwx₀⟩ := hP₁_drop w hw1
    have hwy₁ : w = y₁.1 := (hP₁_avoid w hwP₁ (hQ_in_X w hw2)).resolve_right hwx₀
    have hwy₂ : w = y₂.1 := hQ_avoid_Y w hw2 (hwy₁ ▸ y₁.2)
    exact hy₁₂ (hwy₁.symm.trans hwy₂)
  let P₀ : TauCeti.ArrowWalk D.AdjHom y₁.1 y₂.1 := P₁.comp Q
  have hP₀_path : P₀.IsPath := isPath_comp_of_disjoint hP₁_path hQ_path hdisj
  have hP₀_pos : 0 < P₀.length := by
    by_contra h0
    have hlen0 : P₀.length = 0 := by omega
    exact hy₁₂ (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ y₁.1 y₂.1 P₀ hlen0)
  have hP₀_avoid : ∀ z ∈ P₀.vertices, z ∈ Y → z = y₁.1 ∨ z = y₂.1 := fun z hz hzY ↦ by
    dsimp [P₀] at hz
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · obtain ⟨hzP₁, hzx₀⟩ := hP₁_drop z hz1
      exact .inl ((hP₁_avoid z hzP₁ (hYX hzY)).resolve_right hzx₀)
    · exact .inr (hQ_avoid_Y z hz2 hzY)
  have hP₀_mod : (P₀.length : ℤ) ≡ r ⟨(u₀, v₀), hf⟩ [ZMOD q ⟨(u₀, v₀), hf⟩] := by
    have hlen : P₀.length = P₁.length + Q.length :=
      @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ P₁ _ Q
    rw [hlen, hQ_len, ← hq_coe]
    simpa [Nat.cast_add] using hmod_sum
  exact (Digraph.hasCongruenceSubdivision_iff _ _ _ _).mpr ⟨Subtype.val ∘ b,
    hb.insert_arc_of_induce hle hcov hf P₀ hP₀_path hP₀_pos hP₀_avoid hP₀_mod⟩

private lemma thm_main_aux :
    ∀ (m : ℕ) {W : Type u} [Fintype W] {F : Digraph W}, F.IsLoopless → F.arcCount ≤ m →
      ∀ (r q : F.arcSet → ℤ), (∀ e, 2 ≤ q e) →
      ∃ N : ℕ, ∀ {V : Type v} [Finite V] (D : Digraph V),
        D.IsLoopless → N ≤ D.chromaticNumber → F.HasCongruenceSubdivision D r q
  | 0, W, _, F, hF, hcnt, r, q, _ => by
    have h0 : F.arcCount = 0 := by omega
    have hbot : F = ⊥ := Digraph.arcCount_eq_zero_iff.mp h0
    refine ⟨Fintype.card W, fun {V} _ D hD hchi ↦ ?_⟩
    cases nonempty_fintype V
    have hle_card : D.chromaticNumber ≤ Fintype.card V := by
      have hac : D.chromaticNumber ≤ Nat.card V :=
        (Digraph.chromaticNumber_le_iff_acyclicColorable hD).mpr
          (Digraph.acyclicColorable_of_finite hD)
      rwa [Nat.card_eq_fintype_card] at hac
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (hchi.trans hle_card)
    exact (Digraph.hasCongruenceSubdivision_iff _ _ _ _).mpr ⟨b,
      (Digraph.isCongruenceSubdivisionModel_iff _ _ _ _ _).mpr ⟨b.injective,
        fun _ _ huv ↦ by subst hbot; exact False.elim huv,
        fun _ _ huv ↦ by subst hbot; exact False.elim huv,
        fun _ _ huv ↦ by subst hbot; exact False.elim huv,
        fun _ _ huv ↦ by subst hbot; exact False.elim huv,
        fun _ _ _ _ h₁ ↦ by subst hbot; exact False.elim h₁,
        fun _ _ huv ↦ by subst hbot; exact False.elim huv⟩⟩
  | m + 1, W, _, F, hF, hcnt, r, q, hq => by
    by_cases hle : F.arcCount ≤ m
    · exact thm_main_aux m hF hle r q hq
    · have hpos : 0 < F.arcCount := by omega
      obtain ⟨u₀, v₀, hf⟩ := Digraph.arcCount_pos_iff.mp hpos
      let F' : Digraph W := ⟨fun u v ↦ F.Adj u v ∧ ¬ (u = u₀ ∧ v = v₀)⟩
      have hF'le : F' ≤ F := fun _ _ h ↦ h.1
      have hcov : ∀ ⦃u v : W⦄, F.Adj u v → F'.Adj u v ∨ (u = u₀ ∧ v = v₀) := fun u v huv ↦ by
        by_cases h : u = u₀ ∧ v = v₀
        · exact .inr h
        · exact .inl ⟨huv, h⟩
      have hF'cnt : F'.arcCount ≤ m := by
        classical
        have hcnt_eq : F'.arcCount = F.arcCount - 1 := by
          rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
          have hmem : (u₀, v₀) ∈ Finset.univ.filter (fun p : W × W ↦ F.Adj p.1 p.2) := by
            simpa using hf
          have herase : Finset.univ.filter (fun p : W × W ↦ F'.Adj p.1 p.2) =
              (Finset.univ.filter (fun p : W × W ↦ F.Adj p.1 p.2)).erase (u₀, v₀) := by
            ext ⟨u, v⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              Prod.mk.injEq, ne_eq, F']
            tauto
          rw [herase, Finset.card_erase_of_mem hmem]
        omega
      obtain ⟨N', hN'⟩ := thm_main_aux m (hF.anti hF'le) hF'cnt
        (fun e ↦ r ⟨e.1, hF'le e.2⟩) (fun e ↦ q ⟨e.1, hF'le e.2⟩) (fun e ↦ hq _)
      refine ⟨8 * N' + 4 * ((q ⟨(u₀, v₀), hf⟩).toNat - 1), ?_⟩
      exact thm_main_step hF hF'le hcov hf (hq ⟨(u₀, v₀), hf⟩) hN'

end Helpers

section MainTheorems
universe u v

/-- **Main congruence subdivision theorem (finite hosts)**: for every finite loopless digraph
`F` and arc congruence assignment `(r, q)` with `2 ≤ q e` for all arcs `e`, there exists
`N : ℕ` such that every finite loopless digraph `D` with `N ≤ D.chromaticNumber` contains a
subdivision of `F` in which each arc `e` is subdivided into a directed path of length congruent
to `r e` modulo `q e`. -/
theorem thm_main {W : Type u} [Finite W] {F : Digraph W} (hF : F.IsLoopless)
    (r q : F.arcSet → ℤ) (hq : ∀ e, 2 ≤ q e) :
    ∃ N : ℕ, ∀ {V : Type v} [Finite V] (D : Digraph V),
      D.IsLoopless → N ≤ D.chromaticNumber → F.HasCongruenceSubdivision D r q := by
  cases nonempty_fintype W
  exact thm_main_aux F.arcCount hF le_rfl r q hq

/-- **Main congruence subdivision theorem (arbitrary hosts via `echromaticNumber`)**: for every
finite loopless digraph `F` and arc congruence assignment `(r, q)` with `2 ≤ q e`, there exists
`N : ℕ` such that every loopless digraph `D` on an arbitrary vertex type with
`(N : ℕ∞) ≤ D.echromaticNumber` contains a congruence subdivision of `F`. -/
theorem thm_main_echromaticNumber {W : Type u} [Finite W] {F : Digraph W} (hF : F.IsLoopless)
    (r q : F.arcSet → ℤ) (hq : ∀ e, 2 ≤ q e) :
    ∃ N : ℕ, ∀ {V : Type v} (D : Digraph V),
      D.IsLoopless → (N : ℕ∞) ≤ D.echromaticNumber → F.HasCongruenceSubdivision D r q := by
  obtain ⟨N, hN⟩ := thm_main.{u, v} hF r q hq
  refine ⟨N, fun {V} D hD hchi ↦ ?_⟩
  obtain ⟨S, hS⟩ := hD.le_echromaticNumber_iff_exists_finset_chromaticNumber.mp hchi
  exact (hN (D.induce (S : Set V)) (hD.induce (S : Set V)) hS).of_induce

/-- **Directed subdivision theorem (finite hosts)**: every finite loopless digraph `F` has a
threshold `N : ℕ` such that every finite loopless digraph `D` with `N ≤ D.chromaticNumber`
contains a directed subdivision of `F`. -/
theorem thm_aboulker {W : Type u} [Finite W] {F : Digraph W} (hF : F.IsLoopless) :
    ∃ N : ℕ, ∀ {V : Type v} [Finite V] (D : Digraph V),
      D.IsLoopless → N ≤ D.chromaticNumber → F.ContainsSubdivision D := by
  obtain ⟨N, hN⟩ := thm_main.{u, v} hF (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ le_rfl)
  exact ⟨N, fun {V} _ D hD hchi ↦ (hN D hD hchi).containsSubdivision⟩

/-- **Directed subdivision theorem (arbitrary hosts via `echromaticNumber`)**: every finite
loopless digraph `F` has a threshold `N : ℕ` such that every loopless digraph `D` on an
arbitrary vertex type with `(N : ℕ∞) ≤ D.echromaticNumber` contains a directed subdivision of
`F`. -/
theorem thm_aboulker_echromaticNumber {W : Type u} [Finite W] {F : Digraph W} (hF : F.IsLoopless) :
    ∃ N : ℕ, ∀ {V : Type v} (D : Digraph V),
      D.IsLoopless → (N : ℕ∞) ≤ D.echromaticNumber → F.ContainsSubdivision D := by
  obtain ⟨N, hN⟩ :=
    thm_main_echromaticNumber.{u, v} hF (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ le_rfl)
  exact ⟨N, fun {V} D hD hchi ↦ (hN D hD hchi).containsSubdivision⟩

/-- **Congruence topological minor theorem (arbitrary undirected hosts)**: for every finite
simple graph `F` and edge congruence assignment `(r, q)` with `2 ≤ q e`, there exists `N : ℕ`
such that every simple graph `G` with `(N : ℕ∞) ≤ G.chromaticNumber` contains `F` as a
congruence topological minor with parameters `(r, q)`. -/
theorem thm_thomassen {W : Type u} [Finite W] (F : SimpleGraph W)
    (r q : F.edgeSet → ℤ) (hq : ∀ e, 2 ≤ q e) :
    ∃ N : ℕ, ∀ {V : Type v} (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber → F.HasCongruenceTopologicalMinor G r q := by
  obtain ⟨F_dir, hF_dir⟩ := F.exists_isOrientationOf
  let r' : F_dir.arcSet → ℤ :=
    fun e ↦ r ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hF_dir.adj_of_adj e.2)⟩
  let q' : F_dir.arcSet → ℤ :=
    fun e ↦ q ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hF_dir.adj_of_adj e.2)⟩
  obtain ⟨N, hN⟩ := thm_main_echromaticNumber.{u, v} hF_dir.isLoopless r' q' (fun e ↦ hq _)
  refine ⟨N, fun {V} G hG ↦ ?_⟩
  have hD : (N : ℕ∞) ≤ G.toDigraph.echromaticNumber := by
    rwa [SimpleGraph.toDigraph_echromaticNumber]
  exact hF_dir.simpleGraph_hasCongruenceTopologicalMinor
    (hN G.toDigraph (SimpleGraph.isLoopless_toDigraph G) hD)

/-- **Congruence topological minor theorem (finite undirected hosts via `.toNat`)**: finite-host
`ℕ`-valued chromatic-number formulation for simple graphs. -/
theorem thm_thomassen_toNat {W : Type u} [Finite W] (F : SimpleGraph W)
    (r q : F.edgeSet → ℤ) (hq : ∀ e, 2 ≤ q e) :
    ∃ N : ℕ, ∀ {V : Type v} [Finite V] (G : SimpleGraph V),
      N ≤ G.chromaticNumber.toNat → F.HasCongruenceTopologicalMinor G r q := by
  obtain ⟨F_dir, hF_dir⟩ := F.exists_isOrientationOf
  let r' : F_dir.arcSet → ℤ :=
    fun e ↦ r ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hF_dir.adj_of_adj e.2)⟩
  let q' : F_dir.arcSet → ℤ :=
    fun e ↦ q ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hF_dir.adj_of_adj e.2)⟩
  obtain ⟨N, hN⟩ := thm_main.{u, v} hF_dir.isLoopless r' q' (fun e ↦ hq _)
  refine ⟨N, fun {V} _ G hG ↦ ?_⟩
  have hD : N ≤ G.toDigraph.chromaticNumber := by
    rwa [SimpleGraph.toDigraph_chromaticNumber]
  exact hF_dir.simpleGraph_hasCongruenceTopologicalMinor
    (hN G.toDigraph (SimpleGraph.isLoopless_toDigraph G) hD)

/-- **Linear bound for directed cycles modulo `q` (finite hosts)**: there exists an explicit
constant `C = 82` (`0 < C`) such that for every `q ≥ 1`, integer `r`, and finite loopless
digraph `D` with `C * q < D.chromaticNumber`, `D` contains a directed cycle of length congruent
to `r` modulo `q`. -/
theorem cor_linear_directedCycle_mod :
    ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (r : ℤ) {V : Type v} [Finite V] (D : Digraph V),
      D.IsLoopless → C * q < D.chromaticNumber →
      ∃ C_dir : List V, D.IsDirectedCycle C_dir ∧ (C_dir.length : ℤ) ≡ r [ZMOD (q : ℤ)] := by
  refine ⟨82, by omega, fun q hq r {V} _ D hD hchi ↦ ?_⟩
  rcases eq_or_lt_of_le hq with rfl | hq2
  · obtain ⟨C_dir, hC_dir, _⟩ := lemma_cyclelength hD le_rfl (by omega : 2 ≤ D.chromaticNumber)
    exact ⟨C_dir, hC_dir, Int.modEq_one⟩
  · let F₂ : Digraph (Fin 2) := Digraph.directedCycle 2
    let F₁ : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let F₀ : Digraph (Fin 2) := ⊥
    have hF₂ : F₂.IsLoopless := Digraph.isLoopless_directedCycle (by omega)
    have h01 : F₀ ≤ F₁ := bot_le
    have h12 : F₁ ≤ F₂ := fun u v ⟨hu, hv⟩ ↦ by
      subst hu hv; exact (Digraph.directedCycle_adj 0 1).mpr (by decide)
    have hcov01 : ∀ ⦃u v : Fin 2⦄, F₁.Adj u v → F₀.Adj u v ∨ (u = 0 ∧ v = 1) :=
      fun _ _ h ↦ .inr h
    have hcov12 : ∀ ⦃u v : Fin 2⦄, F₂.Adj u v → F₁.Adj u v ∨ (u = 1 ∧ v = 0) := fun u v h ↦ by
      rw [Digraph.directedCycle_adj] at h
      fin_cases u <;> fin_cases v <;> simp_all [F₁]
    have hf01 : F₁.Adj 0 1 := ⟨rfl, rfl⟩
    have hf10 : F₂.Adj 1 0 := (Digraph.directedCycle_adj 1 0).mpr (by decide)
    let r₂ : F₂.arcSet → ℤ := fun e ↦ if e.1 = (0, 1) then 0 else r
    let q₂ : F₂.arcSet → ℤ := fun _ ↦ (q : ℤ)
    have hq₂ : ∀ e, 2 ≤ q₂ e := fun _ ↦ by
      dsimp [q₂]
      exact_mod_cast (by omega : 2 ≤ q)
    have hbase : ∀ {V' : Type v} [Finite V'] (D' : Digraph V'),
        D'.IsLoopless → 2 ≤ D'.chromaticNumber →
        F₀.HasCongruenceSubdivision D'
          (fun e ↦ r₂ ⟨e.1, (h01.trans h12) e.2⟩) (fun e ↦ q₂ ⟨e.1, (h01.trans h12) e.2⟩) := by
      intro V' _ D' hD' hchi'
      cases nonempty_fintype V'
      have hle_card : D'.chromaticNumber ≤ Fintype.card V' := by
        have hac : D'.chromaticNumber ≤ Nat.card V' :=
          (Digraph.chromaticNumber_le_iff_acyclicColorable hD').mpr
            (Digraph.acyclicColorable_of_finite hD')
        rwa [Nat.card_eq_fintype_card] at hac
      have hcard : Fintype.card (Fin 2) ≤ Fintype.card V' := by simpa using hchi'.trans hle_card
      obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hcard
      exact (Digraph.hasCongruenceSubdivision_iff _ _ _ _).mpr ⟨b,
        (Digraph.isCongruenceSubdivisionModel_iff _ _ _ _ _).mpr ⟨b.injective,
          fun _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h,
          fun _ _ h ↦ False.elim h, fun _ _ _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩⟩
    have hstep1 : ∀ {V' : Type v} [Finite V'] (D' : Digraph V'), D'.IsLoopless →
        8 * 2 + 4 * ((q₂ ⟨(0, 1), h12 hf01⟩).toNat - 1) ≤ D'.chromaticNumber →
        F₁.HasCongruenceSubdivision D'
          (fun e ↦ r₂ ⟨e.1, h12 e.2⟩) (fun e ↦ q₂ ⟨e.1, h12 e.2⟩) :=
      thm_main_step.{0, v} (hF₂.anti h12) h01 hcov01 hf01
        (r := fun e ↦ r₂ ⟨e.1, h12 e.2⟩) (q := fun e ↦ q₂ ⟨e.1, h12 e.2⟩)
        (hq₂ ⟨(0, 1), h12 hf01⟩) hbase
    have hbound : 8 * (8 * 2 + 4 * ((q₂ ⟨(0, 1), h12 hf01⟩).toNat - 1)) +
        4 * ((q₂ ⟨(1, 0), hf10⟩).toNat - 1) ≤ D.chromaticNumber := by
      change 8 * (8 * 2 + 4 * ((q : ℤ).toNat - 1)) + 4 * ((q : ℤ).toNat - 1) ≤ D.chromaticNumber
      omega
    obtain ⟨b, hb⟩ := (Digraph.hasCongruenceSubdivision_iff _ _ _ _).mp
      (thm_main_step.{0, v} hF₂ h12 hcov12 hf10 (hq₂ ⟨(1, 0), hf10⟩) hstep1 D hD hbound)
    obtain ⟨_, P, hpath, hpos, _, hdisj, hmod⟩ :=
      (Digraph.isCongruenceSubdivisionModel_iff _ _ _ _ _).mp hb
    have hadj01 : F₂.Adj 0 1 := h12 hf01
    let P₀₁ := P hadj01
    let P₁₀ := P hf10
    have hP₀₁_pos : 0 < P₀₁.length := hpos hadj01
    let W : TauCeti.ArrowWalk D.AdjHom (b 0) (b 0) := P₀₁.comp P₁₀
    have hW_len : W.length = P₀₁.length + P₁₀.length :=
      @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ P₀₁ _ P₁₀
    have hP₀₁_vlen : P₀₁.vertices.length = P₀₁.length + 1 := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
        TauCeti.ArrowWalk.length_arrows]
    have hdrop_ne : P₀₁.vertices.dropLast ≠ [] := by
      intro hnil
      have h0 : P₀₁.vertices.dropLast.length = 0 := by simp [hnil]
      rw [List.length_dropLast, hP₀₁_vlen] at h0
      omega
    have hW_cycle : W.IsCycle := by
      rw [TauCeti.ArrowWalk.isCycle_def]
      refine ⟨hW_len ▸ Nat.add_pos_left hP₀₁_pos P₁₀.length, ?_⟩
      dsimp [W]
      rw [TauCeti.ArrowWalk.vertices_comp, List.tail_append_of_ne_nil hdrop_ne, List.nodup_append]
      have hP₀₁_nd : P₀₁.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def _).mp (hpath hadj01)
      have hP₁₀_nd : P₁₀.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def _).mp (hpath hf10)
      refine ⟨hP₀₁_nd.sublist ((List.tail_sublist _).trans (List.dropLast_sublist _)),
        hP₁₀_nd, ?_⟩
      rintro z hz₁ z' hz₂ rfl
      have hz_drop : z ∈ P₀₁.vertices.dropLast := List.mem_of_mem_tail hz₁
      have hz_P₀₁ : z ∈ P₀₁.vertices := List.dropLast_subset _ hz_drop
      have hz_tail : z ∈ P₀₁.vertices.tail := by
        rw [List.tail_dropLast] at hz₁
        exact List.dropLast_subset _ hz₁
      have hzb₀ : z ≠ b 0 := by
        have hcons : P₀₁.vertices = b 0 :: P₀₁.vertices.tail := by
          rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
          rfl
        have hb₀_not : b 0 ∉ P₀₁.vertices.tail := (List.nodup_cons.mp (hcons ▸ hP₀₁_nd)).1
        intro heq; exact hb₀_not (heq ▸ hz_tail)
      have hzb₁ : z ≠ b 1 := by
        have hc : P₀₁.vertices.dropLast ++ [b 1] = P₀₁.vertices :=
          @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ _ _ P₀₁
        have hnd : (P₀₁.vertices.dropLast ++ [b 1]).Nodup := by rwa [hc]
        exact (List.nodup_append.mp hnd).2.2 z hz_drop (b 1) (List.mem_singleton_self _)
      obtain ⟨hleft, _⟩ := hdisj hadj01 hf10 (by decide) z hz_P₀₁ hz₂
      exact hleft.elim hzb₀ hzb₁
    obtain ⟨C_dir, hC_dir, hC_len⟩ := Digraph.exists_isDirectedCycle_of_arrowWalk_isCycle hW_cycle
    refine ⟨C_dir, hC_dir, ?_⟩
    have hm₀₁ : (P₀₁.length : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by simpa [r₂, q₂] using hmod hadj01
    have hm₁₀ : (P₁₀.length : ℤ) ≡ r [ZMOD (q : ℤ)] := by simpa [r₂, q₂] using hmod hf10
    have hsum : ((P₀₁.length + P₁₀.length : ℕ) : ℤ) ≡ 0 + r [ZMOD (q : ℤ)] := by
      push_cast; exact hm₀₁.add hm₁₀
    simpa [hC_len, hW_len] using hsum

/-- **Linear bound for directed cycles modulo `q` (arbitrary hosts via `echromaticNumber`)**:
explicit constant `C = 82` (`0 < C`) such that `(C * q : ℕ∞) < D.echromaticNumber` (`1 ≤ q`)
forces a directed cycle of length congruent to `r` modulo `q`. -/
theorem cor_linear_directedCycle_mod_echromaticNumber :
    ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (r : ℤ) {V : Type v} (D : Digraph V),
      D.IsLoopless → ((C * q : ℕ) : ℕ∞) < D.echromaticNumber →
      ∃ C_dir : List V, D.IsDirectedCycle C_dir ∧ (C_dir.length : ℤ) ≡ r [ZMOD (q : ℤ)] := by
  obtain ⟨C, hC_pos, hC⟩ := cor_linear_directedCycle_mod.{v}
  refine ⟨C, hC_pos, fun q hq r {V} D hD hchi ↦ ?_⟩
  have hsucc : ((C * q + 1 : ℕ) : ℕ∞) ≤ D.echromaticNumber := by
    exact Order.add_one_le_of_lt hchi
  obtain ⟨S, hS⟩ := hD.le_echromaticNumber_iff_exists_finset_chromaticNumber.mp hsucc
  obtain ⟨C_dir, hC_dir, hmod⟩ := hC q hq r (D.induce (S : Set V)) (hD.induce (S : Set V))
    (by omega : C * q < (D.induce (S : Set V)).chromaticNumber)
  exact ⟨C_dir.map Subtype.val, hC_dir.map_subtypeVal, by simpa using hmod⟩

end MainTheorems

section NonVacuityWitnesses

/-- Threshold realizability for digraphs: for every `N : ℕ`, `(⊤ : SimpleGraph (Fin N)).toDigraph`
is a finite loopless digraph with dichromatic number at least `N`, showing the hypotheses of
`thm_main`, `thm_aboulker`, and `cor_linear_directedCycle_mod` are jointly satisfiable for every
threshold `N` and modulus `q`. -/
theorem exists_digraph_chromaticNumber_ge (N : ℕ) :
    ∃ D : Digraph (Fin N), D.IsLoopless ∧ N ≤ D.chromaticNumber := by
  refine ⟨(⊤ : SimpleGraph (Fin N)).toDigraph, SimpleGraph.isLoopless_toDigraph _, ?_⟩
  rw [SimpleGraph.toDigraph_chromaticNumber, SimpleGraph.chromaticNumber_top]
  simp

/-- Threshold realizability for simple graphs: for every `N : ℕ`, `⊤ : SimpleGraph (Fin N)` has
chromatic number at least `N`, showing `thm_thomassen` and `thm_thomassen_toNat` are jointly
satisfiable for every threshold `N`. -/
theorem exists_simpleGraph_chromaticNumber_ge (N : ℕ) :
    ∃ G : SimpleGraph (Fin N), (N : ℕ∞) ≤ G.chromaticNumber ∧ N ≤ G.chromaticNumber.toNat := by
  refine ⟨⊤, ?_, ?_⟩ <;> simp [SimpleGraph.chromaticNumber_top]

/-- Concrete small-graph joint-satisfiability witness matching `thm_main`: `directedCycle 2` is
loopless with moduli `fun _ ↦ 2` (`≥ 2`), `directedCycle 3` is loopless, and `directedCycle 2`
admits a congruence subdivision in `directedCycle 3` with lengths `1 [ZMOD 2]` on `(0, 1)` and
`0 [ZMOD 2]` on `(1, 0)`. -/
theorem witness_directedCycle_two_in_three :
    (Digraph.directedCycle 2).IsLoopless ∧ (Digraph.directedCycle 3).IsLoopless ∧
      (∀ _ : (Digraph.directedCycle 2).arcSet, (2 : ℤ) ≤ 2) ∧
      (Digraph.directedCycle 2).HasCongruenceSubdivision (Digraph.directedCycle 3)
        (fun e ↦ if e.1 = (0, 1) then 1 else 0) (fun _ ↦ 2) :=
  ⟨Digraph.isLoopless_directedCycle (by omega), Digraph.isLoopless_directedCycle (by omega),
    fun _ ↦ le_rfl, Digraph.hasCongruenceSubdivision_directedCycle_two_three⟩

/-- Concrete undirected joint-satisfiability witness matching `thm_thomassen`:
`completeGraph (Fin 2)` embeds as a congruence topological minor into `completeGraph (Fin 3)`
(whose chromatic number is `3`) with even-length subdivision paths (`≡ 0 [ZMOD 2]`). -/
theorem witness_completeGraph_fin2_in_fin3 :
    (3 : ℕ∞) ≤ (SimpleGraph.completeGraph (Fin 3)).chromaticNumber ∧
      (SimpleGraph.completeGraph (Fin 2)).HasCongruenceTopologicalMinor
        (SimpleGraph.completeGraph (Fin 3)) (fun _ ↦ 0) (fun _ ↦ 2) := by
  refine ⟨?_, SimpleGraph.hasCongruenceTopologicalMinor_completeGraph_fin2_fin3⟩
  rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.chromaticNumber_top]
  simp

end NonVacuityWitnesses

end Papers.arxiv_2208_06358
