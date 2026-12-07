module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04774.GearGraphAut
public import Papers.arxiv_2205_04774.GraphShuffleProtocol
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Section 4 Examples, Fixed-Point Counterexamples, and Concrete Witnesses

Concrete illustrations and counterexamples for Section 4
(`04_CyclicGroupShuffle.tex`) of `arXiv:2205.04774v2`:

1. Example 4.1: the six-card cyclic group shuffle `⟨(0 1)(2 3 4 5)⟩` (`example4_1_perm`,
   `permAction_example4_1_zero`..`three`, `cyclicGroupShufflePMF_example4_1_pow`).
2. Fixed-point counterexamples for `Q(g)` (`gearQuiver_id_fin2_ne_zpowers`,
   `gearQuiver_swap_fin4_ne_zpowers`) together with non-vacuity and repaired `Q'(g)`
   realization witnesses (`nonempty_sortedCycleDecomp_id_fin2`,
   `nonempty_sortedCycleDecomp_swap_fin4`, `repairedGearQuiver_id_fin2_eq`,
   `repairedGearQuiver_swap_fin4_eq`, `exists_repairedGearQuiver_counterexamples`).
3. Example 4.2: the thirteen-vertex permutation `(0 1 2)(3 4 5 6)(7 8 9 10 11 12)`
   (`example4_2_perm`), explicit cycle decomposition `example4_2_decomp`, exact edge count
   `edgeCount (GearVertex example4_2_decomp) = 31` (`edgeCount_gearQuiver_example4_2`), and
   graph shuffle realizations (`graphShufflePMF_gearQuiver_example4_2`,
   `graphShufflePMF_repairedGearQuiver_example4_2`).
4. Cyclic group pile-scramble shuffle implementation
   (`exists_finiteQuiver_graphProtocol_cyclicGroupShuffle`): every finite cyclic group shuffle is
   realized by the `2n + m`-card graph shuffle protocol on a finite-edge quiver with full
   correctness and stochastic trace independence.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

/-! ### 1. Six-card cyclic group shuffle (Example 4.1) -/

section Example41

/-- Generator `(0 1)(2 3 4 5)` on six cards (1-indexed `(1 2)(3 4 5 6)`). -/
def example4_1_perm : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 1 * c[2, 3, 4, 5]

theorem orderOf_example4_1_perm : orderOf example4_1_perm = 4 := by
  have hdvd : orderOf example4_1_perm ∣ 4 := orderOf_dvd_of_pow_eq_one (by decide)
  have hpos : 0 < orderOf example4_1_perm :=
    orderOf_pos_iff.mpr (isOfFinOrder_of_finite example4_1_perm)
  have h1 : example4_1_perm ^ 1 ≠ 1 := by decide
  have h2 : example4_1_perm ^ 2 ≠ 1 := by decide
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by nlinarith
  have hq_le : q ≤ 4 := by nlinarith
  interval_cases q
  · omega
  · exfalso; apply h2; have : orderOf example4_1_perm = 2 := by omega
    rw [← this]; exact pow_orderOf_eq_one _
  · omega
  · exfalso; apply h1; have : orderOf example4_1_perm = 1 := by omega
    rw [← this]; exact pow_orderOf_eq_one _

theorem card_zpowers_example4_1_perm :
    Nat.card (Subgroup.zpowers example4_1_perm) = 4 := by
  rw [Nat.card_zpowers, orderOf_example4_1_perm]

/-- Initial ordered deck `(1, 2, 3, 4, 5, 6)` on six positions. -/
def example4_1_deck : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]

theorem permAction_example4_1_zero :
    permAction (example4_1_perm ^ 0) example4_1_deck = ![1, 2, 3, 4, 5, 6] := by
  ext i; fin_cases i <;> rfl

theorem permAction_example4_1_one :
    permAction (example4_1_perm ^ 1) example4_1_deck = ![2, 1, 6, 3, 4, 5] := by
  ext i; fin_cases i <;> rfl

theorem permAction_example4_1_two :
    permAction (example4_1_perm ^ 2) example4_1_deck = ![1, 2, 5, 6, 3, 4] := by
  ext i; fin_cases i <;> rfl

theorem permAction_example4_1_three :
    permAction (example4_1_perm ^ 3) example4_1_deck = ![2, 1, 4, 5, 6, 3] := by
  ext i; fin_cases i <;> rfl

theorem cyclicGroupShufflePMF_example4_1_pow (k : ℕ) :
    cyclicGroupShufflePMF example4_1_perm (example4_1_perm ^ k) = (4 : ℝ≥0∞)⁻¹ := by
  have hmem : example4_1_perm ^ k ∈ Subgroup.zpowers example4_1_perm :=
    ⟨(k : ℤ), zpow_natCast example4_1_perm k⟩
  rw [cyclicGroupShufflePMF_def, uniformSubgroupPMF_apply_of_mem hmem, card_zpowers_example4_1_perm]
  norm_num

end Example41

/-! ### 2. Fixed-point counterexamples and repaired `Q'(g)` witnesses -/

section FixedPointCounterexamples

private theorem gearEdge_same_cyc' {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) (h : GearEdge d u w) (hc : cyc d u = cyc d w) :
    (pos d u + 1) % cycLen d u = pos d w := by
  rcases h with ⟨_, hp⟩ | ⟨hlt, _, _⟩
  · exact hp
  · exact absurd hc (ne_of_lt hlt)

/-- Counterexample with two fixed points: for `id ∈ Equiv.Perm (Fin 2)`, `Aut₀(Q(id))` has order
`2` while `⟨id⟩` has order `1`. -/
theorem gearQuiver_id_fin2_ne_zpowers (d : SortedCycleDecomp (1 : Equiv.Perm (Fin 2))) :
    QuiverAut₀ (GearVertex d) ≠ Subgroup.zpowers (1 : Equiv.Perm (Fin 2)) ∧
      graphShufflePMF (GearVertex d) ≠ cyclicGroupShufflePMF (1 : Equiv.Perm (Fin 2)) ∧
      Nat.card (QuiverAut₀ (GearVertex d)) = 2 ∧
      Nat.card (Subgroup.zpowers (1 : Equiv.Perm (Fin 2))) = 1 := by
  have hfix : ¬ (Finset.univ.filter fun v : Fin 2 ↦ (1 : Equiv.Perm (Fin 2)) v = v).card ≤ 1 := by
    decide
  have hne₁ : QuiverAut₀ (GearVertex d) ≠ Subgroup.zpowers (1 : Equiv.Perm (Fin 2)) :=
    fun h ↦ hfix ((quiverAut₀_gearQuiver_eq_zpowers_iff d).mp h)
  have hne₂ : graphShufflePMF (GearVertex d) ≠ cyclicGroupShufflePMF (1 : Equiv.Perm (Fin 2)) :=
    fun h ↦ hfix ((graphShufflePMF_gearQuiver_eq_iff d).mp h)
  have hcard_z : Nat.card (Subgroup.zpowers (1 : Equiv.Perm (Fin 2))) = 1 := by
    rw [Nat.card_zpowers, orderOf_one]
  have htop : QuiverAut₀ (GearVertex d) = ⊤ := by
    rw [eq_top_iff]
    rintro (φ : Equiv.Perm (GearVertex d)) _
    rw [mem_quiverAut₀_gearVertex_iff]
    intro u w
    have h1 : ∀ x : Fin 2, cycLen d x = 1 := fun x ↦ (fixed_iff_cycLen_eq_one d x).mp rfl
    rw [gearEdge_out_of_cycLen_one d (h1 u) w, gearEdge_out_of_cycLen_one d (h1 (φ u)) (φ w)]
    exact φ.injective.eq_iff.symm
  have hcard_aut : Nat.card (QuiverAut₀ (GearVertex d)) = 2 := by
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm]
    have hvc : Fintype.card (GearVertex d) = 2 := Fintype.card_fin 2
    rw [hvc]
    decide
  exact ⟨hne₁, hne₂, hcard_aut, hcard_z⟩

private theorem orderOf_swap_fin4 : orderOf (Equiv.swap (0 : Fin 4) 1) = 2 := by
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by decide)
  have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  have hne1 : orderOf g ≠ 1 := fun h ↦ by
    have hp1 : g ^ 1 = 1 := h ▸ pow_orderOf_eq_one g
    revert hp1; decide
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by nlinarith
  have hq_le : q ≤ 2 := by nlinarith
  interval_cases q
  · nlinarith
  · exfalso; apply hne1; nlinarith

/-- Counterexample with two fixed points and a 2-cycle: for `(0 1) ∈ Equiv.Perm (Fin 4)`,
`Aut₀(Q((0 1)))` has order `4` while `⟨(0 1)⟩` has order `2`. -/
theorem gearQuiver_swap_fin4_ne_zpowers (d : SortedCycleDecomp (Equiv.swap (0 : Fin 4) 1)) :
    QuiverAut₀ (GearVertex d) ≠ Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1) ∧
      graphShufflePMF (GearVertex d) ≠ cyclicGroupShufflePMF (Equiv.swap (0 : Fin 4) 1) ∧
      Nat.card (QuiverAut₀ (GearVertex d)) = 4 ∧
      Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) = 2 := by
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hfix : ¬ (Finset.univ.filter fun v : Fin 4 ↦ g v = v).card ≤ 1 := by decide
  have hne₁ : QuiverAut₀ (GearVertex d) ≠ Subgroup.zpowers g :=
    fun h ↦ hfix ((quiverAut₀_gearQuiver_eq_zpowers_iff d).mp h)
  have hne₂ : graphShufflePMF (GearVertex d) ≠ cyclicGroupShufflePMF g :=
    fun h ↦ hfix ((graphShufflePMF_gearQuiver_eq_iff d).mp h)
  have hcard_z : Nat.card (Subgroup.zpowers g) = 2 := by
    rw [Nat.card_zpowers, orderOf_swap_fin4]
  have hlen : ∀ {φ : Equiv.Perm (GearVertex d)},
      φ ∈ QuiverAut₀ (GearVertex d) → ∀ v : Fin 4, cycLen d (φ v) = cycLen d v := by
    intro φ hφ v
    exact cycLen_aut_eq_of_edge d (fun _ _ h ↦ h) (fun _ _ h ↦ gearEdge_cyc_le d h)
      (gearEdge_same_cyc' d) φ ((mem_quiverAut₀_gearVertex_iff d φ).mp hφ) v
  have hlen0 : cycLen d 0 = 2 := by
    have hnot1 : cycLen d 0 ≠ 1 := by
      intro h
      have h0 := (fixed_iff_cycLen_eq_one d 0).mpr h
      revert h0; decide
    have hdvd : cycLen d 0 ∣ 2 := by
      let φ : Equiv.Perm (GearVertex d) := permToGear d g
      have hφ : φ ∈ QuiverAut₀ (GearVertex d) :=
        zpowers_le_quiverAut₀_gearQuiver d (Subgroup.mem_zpowers g)
      have hnot_fix : g 0 ≠ 0 := by decide
      have h01 : g 0 = 1 := by decide
      have hc0 : cyc d 0 = cyc d 1 :=
        (cyc_g d 0).symm.trans (congrArg (cyc d) h01)
      have hp0 : pos d 0 ≠ pos d 1 := fun hp ↦ hnot_fix (by
        rw [h01]; exact eq_of_cyc_pos d hc0.symm hp.symm)
      have hle2 : cycLen d 0 ≤ 2 := by
        have hcard : (Finset.univ.filter fun w : Fin 4 ↦ cyc d w = cyc d 0).card ≤ 2 := by
          have hsub : (Finset.univ.filter fun w : Fin 4 ↦ cyc d w = cyc d 0) ⊆ {0, 1} := by
            intro w hw
            rw [Finset.mem_filter] at hw
            fin_cases w
            · simp
            · simp
            · exfalso
              have h2 : cycLen d 2 = 1 := (fixed_iff_cycLen_eq_one d 2).mp (by decide)
              have h02 : cycLen d 0 = cycLen d 2 := congrArg d.len hw.2.symm
              omega
            · exfalso
              have h3 : cycLen d 3 = 1 := (fixed_iff_cycLen_eq_one d 3).mp (by decide)
              have h03 : cycLen d 0 = cycLen d 3 := congrArg d.len hw.2.symm
              omega
          calc (Finset.univ.filter fun w : Fin 4 ↦ cyc d w = cyc d 0).card
              ≤ ({0, 1} : Finset (Fin 4)).card := Finset.card_le_card hsub
            _ ≤ 2 := by decide
        have hbij : cycLen d 0 ≤
            (Finset.univ.filter fun w : Fin 4 ↦ cyc d w = cyc d 0).card := by
          have hfun : ∀ i : Fin (cycLen d 0),
              d.coord.symm ⟨cyc d 0, i⟩ ∈
                Finset.univ.filter fun w : Fin 4 ↦ cyc d w = cyc d 0 := by
            intro i
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [cyc_def, d.coord.apply_symm_apply]
          have hinj : Function.Injective fun i : Fin (cycLen d 0) ↦
              d.coord.symm ⟨cyc d 0, i⟩ := by
            intro i j hij
            have := d.coord.symm.injective hij
            exact eq_of_heq (Sigma.mk.inj this).2
          calc cycLen d 0 = Fintype.card (Fin (cycLen d 0)) := (Fintype.card_fin _).symm
            _ ≤ (Finset.univ.filter fun w : Fin 4 ↦ cyc d w = cyc d 0).card :=
                Finset.card_le_card_of_injOn _ (fun i _ ↦ hfun i) (fun i _ j _ h ↦ hinj h)
        omega
      have hpos := cycLen_pos d 0
      have heq2 : cycLen d 0 = 2 := by omega
      rw [heq2]
    have hpos := cycLen_pos d 0
    have hle : cycLen d 0 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hlen1 : cycLen d 1 = 2 := by
    have h01 : g 0 = 1 := by decide
    calc cycLen d 1 = cycLen d (g 0) := by rw [h01]
      _ = cycLen d 0 := congrArg d.len (cyc_g d 0)
      _ = 2 := hlen0
  have hlen2 : cycLen d 2 = 1 := (fixed_iff_cycLen_eq_one d 2).mp (by decide)
  have hlen3 : cycLen d 3 = 1 := (fixed_iff_cycLen_eq_one d 3).mp (by decide)
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hswap23_aut : permToGear d τ ∈ QuiverAut₀ (GearVertex d) := by
    rw [mem_quiverAut₀_gearVertex_iff]
    intro x y
    change GearEdge d x y ↔ GearEdge d (τ x) (τ y)
    by_cases hx2 : x = 2
    · subst hx2
      have hτ2 : τ 2 = 3 := Equiv.swap_apply_left 2 3
      rw [hτ2, gearEdge_out_of_cycLen_one d hlen2, gearEdge_out_of_cycLen_one d hlen3]
      exact τ.injective.eq_iff.symm
    by_cases hx3 : x = 3
    · subst hx3
      have hτ3 : τ 3 = 2 := Equiv.swap_apply_right 2 3
      rw [hτ3, gearEdge_out_of_cycLen_one d hlen3, gearEdge_out_of_cycLen_one d hlen2]
      exact τ.injective.eq_iff.symm
    have hτx : τ x = x := Equiv.swap_apply_of_ne_of_ne hx2 hx3
    rw [hτx]
    by_cases hy2 : y = 2
    · subst hy2
      have hτ2 : τ 2 = 3 := Equiv.swap_apply_left 2 3
      rw [hτ2, gearEdge_in_of_cycLen_one d hlen2, gearEdge_in_of_cycLen_one d hlen3]
      simp [hx2, hx3]
    by_cases hy3 : y = 3
    · subst hy3
      have hτ3 : τ 3 = 2 := Equiv.swap_apply_right 2 3
      rw [hτ3, gearEdge_in_of_cycLen_one d hlen3, gearEdge_in_of_cycLen_one d hlen2]
      simp [hx2, hx3]
    rw [Equiv.swap_apply_of_ne_of_ne hy2 hy3]
  have hcard_aut : Nat.card (QuiverAut₀ (GearVertex d)) = 4 := by
    classical
    let S : Finset (Equiv.Perm (Fin 4)) :=
      {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3}
    have hS_card : S.card = 4 := by decide
    have hcarrier : (Finset.univ.filter fun φ : Equiv.Perm (Fin 4) ↦
        φ ∈ QuiverAut₀ (GearVertex d)) = S := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hφ
        have hφ' : (φ : Equiv.Perm (GearVertex d)) ∈ QuiverAut₀ (GearVertex d) := hφ
        have h0 : cycLen d (φ 0) = 2 := (hlen hφ' 0).trans hlen0
        have h1 : cycLen d (φ 1) = 2 := (hlen hφ' 1).trans hlen1
        have h2 : cycLen d (φ 2) = 1 := (hlen hφ' 2).trans hlen2
        have h3 : cycLen d (φ 3) = 1 := (hlen hφ' 3).trans hlen3
        have hφ0 : φ 0 = 0 ∨ φ 0 = 1 := by
          match h : φ 0 with
          | 0 => left; rfl
          | 1 => right; rfl
          | 2 => rw [h, hlen2] at h0; omega
          | 3 => rw [h, hlen3] at h0; omega
        have hφ1 : φ 1 = 0 ∨ φ 1 = 1 := by
          match h : φ 1 with
          | 0 => left; rfl
          | 1 => right; rfl
          | 2 => rw [h, hlen2] at h1; omega
          | 3 => rw [h, hlen3] at h1; omega
        have hφ2 : φ 2 = 2 ∨ φ 2 = 3 := by
          match h : φ 2 with
          | 0 => rw [h, hlen0] at h2; omega
          | 1 => rw [h, hlen1] at h2; omega
          | 2 => left; rfl
          | 3 => right; rfl
        have hφ3 : φ 3 = 2 ∨ φ 3 = 3 := by
          match h : φ 3 with
          | 0 => rw [h, hlen0] at h3; omega
          | 1 => rw [h, hlen1] at h3; omega
          | 2 => left; rfl
          | 3 => right; rfl
        have hne01 : φ 0 ≠ φ 1 := φ.injective.ne (by decide)
        have hne23 : φ 2 ≠ φ 3 := φ.injective.ne (by decide)
        have hc1 : φ 0 = 0 → φ 1 = 1 → φ 2 = 2 → φ 3 = 3 → φ ∈ S := by
          intro a b c e
          have : φ = 1 := by ext i; fin_cases i <;> simp [a, b, c, e]
          simp [S, this]
        have hc2 : φ 0 = 1 → φ 1 = 0 → φ 2 = 2 → φ 3 = 3 → φ ∈ S := by
          intro a b c e
          have : φ = Equiv.swap 0 1 := by
            ext ⟨i, hi⟩; interval_cases i
            · exact congrArg Fin.val a
            · exact congrArg Fin.val b
            · exact congrArg Fin.val c
            · exact congrArg Fin.val e
          simp [S, this]
        have hc3 : φ 0 = 0 → φ 1 = 1 → φ 2 = 3 → φ 3 = 2 → φ ∈ S := by
          intro a b c e
          have : φ = Equiv.swap 2 3 := by
            ext ⟨i, hi⟩; interval_cases i
            · exact congrArg Fin.val a
            · exact congrArg Fin.val b
            · exact congrArg Fin.val c
            · exact congrArg Fin.val e
          simp [S, this]
        have hc4 : φ 0 = 1 → φ 1 = 0 → φ 2 = 3 → φ 3 = 2 → φ ∈ S := by
          intro a b c e
          have : φ = Equiv.swap 0 1 * Equiv.swap 2 3 := by
            ext ⟨i, hi⟩; interval_cases i
            · exact congrArg Fin.val a
            · exact congrArg Fin.val b
            · exact congrArg Fin.val c
            · exact congrArg Fin.val e
          simp [S, this]
        rcases hφ0 with h0' | h0' <;> rcases hφ1 with h1' | h1' <;>
          rcases hφ2 with h2' | h2' <;> rcases hφ3 with h3' | h3'
        all_goals first
          | exact absurd (h0'.trans h1'.symm) hne01
          | exact absurd (h2'.trans h3'.symm) hne23
          | exact hc1 h0' h1' h2' h3'
          | exact hc2 h0' h1' h2' h3'
          | exact hc3 h0' h1' h2' h3'
          | exact hc4 h0' h1' h2' h3'
      · intro hmem
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact (QuiverAut₀ (GearVertex d)).one_mem
        · exact zpowers_le_quiverAut₀_gearQuiver d (Subgroup.mem_zpowers g)
        · exact hswap23_aut
        · exact (QuiverAut₀ (GearVertex d)).mul_mem
            (zpowers_le_quiverAut₀_gearQuiver d (Subgroup.mem_zpowers g)) hswap23_aut
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {φ : Equiv.Perm (Fin 4) // φ ∈ QuiverAut₀ (GearVertex d)} = 4
    rw [Fintype.card_subtype, hcarrier, hS_card]
  exact ⟨hne₁, hne₂, hcard_aut, hcard_z⟩

/-- Non-vacuity witness for `id ∈ Equiv.Perm (Fin 2)`. -/
theorem nonempty_sortedCycleDecomp_id_fin2 :
    Nonempty (SortedCycleDecomp (1 : Equiv.Perm (Fin 2))) :=
  nonempty_sortedCycleDecomp _

/-- Non-vacuity witness for `(0 1) ∈ Equiv.Perm (Fin 4)`. -/
theorem nonempty_sortedCycleDecomp_swap_fin4 :
    Nonempty (SortedCycleDecomp (Equiv.swap (0 : Fin 4) 1)) :=
  nonempty_sortedCycleDecomp _

/-- On `id ∈ Equiv.Perm (Fin 2)`, the repaired gear graph `Q'(id)` has trivial automorphism group
of order `1` and realizes `cyclicGroupShufflePMF 1`. -/
theorem repairedGearQuiver_id_fin2_eq (d : SortedCycleDecomp (1 : Equiv.Perm (Fin 2))) :
    QuiverAut₀ (RepairedGearVertex d) = Subgroup.zpowers (1 : Equiv.Perm (Fin 2)) ∧
      graphShufflePMF (RepairedGearVertex d) = cyclicGroupShufflePMF (1 : Equiv.Perm (Fin 2)) ∧
      Nat.card (QuiverAut₀ (RepairedGearVertex d)) = 1 := by
  have h1 := quiverAut₀_repairedGearQuiver_eq_zpowers d
  have h2 := graphShufflePMF_repairedGearQuiver_eq d
  have h3 : Nat.card (QuiverAut₀ (RepairedGearVertex d)) = 1 := by
    rw [congrArg (fun H : Subgroup (Equiv.Perm (RepairedGearVertex d)) ↦ Nat.card H) h1]
    change Nat.card (Subgroup.zpowers (1 : Equiv.Perm (Fin 2))) = 1
    rw [Nat.card_zpowers, orderOf_one]
  exact ⟨h1, h2, h3⟩

/-- On `(0 1) ∈ Equiv.Perm (Fin 4)`, the repaired gear graph `Q'((0 1))` has automorphism group
`⟨(0 1)⟩` of order `2` and realizes `cyclicGroupShufflePMF (Equiv.swap 0 1)`. -/
theorem repairedGearQuiver_swap_fin4_eq
    (d : SortedCycleDecomp (Equiv.swap (0 : Fin 4) 1)) :
    QuiverAut₀ (RepairedGearVertex d) = Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1) ∧
      graphShufflePMF (RepairedGearVertex d) =
        cyclicGroupShufflePMF (Equiv.swap (0 : Fin 4) 1) ∧
      Nat.card (QuiverAut₀ (RepairedGearVertex d)) = 2 := by
  have h1 := quiverAut₀_repairedGearQuiver_eq_zpowers d
  have h2 := graphShufflePMF_repairedGearQuiver_eq d
  have h3 : Nat.card (QuiverAut₀ (RepairedGearVertex d)) = 2 := by
    rw [congrArg (fun H : Subgroup (Equiv.Perm (RepairedGearVertex d)) ↦ Nat.card H) h1]
    change Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) = 2
    rw [Nat.card_zpowers, orderOf_swap_fin4]
  exact ⟨h1, h2, h3⟩

/-- Joint non-vacuity and realization witness on both fixed-point counterexamples. -/
theorem exists_repairedGearQuiver_counterexamples :
    ∃ (d₂ : SortedCycleDecomp (1 : Equiv.Perm (Fin 2)))
      (d₄ : SortedCycleDecomp (Equiv.swap (0 : Fin 4) 1)),
      graphShufflePMF (RepairedGearVertex d₂) = cyclicGroupShufflePMF (1 : Equiv.Perm (Fin 2)) ∧
      graphShufflePMF (RepairedGearVertex d₄) =
        cyclicGroupShufflePMF (Equiv.swap (0 : Fin 4) 1) := by
  obtain ⟨d₂⟩ := nonempty_sortedCycleDecomp_id_fin2
  obtain ⟨d₄⟩ := nonempty_sortedCycleDecomp_swap_fin4
  exact ⟨d₂, d₄, graphShufflePMF_repairedGearQuiver_eq d₂, graphShufflePMF_repairedGearQuiver_eq d₄⟩

/-- Negation of Proposition 4.1's unquantified claim that `graphShufflePMF (Q(g))` equals
`cyclicGroupShufflePMF g` for every finite permutation `g`. -/
theorem not_forall_graphShufflePMF_gearQuiver_eq :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (g : Equiv.Perm V) (d : SortedCycleDecomp g),
      graphShufflePMF (GearVertex d) = cyclicGroupShufflePMF g := by
  intro h
  obtain ⟨d₂⟩ := nonempty_sortedCycleDecomp_id_fin2
  exact (gearQuiver_id_fin2_ne_zpowers d₂).2.1 (h (Fin 2) 1 d₂)

end FixedPointCounterexamples

/-! ### 3. Thirteen-vertex illustration (Example 4.2) -/

section Example42

/-- Permutation `(0 1 2)(3 4 5 6)(7 8 9 10 11 12)` on thirteen vertices (1-indexed
`(1 2 3)(4 5 6 7)(8 9 10 11 12 13)`). -/
def example4_2_perm : Equiv.Perm (Fin 13) :=
  c[0, 1, 2] * c[3, 4, 5, 6] * c[7, 8, 9, 10, 11, 12]

private theorem example4_2_perm_0 : example4_2_perm 0 = 1 := by decide
private theorem example4_2_perm_1 : example4_2_perm 1 = 2 := by decide
private theorem example4_2_perm_2 : example4_2_perm 2 = 0 := by decide
private theorem example4_2_perm_3 : example4_2_perm 3 = 4 := by decide
private theorem example4_2_perm_4 : example4_2_perm 4 = 5 := by decide
private theorem example4_2_perm_5 : example4_2_perm 5 = 6 := by decide
private theorem example4_2_perm_6 : example4_2_perm 6 = 3 := by decide
private theorem example4_2_perm_7 : example4_2_perm 7 = 8 := by decide
private theorem example4_2_perm_8 : example4_2_perm 8 = 9 := by decide
private theorem example4_2_perm_9 : example4_2_perm 9 = 10 := by decide
private theorem example4_2_perm_10 : example4_2_perm 10 = 11 := by decide
private theorem example4_2_perm_11 : example4_2_perm 11 = 12 := by decide
private theorem example4_2_perm_12 : example4_2_perm 12 = 7 := by decide

private theorem example4_2_perm_pow6_apply (v : Fin 13) :
    (example4_2_perm ^ 6) v = ![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11, 12] v := by
  fin_cases v <;> beta_reduce <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq,
      example4_2_perm_0, example4_2_perm_1, example4_2_perm_2, example4_2_perm_3,
      example4_2_perm_4, example4_2_perm_5, example4_2_perm_6, example4_2_perm_7,
      example4_2_perm_8, example4_2_perm_9, example4_2_perm_10, example4_2_perm_11,
      example4_2_perm_12] <;>
    decide

theorem card_fixedPoints_example4_2_perm :
    (Finset.univ.filter fun v : Fin 13 ↦ example4_2_perm v = v).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  fin_cases v <;> beta_reduce <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      example4_2_perm_0, example4_2_perm_1, example4_2_perm_2, example4_2_perm_3,
      example4_2_perm_4, example4_2_perm_5, example4_2_perm_6, example4_2_perm_7,
      example4_2_perm_8, example4_2_perm_9, example4_2_perm_10, example4_2_perm_11,
      example4_2_perm_12] <;>
    decide

theorem orderOf_example4_2_perm : orderOf example4_2_perm = 12 := by
  have hpow12 : example4_2_perm ^ 12 = 1 := by
    have hsq : example4_2_perm ^ 12 = (example4_2_perm ^ 6) * (example4_2_perm ^ 6) := by
      rw [← pow_add]
    rw [hsq]
    ext v
    rw [Equiv.Perm.mul_apply, example4_2_perm_pow6_apply, example4_2_perm_pow6_apply]
    fin_cases v <;> decide
  have hpow6 : (example4_2_perm ^ 6) 3 ≠ 3 := by
    rw [example4_2_perm_pow6_apply]; decide
  have hpow4 : (example4_2_perm ^ 4) 0 ≠ 0 := by
    simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq,
      example4_2_perm_0, example4_2_perm_1, example4_2_perm_2]
    decide
  have hdvd : orderOf example4_2_perm ∣ 12 := orderOf_dvd_of_pow_eq_one hpow12
  have hpos : 0 < orderOf example4_2_perm :=
    orderOf_pos_iff.mpr (isOfFinOrder_of_finite example4_2_perm)
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by nlinarith
  have hq_le : q ≤ 12 := by nlinarith
  interval_cases q
  · omega
  · exfalso; apply hpow6
    have : example4_2_perm ^ 6 = 1 := by
      have : orderOf example4_2_perm = 6 := by omega
      rw [← this]; exact pow_orderOf_eq_one _
    simp [this]
  · exfalso; apply hpow4
    have : example4_2_perm ^ 4 = 1 := by
      have : orderOf example4_2_perm = 4 := by omega
      rw [← this]; exact pow_orderOf_eq_one _
    simp [this]
  · exfalso; apply hpow6
    have : example4_2_perm ^ 6 = 1 := by
      have h3 : orderOf example4_2_perm = 3 := by omega
      calc example4_2_perm ^ 6 = (example4_2_perm ^ 3) ^ 2 := by rw [← pow_mul]
        _ = 1 ^ 2 := by rw [← h3, pow_orderOf_eq_one]
        _ = 1 := one_pow 2
    simp [this]
  · omega
  · exfalso; apply hpow6
    have : example4_2_perm ^ 6 = 1 := by
      have h2 : orderOf example4_2_perm = 2 := by omega
      calc example4_2_perm ^ 6 = (example4_2_perm ^ 2) ^ 3 := by rw [← pow_mul]
        _ = 1 ^ 3 := by rw [← h2, pow_orderOf_eq_one]
        _ = 1 := one_pow 3
    simp [this]
  · omega
  · omega
  · omega
  · omega
  · omega
  · exfalso; apply hpow6
    have : example4_2_perm ^ 6 = 1 := by
      have h1 : orderOf example4_2_perm = 1 := by omega
      calc example4_2_perm ^ 6 = (example4_2_perm ^ 1) ^ 6 := by rw [← pow_mul]
        _ = 1 ^ 6 := by rw [← h1, pow_orderOf_eq_one]
        _ = 1 := one_pow 6
    simp [this]

theorem card_zpowers_example4_2_perm :
    Nat.card (Subgroup.zpowers example4_2_perm) = 12 := by
  rw [Nat.card_zpowers, orderOf_example4_2_perm]

theorem graphShufflePMF_gearQuiver_example4_2 (d : SortedCycleDecomp example4_2_perm) :
    graphShufflePMF (GearVertex d) = cyclicGroupShufflePMF example4_2_perm := by
  rw [graphShufflePMF_gearQuiver_eq_iff, card_fixedPoints_example4_2_perm]
  omega

/-- Cycle lengths `(3, 4, 6)` of `example4_2_perm`. -/
def example4_2_len : Fin 3 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 6

/-- Coordinate map sending `Fin 13` to `(cycle, position)` for `example4_2_perm`. -/
def example4_2_toFun : Fin 13 → Σ k : Fin 3, Fin (example4_2_len k)
  | ⟨0, _⟩ => ⟨0, ⟨0, by decide⟩⟩
  | ⟨1, _⟩ => ⟨0, ⟨1, by decide⟩⟩
  | ⟨2, _⟩ => ⟨0, ⟨2, by decide⟩⟩
  | ⟨3, _⟩ => ⟨1, ⟨0, by decide⟩⟩
  | ⟨4, _⟩ => ⟨1, ⟨1, by decide⟩⟩
  | ⟨5, _⟩ => ⟨1, ⟨2, by decide⟩⟩
  | ⟨6, _⟩ => ⟨1, ⟨3, by decide⟩⟩
  | ⟨7, _⟩ => ⟨2, ⟨0, by decide⟩⟩
  | ⟨8, _⟩ => ⟨2, ⟨1, by decide⟩⟩
  | ⟨9, _⟩ => ⟨2, ⟨2, by decide⟩⟩
  | ⟨10, _⟩ => ⟨2, ⟨3, by decide⟩⟩
  | ⟨11, _⟩ => ⟨2, ⟨4, by decide⟩⟩
  | ⟨12, _⟩ => ⟨2, ⟨5, by decide⟩⟩

/-- Inverse coordinate map sending `(cycle, position)` back to `Fin 13`. -/
def example4_2_invFun : (Σ k : Fin 3, Fin (example4_2_len k)) → Fin 13
  | ⟨⟨0, _⟩, ⟨i, _⟩⟩ => ⟨i % 13, Nat.mod_lt _ (by decide)⟩
  | ⟨⟨1, _⟩, ⟨i, _⟩⟩ => ⟨(3 + i) % 13, Nat.mod_lt _ (by decide)⟩
  | ⟨⟨2, _⟩, ⟨i, _⟩⟩ => ⟨(7 + i) % 13, Nat.mod_lt _ (by decide)⟩

/-- Coordinate bijection for `example4_2_perm` with cycles `(0 1 2)`, `(3 4 5 6)`, and
`(7 8 9 10 11 12)`. -/
def example4_2_coord : Fin 13 ≃ Σ k : Fin 3, Fin (example4_2_len k) where
  toFun := example4_2_toFun
  invFun := example4_2_invFun
  left_inv v := by fin_cases v <;> rfl
  right_inv p := by
    rcases p with ⟨k, i⟩
    fin_cases k <;> fin_cases i <;> rfl

/-- Explicit sorted cycle decomposition of `example4_2_perm` into `(0 1 2)`, `(3 4 5 6)`, and
`(7 8 9 10 11 12)`. -/
def example4_2_decomp : SortedCycleDecomp example4_2_perm where
  numCycles := 3
  len := example4_2_len
  len_pos k := by fin_cases k <;> decide
  len_mono a b hab := by
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  coord := example4_2_coord
  coord_apply v := by
    fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        example4_2_perm_0, example4_2_perm_1, example4_2_perm_2, example4_2_perm_3,
        example4_2_perm_4, example4_2_perm_5, example4_2_perm_6, example4_2_perm_7,
        example4_2_perm_8, example4_2_perm_9, example4_2_perm_10, example4_2_perm_11,
        example4_2_perm_12, example4_2_coord, example4_2_len] <;>
      rfl

private theorem card_gearHom_eq_ite {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : GearVertex d) [Decidable (GearEdge d u w)] :
    Fintype.card (u ⟶ w) = if GearEdge d u w then 1 else 0 := by
  have hle : Fintype.card (u ⟶ w) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  have hpos : 0 < Fintype.card (u ⟶ w) ↔ GearEdge d u w :=
    Fintype.card_pos_iff.trans ⟨fun ⟨h⟩ ↦ h.down, fun h ↦ ⟨⟨h⟩⟩⟩
  by_cases h : GearEdge d u w
  · have : Fintype.card (u ⟶ w) = 1 := by have := hpos.mpr h; omega
    simp [h, this]
  · have : Fintype.card (u ⟶ w) = 0 := by
      by_contra hne; exact h (hpos.mp (Nat.pos_of_ne_zero hne))
    simp [h, this]

private theorem edgeCount_gearVertex_eq_sum {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) :
    edgeCount (GearVertex d) =
      ∑ u : GearVertex d, ∑ v : GearVertex d, if GearEdge d u v then 1 else 0 := by
  simp only [edgeCount_def, card_gearHom_eq_ite]

/-- Explicit Boolean adjacency function for the thirteen-vertex gear graph diagram on `Fin 13`,
encoding all thirty-one directed arrows across its three cycles and cross-cycle connections. -/
def example4_2_diagram_adj (u w : Fin 13) : Bool :=
  match u.val, w.val with
  -- Cycle 1: (0 1 2)
  | 0, 1 | 1, 2 | 2, 0 => true
  -- Cycle 2: (3 4 5 6)
  | 3, 4 | 4, 5 | 5, 6 | 6, 3 => true
  -- Cycle 3: (7 8 9 10 11 12)
  | 7, 8 | 8, 9 | 9, 10 | 10, 11 | 11, 12 | 12, 7 => true
  -- Cross-cycle 2 → 3 (gcd(4, 6) = 2)
  | 3, 7 | 3, 9 | 3, 11
  | 4, 8 | 4, 10 | 4, 12
  | 5, 7 | 5, 9 | 5, 11
  | 6, 8 | 6, 10 | 6, 12 => true
  -- Cross-cycle 1 → 3 (gcd(3, 6) = 3)
  | 0, 7 | 0, 10
  | 1, 8 | 1, 11
  | 2, 9 | 2, 12 => true
  | _, _ => false

/-- The directed edge relation of `Q(example4_2_perm)` matches `example4_2_diagram_adj` on every
ordered pair of vertices in `Fin 13`. -/
theorem gearEdge_example4_2_iff (u w : GearVertex example4_2_decomp) :
    GearEdge example4_2_decomp u w ↔ example4_2_diagram_adj u w = true := by
  have h : ∀ a b : Fin 13,
      @decide (GearEdge example4_2_decomp a b)
        (instDecidableRelGearEdge example4_2_decomp a b) = example4_2_diagram_adj a b := by
    decide
  rw [← h u w, @decide_eq_true_iff _ (instDecidableRelGearEdge example4_2_decomp u w)]

/-- Exact directed edge count of `Q(example4_2_perm)`: `3 + 4 + 6 + 6 + 12 = 31` edges, matching
the 13-vertex diagram in Section 4 (`04_CyclicGroupShuffle.tex:56-96`). -/
theorem edgeCount_gearQuiver_example4_2 :
    edgeCount (GearVertex example4_2_decomp) = 31 := by
  rw [edgeCount_gearVertex_eq_sum]
  decide

/-- Realization of `example4_2_perm` via the repaired gear graph `Q'(example4_2_perm)`. -/
theorem graphShufflePMF_repairedGearQuiver_example4_2 :
    graphShufflePMF (RepairedGearVertex example4_2_decomp) =
      cyclicGroupShufflePMF example4_2_perm :=
  graphShufflePMF_repairedGearQuiver_eq example4_2_decomp

end Example42

/-! ### 4. Cyclic group pile-scramble shuffle implementation -/

section CyclicGroupPSSImplementation

/-- Every finite cyclic group shuffle `cyclicGroupShufflePMF g` is realized by the `2n + m`-card
graph shuffle protocol on a finite-edge directed graph `q : Quiver.{1} V` with full correctness
and stochastic independence between the output permutation and the visible opened-card trace. -/
theorem exists_finiteQuiver_graphProtocol_cyclicGroupShuffle
    {V : Type*} [Fintype V] [DecidableEq V] (g : Equiv.Perm V) :
    ∃ (q : Quiver.{1} V) (hfin : ∀ u v : V, Fintype (u ⟶ v)),
      @graphShufflePMF V q _ = cyclicGroupShufflePMF g ∧
      @IsCorrectProtocol V _ q _ (@graphProtocolPMF V q _ _ hfin)
        (fun ω ↦ (@graphProtocolOutPerm V q _ hfin ω).1) ∧
      (@graphProtocolPMF V q _ _ hfin).map
        (fun ω ↦ (@graphProtocolOutPerm V q _ hfin ω).1) = cyclicGroupShufflePMF g ∧
      @IsSecureProtocol V _ _ (@graphProtocolPMF V q _ _ hfin)
        (fun ω ↦ (@graphProtocolOutPerm V q _ hfin ω).1)
        (@graphProtocolTrace V q _ hfin) := by
  obtain ⟨q, hfin, hshuf⟩ := exists_finiteQuiver_graphShufflePMF_eq_cyclicGroupShufflePMF g
  have hcorr := @graphProtocol_isCorrect V q _ _ hfin
  have hmap : (@graphProtocolPMF V q _ _ hfin).map
      (fun ω ↦ (@graphProtocolOutPerm V q _ hfin ω).1) = cyclicGroupShufflePMF g :=
    ((@isCorrectProtocol_iff V _ q _ (@graphProtocolPMF V q _ _ hfin)
      (fun ω ↦ (@graphProtocolOutPerm V q _ hfin ω).1)).mp hcorr).trans hshuf
  exact ⟨q, hfin, hshuf, hcorr, hmap, @graphProtocol_isSecure V q _ _ hfin⟩

end CyclicGroupPSSImplementation

end Papers.arxiv_2205_04774
