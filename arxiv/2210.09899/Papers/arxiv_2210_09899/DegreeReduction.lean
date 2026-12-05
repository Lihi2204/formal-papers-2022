module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2210_09899.DegreeSplice

/-!
# Main Degree-Reduction Lemma and Bounded-Degree Kernelization

This module proves Lemma  (`fopathwidth.tex:1490–1618`) and its iterated
bounded-degree kernelization corollary (`fopathwidth.tex:1620–1635`) of Michael Lampis,
*First Order Logic on Pathwidth Revisited Again* (`arXiv:2210.09899`).
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib FirstOrder Language Cslib.Logic.FO

/-! ### Main degree-reduction lemma and bounded-degree corollary -/

/-- Lifting a `2L`-block isomorphism from `(G, T, X, ρ)` to the shifted suffix of a spliced
ranked path decomposition `(G₂, T₂, X₂, ρ ∘ Subtype.val)` on `U ⊆ V`. -/
private lemma isBlockIsomorphic_shifted_suffix {V : Type*} {G : _root_.SimpleGraph V}
    {k ℓ p : ℕ} {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p}
    (hR : IsRankedPathDecomp G X ρ) {L δ₀ a₀ a₄ : ℕ} (ha₄_lt : a₄ < ℓ) (hδ₀_le : δ₀ ≤ a₀)
    {U : Set V} (hT_in_U : ∀ i : Fin k, T i ∈ U) {G₂ : _root_.SimpleGraph U}
    {X₂ : Fin (ℓ - δ₀) → Set U} (hR₂ : IsRankedPathDecomp G₂ X₂ (fun x ↦ ρ x.val))
    (hbag₂ : ∀ b : Fin (ℓ - δ₀), a₀ ≤ b.val + δ₀ →
      ∀ x : U, x ∈ X₂ b ↔ x.val ∈ X ⟨b.val + δ₀, by omega⟩)
    (hU_suf : ∀ (w : V) (j : Fin ℓ), a₀ ≤ j.val → w ∈ X j → w ∈ U)
    (hadj_suf : ∀ {x y : U} (j : Fin ℓ), a₀ ≤ j.val → j.val ≤ a₄ → x.val ∈ X j →
      (G₂.Adj x y ↔ G.Adj x.val y.val))
    (hT_bag : ∀ j : Fin ℓ, a₀ ≤ j.val → j.val ≤ a₄ → ∀ u ∈ terminalSet T, u ∈ X j)
    {p₁ q₁ : Fin ℓ} (hp₁_lo : a₀ + L ≤ p₁.val) (hpq₁ : p₁.val < q₁.val)
    (hq₁_hi : q₁.val + L ≤ a₄)
    (hiso : IsBlockIsomorphic G T X ρ (p₁.val - L) (p₁.val + L) (q₁.val - L) (q₁.val + L)) :
    let T₂ : Fin k → U := fun i ↦ ⟨T i, hT_in_U i⟩
    IsBlockIsomorphic G₂ T₂ X₂ (fun x ↦ ρ x.val)
      (p₁.val - δ₀ - L) (p₁.val - δ₀ + L) (q₁.val - δ₀ - L) (q₁.val - δ₀ + L) := by
  intro T₂
  obtain ⟨hp_t, iso_t, hiso_t, hT_t⟩ := hiso
  have hbag_match (d : ℕ) (hd : d ≤ 2 * L) (x : U) :
      (x ∈ X₂ ⟨p₁.val - δ₀ - L + d, by omega⟩ ↔ x.val ∈ X ⟨p₁.val - L + d, by omega⟩) ∧
      (x ∈ X₂ ⟨q₁.val - δ₀ - L + d, by omega⟩ ↔ x.val ∈ X ⟨q₁.val - L + d, by omega⟩) := by
    refine ⟨(hbag₂ ⟨p₁.val - δ₀ - L + d, by omega⟩ (by dsimp; omega) x).trans ?_,
      (hbag₂ ⟨q₁.val - δ₀ - L + d, by omega⟩ (by dsimp; omega) x).trans ?_⟩
    · have he : (⟨p₁.val - δ₀ - L + d + δ₀, by omega⟩ : Fin ℓ) = ⟨p₁.val - L + d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he]
    · have he : (⟨q₁.val - δ₀ - L + d + δ₀, by omega⟩ : Fin ℓ) = ⟨q₁.val - L + d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he]
  have hblk_in_U {c₁ c₂ : ℕ} (hc_lo : a₀ ≤ c₁) {w : V}
      (hw : w ∈ blockSubgraphSet T X c₁ c₂) : w ∈ U := by
    rcases hw with ⟨i, rfl⟩ | ⟨j, hj1, _, hwj⟩
    · exact hT_in_U i
    · exact hU_suf w j (by omega) hwj
  have hhp₂ : HasSameRankProfile X₂ (fun x : U ↦ ρ x.val)
      (p₁.val - δ₀ - L) (p₁.val - δ₀ + L) (q₁.val - δ₀ - L) (q₁.val - δ₀ + L) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      fun d hd i ↦ ?_, fun d hd1 hd i ↦ ?_⟩
    · have hd2 : d ≤ 2 * L := by omega
      have horig := hp_t.same_ranks d (by omega) i
      refine ⟨fun ⟨x, hxm, hxρ⟩ ↦ ?_, fun ⟨y, hym, hyρ⟩ ↦ ?_⟩
      · obtain ⟨w, hwm, hwρ⟩ := horig.mp ⟨x.val, (hbag_match d hd2 x).1.mp hxm, hxρ⟩
        have hwU : w ∈ U := hU_suf w _ (by dsimp; omega) hwm
        exact ⟨⟨w, hwU⟩, (hbag_match d hd2 ⟨w, hwU⟩).2.mpr hwm, hwρ⟩
      · obtain ⟨w, hwm, hwρ⟩ := horig.mpr ⟨y.val, (hbag_match d hd2 y).2.mp hym, hyρ⟩
        have hwU : w ∈ U := hU_suf w _ (by dsimp; omega) hwm
        exact ⟨⟨w, hwU⟩, (hbag_match d hd2 ⟨w, hwU⟩).1.mpr hwm, hwρ⟩
    · have hd2 : d ≤ 2 * L := by omega
      have hd2' : d - 1 ≤ 2 * L := by omega
      have horig := hp_t.same_intro d hd1 (by omega) i
      have hp1_iff (x : U) :
          x ∈ X₂ ⟨p₁.val - δ₀ - L + d - 1, by omega⟩ ↔
            x.val ∈ X ⟨p₁.val - L + d - 1, by omega⟩ := by
        have h1 : (⟨p₁.val - δ₀ - L + d - 1, by omega⟩ : Fin (ℓ - δ₀)) =
            ⟨p₁.val - δ₀ - L + (d - 1), by omega⟩ :=
          Fin.ext (Nat.add_sub_assoc hd1 _)
        have h2 : (⟨p₁.val - L + d - 1, by omega⟩ : Fin ℓ) = ⟨p₁.val - L + (d - 1), by omega⟩ :=
          Fin.ext (Nat.add_sub_assoc hd1 _)
        exact (Iff.of_eq (congrArg (x ∈ X₂ ·) h1)).trans
          ((hbag_match (d - 1) hd2' x).1.trans (Iff.of_eq (congrArg (x.val ∈ X ·) h2.symm)))
      have hq1_iff (y : U) :
          y ∈ X₂ ⟨q₁.val - δ₀ - L + d - 1, by omega⟩ ↔
            y.val ∈ X ⟨q₁.val - L + d - 1, by omega⟩ := by
        have h1 : (⟨q₁.val - δ₀ - L + d - 1, by omega⟩ : Fin (ℓ - δ₀)) =
            ⟨q₁.val - δ₀ - L + (d - 1), by omega⟩ :=
          Fin.ext (Nat.add_sub_assoc hd1 _)
        have h2 : (⟨q₁.val - L + d - 1, by omega⟩ : Fin ℓ) = ⟨q₁.val - L + (d - 1), by omega⟩ :=
          Fin.ext (Nat.add_sub_assoc hd1 _)
        exact (Iff.of_eq (congrArg (y ∈ X₂ ·) h1)).trans
          ((hbag_match (d - 1) hd2' y).2.trans (Iff.of_eq (congrArg (y.val ∈ X ·) h2.symm)))
      refine ⟨fun ⟨x, hxm, hxρ, hxn⟩ ↦ ?_, fun ⟨y, hym, hyρ, hyn⟩ ↦ ?_⟩
      · obtain ⟨w, hwm, hwρ, hwn⟩ := horig.mp ⟨x.val, (hbag_match d hd2 x).1.mp hxm, hxρ,
          fun hp ↦ hxn ((hp1_iff x).mpr hp)⟩
        have hwU : w ∈ U := hU_suf w _ (by dsimp; omega) hwm
        exact ⟨⟨w, hwU⟩, (hbag_match d hd2 ⟨w, hwU⟩).2.mpr hwm, hwρ,
          fun hp ↦ hwn ((hq1_iff ⟨w, hwU⟩).mp hp)⟩
      · obtain ⟨w, hwm, hwρ, hwn⟩ := horig.mpr ⟨y.val, (hbag_match d hd2 y).2.mp hym, hyρ,
          fun hp ↦ hyn ((hq1_iff y).mpr hp)⟩
        have hwU : w ∈ U := hU_suf w _ (by dsimp; omega) hwm
        exact ⟨⟨w, hwU⟩, (hbag_match d hd2 ⟨w, hwU⟩).1.mpr hwm, hwρ,
          fun hp ↦ hwn ((hp1_iff ⟨w, hwU⟩).mp hp)⟩
  have hsub_iff1 (x : U) :
      x ∈ blockSubgraphSet T₂ X₂ (p₁.val - δ₀ - L) (p₁.val - δ₀ + L) ↔
        x.val ∈ blockSubgraphSet T X (p₁.val - L) (p₁.val + L) := by
    refine or_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
      ⟨fun ⟨b, hb1, hb2, hxb⟩ ↦ ?_, fun ⟨j, hj1, hj2, hxj⟩ ↦ ?_⟩
    · let d := b.val - (p₁.val - δ₀ - L)
      have hb_eq : b = ⟨p₁.val - δ₀ - L + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
      exact ⟨⟨p₁.val - L + d, by omega⟩, by dsimp; omega, by dsimp; omega,
        (hbag_match d (by omega) x).1.mp (hb_eq ▸ hxb)⟩
    · let d := j.val - (p₁.val - L)
      have hj_eq : j = ⟨p₁.val - L + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
      exact ⟨⟨p₁.val - δ₀ - L + d, by omega⟩, by dsimp; omega, by dsimp; omega,
        (hbag_match d (by omega) x).1.mpr (hj_eq ▸ hxj)⟩
  have hsub_iff2 (y : U) :
      y ∈ blockSubgraphSet T₂ X₂ (q₁.val - δ₀ - L) (q₁.val - δ₀ + L) ↔
        y.val ∈ blockSubgraphSet T X (q₁.val - L) (q₁.val + L) := by
    refine or_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
      ⟨fun ⟨b, hb1, hb2, hyb⟩ ↦ ?_, fun ⟨j, hj1, hj2, hyj⟩ ↦ ?_⟩
    · let d := b.val - (q₁.val - δ₀ - L)
      have hb_eq : b = ⟨q₁.val - δ₀ - L + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
      exact ⟨⟨q₁.val - L + d, by omega⟩, by dsimp; omega, by dsimp; omega,
        (hbag_match d (by omega) y).2.mp (hb_eq ▸ hyb)⟩
    · let d := j.val - (q₁.val - L)
      have hj_eq : j = ⟨q₁.val - L + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
      exact ⟨⟨q₁.val - δ₀ - L + d, by omega⟩, by dsimp; omega, by dsimp; omega,
        (hbag_match d (by omega) y).2.mpr (hj_eq ▸ hyj)⟩
  have hadj_blk {c₁ c₂ : ℕ} (hc_lo : a₀ ≤ c₁) (hc_hi : c₂ ≤ a₄) (hc12 : c₁ ≤ c₂)
      {x y : U} (hx : x.val ∈ blockSubgraphSet T X c₁ c₂) :
      G₂.Adj x y ↔ G.Adj x.val y.val := by
    rcases hx with hxT | ⟨j, hj1, hj2, hxj⟩
    · exact hadj_suf ⟨c₁, by omega⟩ hc_lo (by dsimp; omega)
        (hT_bag ⟨c₁, by omega⟩ hc_lo (by dsimp; omega) x.val hxT)
    · exact hadj_suf j (by omega) (by omega) hxj
  let lift1 (a : blockSubgraphSet T₂ X₂ (p₁.val - δ₀ - L) (p₁.val - δ₀ + L)) :
      blockSubgraphSet T X (p₁.val - L) (p₁.val + L) := ⟨a.1.val, (hsub_iff1 a.1).mp a.2⟩
  let drop2 (b : blockSubgraphSet T X (q₁.val - L) (q₁.val + L)) :
      blockSubgraphSet T₂ X₂ (q₁.val - δ₀ - L) (q₁.val - δ₀ + L) :=
    ⟨⟨b.1, hblk_in_U (by omega) b.2⟩, (hsub_iff2 _).mpr b.2⟩
  let lift2 (b : blockSubgraphSet T₂ X₂ (q₁.val - δ₀ - L) (q₁.val - δ₀ + L)) :
      blockSubgraphSet T X (q₁.val - L) (q₁.val + L) := ⟨b.1.val, (hsub_iff2 b.1).mp b.2⟩
  let drop1 (a : blockSubgraphSet T X (p₁.val - L) (p₁.val + L)) :
      blockSubgraphSet T₂ X₂ (p₁.val - δ₀ - L) (p₁.val - δ₀ + L) :=
    ⟨⟨a.1, hblk_in_U (by omega) a.2⟩, (hsub_iff1 _).mpr a.2⟩
  let iso₂ : G₂.induce (blockSubgraphSet T₂ X₂ (p₁.val - δ₀ - L) (p₁.val - δ₀ + L)) ≃g
      G₂.induce (blockSubgraphSet T₂ X₂ (q₁.val - δ₀ - L) (q₁.val - δ₀ + L)) :=
    { toFun := fun a ↦ drop2 (iso_t (lift1 a))
      invFun := fun b ↦ drop1 (iso_t.symm (lift2 b))
      left_inv := fun a ↦ by apply Subtype.ext; apply Subtype.ext; simp [lift1, drop2, lift2, drop1]
      right_inv := fun b ↦ by
        apply Subtype.ext; apply Subtype.ext; simp [lift1, drop2, lift2, drop1]
      map_rel_iff' := fun {a b} ↦ by
        change G₂.Adj (drop2 (iso_t (lift1 a))).1 (drop2 (iso_t (lift1 b))).1 ↔ G₂.Adj a.1 b.1
        rw [hadj_blk (by omega) hq₁_hi (by omega) (iso_t (lift1 a)).2,
          hadj_blk (by omega) (by omega) (by omega) (lift1 a).2]
        exact iso_t.map_adj_iff }
  refine ⟨hhp₂, iso₂, fun a ↦ ?_, fun i ↦ ?_⟩
  · by_cases hblk : a.1 ∈ blockVertexSet X₂ (p₁.val - δ₀ - L) (p₁.val - δ₀ + L)
    · obtain ⟨b, hb1, hb2, hab⟩ := hblk
      let d := b.val - (p₁.val - δ₀ - L)
      have hd : d ≤ 2 * L := by omega
      have hb_eq : b = ⟨p₁.val - δ₀ - L + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
      have hab₂ : a.1 ∈ X₂ ⟨p₁.val - δ₀ - L + d, by omega⟩ := hb_eq ▸ hab
      obtain ⟨hcm, hcρ⟩ := canonicalBlockMap_mem_and_rank hR₂ hhp₂ (d := d) (by omega) hab₂
      have hab_orig := (hbag_match d hd a.1).1.mp hab₂
      obtain ⟨hom, hoρ⟩ := canonicalBlockMap_mem_and_rank hR hp_t (d := d) (by omega) hab_orig
      apply Subtype.ext
      rw [show (iso₂ a).1.val = canonicalBlockMap X ρ hp_t a.1.val from hiso_t (lift1 a)]
      exact hR.bag_injOn _ hom ((hbag_match d hd _).2.mp hcm) (hoρ.trans hcρ.symm)
    · obtain ⟨i, hi⟩ := a.2.resolve_right hblk
      rw [canonicalBlockMap_of_notMem X₂ (fun x ↦ ρ x.val) hhp₂ hblk]
      apply Subtype.ext
      have hl : lift1 a = blockTerminals T X (p₁.val - L) (p₁.val + L) i :=
        Subtype.ext (congrArg Subtype.val hi).symm
      change (iso_t (lift1 a)).1 = a.1.val
      rw [hl, hT_t i]
      exact congrArg Subtype.val hi
  · apply Subtype.ext; apply Subtype.ext
    change (iso_t (blockTerminals T X (p₁.val - L) (p₁.val + L) i)).1 = T i
    exact congrArg Subtype.val (hT_t i)

/-- Rewiring a well-separated tail list of `2L`-block-isomorphic pairs inside the unchanged
suffix of a spliced ranked path decomposition commutes with induction to `U = C₀ᶜ` and preserves
first-order satisfaction up to quantifier rank `q`. -/
theorem models_spliced_tail_multiRewire_iff {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {k ℓ p : ℕ} {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p}
    (hR : IsRankedPathDecomp G X ρ) {a₃ a₄ : ℕ} (ha₄_lt : a₄ < ℓ)
    (hT_bag : ∀ j : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ → ∀ u ∈ terminalSet T, u ∈ X j)
    {Δ q : ℕ} (hΔ_sec : ∀ w ∈ nonterminalSet T,
      (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) → bagCount X w ≤ Δ)
    (hΔ_pos : 1 ≤ Δ) (hΔL : Δ ≤ Δ * (2 ^ q - 1))
    {p₀ q₀ : Fin ℓ}
    (hp₀_lo : a₃ + 3 * (Δ * (2 ^ q - 1)) + 4 * Δ ≤ p₀.val)
    (hpq₀ : p₀.val + 6 * (Δ * (2 ^ q - 1)) < q₀.val)
    (hq₀_hi : q₀.val + 3 * (Δ * (2 ^ q - 1)) + 4 * Δ ≤ a₄)
    (hrnt₀ : RankPreservesNonterminal T X ρ p₀ q₀)
    {U : Set V} (hT_in_U : ∀ i : Fin k, T i ∈ U)
    {X₂ : Fin (ℓ - (q₀.val - p₀.val)) → Set U}
    (hR₂ : IsRankedPathDecomp ((rewireGraph G T X ρ p₀ q₀).induce U) X₂ (fun x ↦ ρ x.val))
    (hX₂_suffix : ∀ b : Fin (ℓ - (q₀.val - p₀.val)), p₀.val < b.val →
      q₀.val + Δ * (2 ^ q - 1) ≤ b.val + (q₀.val - p₀.val) →
      ∀ x : U, x ∈ X₂ b ↔ x.val ∈ X ⟨b.val + (q₀.val - p₀.val), by omega⟩)
    (hU_suffix : ∀ (w : V) (j : Fin ℓ), q₀.val + Δ * (2 ^ q - 1) ≤ j.val → w ∈ X j → w ∈ U)
    (tail : List (Fin ℓ × Fin ℓ))
    (htail_ok : ∀ pq ∈ tail,
      q₀.val + 6 * (Δ * (2 ^ q - 1)) + 8 * Δ ≤ pq.1.val ∧
      pq.1.val + 6 * (Δ * (2 ^ q - 1)) < pq.2.val ∧
      pq.2.val + 3 * (Δ * (2 ^ q - 1)) + 4 * Δ ≤ a₄ ∧
      IsBlockIsomorphic G T X ρ
        (pq.1.val - Δ * (2 ^ q - 1)) (pq.1.val + Δ * (2 ^ q - 1))
        (pq.2.val - Δ * (2 ^ q - 1)) (pq.2.val + Δ * (2 ^ q - 1)))
    (htail_sep : tail.Pairwise fun pq₁ pq₂ ↦
      pq₁.2.val + 6 * (Δ * (2 ^ q - 1)) + 6 * Δ < pq₂.1.val)
    {ψ : Language.graph.BoundedFormula Empty k} (hψ : quantifierRank ψ ≤ q) :
    models ((rewireGraph G T X ρ p₀ q₀).induce U) (fun i ↦ ⟨T i, hT_in_U i⟩) ψ ↔
      models ((multiRewireGraph G T X ρ ((p₀, q₀) :: tail)).induce U)
        (fun i ↦ ⟨T i, hT_in_U i⟩) ψ := by
  classical
  set L := Δ * (2 ^ q - 1)
  let δ₀ : ℕ := q₀.val - p₀.val
  have hδ₀_eq : δ₀ = q₀.val - p₀.val := rfl
  let a₀ : ℕ := q₀.val + 3 * L + 4 * Δ
  have ha₀_eq : a₀ = q₀.val + 3 * L + 4 * Δ := rfl
  let a₃' : ℕ := a₀ - δ₀
  let a₄' : ℕ := a₄ - δ₀
  let T₂ : Fin k → U := fun i ↦ ⟨T i, hT_in_U i⟩
  set G₂ := (rewireGraph G T X ρ p₀ q₀).induce U
  have ha₄'_lt : a₄' < ℓ - δ₀ := by omega
  have hbag₂ : ∀ b : Fin (ℓ - δ₀), a₀ ≤ b.val + δ₀ →
      ∀ x : U, x ∈ X₂ b ↔ x.val ∈ X ⟨b.val + δ₀, by omega⟩ :=
    fun b hb x ↦ hX₂_suffix b (by omega) (by omega) x
  have hadj_suf : ∀ {x y : U} (j : Fin ℓ), a₀ ≤ j.val → j.val ≤ a₄ → x.val ∈ X j →
      (G₂.Adj x y ↔ G.Adj x.val y.val) := fun j hj1 _ hxj ↦
    rewireGraph_adj_iff_of_outside_window hR ha₄_lt (Or.inr (by omega))
      (Or.inr (by omega)) hΔ_sec (by omega) (Fin.lt_def.mpr (by omega)) (by omega) hrnt₀
      (Or.inr ⟨j, hxj, Or.inr (by omega)⟩)
  have hΔ₂_sec : ∀ w ∈ nonterminalSet T₂,
      (∃ j : Fin (ℓ - δ₀), a₃' ≤ j.val ∧ j.val ≤ a₄' ∧ w ∈ X₂ j) → bagCount X₂ w ≤ Δ := by
    rintro w hwT₂ ⟨j, hj1, hj2, hwj⟩
    have hwT : w.val ∈ nonterminalSet T := fun ⟨i, hi⟩ ↦ hwT₂ ⟨i, Subtype.ext hi⟩
    have hwj_o : w.val ∈ X ⟨j.val + δ₀, by omega⟩ := (hbag₂ j (by omega) w).mp hwj
    have hbc_o : bagCount X w.val ≤ Δ :=
      hΔ_sec w.val hwT ⟨⟨j.val + δ₀, by omega⟩, by dsimp; omega, by dsimp; omega, hwj_o⟩
    have hgt_all : ∀ b : Fin (ℓ - δ₀), w ∈ X₂ b → q₀.val + L ≤ b.val + δ₀ := fun b hwb ↦ by
      by_contra hlt
      let b_mid : Fin (ℓ - δ₀) := ⟨q₀.val + L - δ₀, by omega⟩
      have hbm_val : b_mid.val = q₀.val + L - δ₀ := rfl
      have hw_mid : w ∈ X₂ b_mid := hR₂.isPathDecomp.inter_subset_of_le
        (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega)) ⟨hwb, hwj⟩
      have hmid_o : w.val ∈ X ⟨b_mid.val + δ₀, by omega⟩ :=
        (hX₂_suffix b_mid (by omega) (by omega) w).mp hw_mid
      have hsp := span_le_bagCount hR.isPathDecomp
        (a := ⟨b_mid.val + δ₀, by omega⟩) (b := ⟨j.val + δ₀, by omega⟩)
        (Fin.le_def.mpr (by dsimp; omega)) hmid_o hwj_o
      dsimp at hsp; omega
    let shift' (b : Fin (ℓ - δ₀)) : Fin ℓ :=
      if hb : q₀.val + L ≤ b.val + δ₀ then ⟨b.val + δ₀, by omega⟩ else p₀
    let B₂ : Finset (Fin (ℓ - δ₀)) := Finset.univ.filter fun b ↦ w ∈ X₂ b
    have hinj : Set.InjOn shift' (B₂ : Set (Fin (ℓ - δ₀))) := fun b₁ h₁ b₂ h₂ heq ↦ by
      have hg₁ := hgt_all b₁ (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have hg₂ := hgt_all b₂ (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      simp only [shift', hg₁, hg₂, ↓reduceDIte, Fin.ext_iff] at heq
      exact Fin.ext (by omega)
    have hB₂_eq : {b : Fin (ℓ - δ₀) | w ∈ X₂ b} = (B₂ : Set (Fin (ℓ - δ₀))) := by ext b; simp [B₂]
    calc bagCount X₂ w = B₂.card := by rw [bagCount_eq_ncard, hB₂_eq, Set.ncard_coe_finset]
      _ = (B₂.image shift').card := (Finset.card_image_of_injOn hinj).symm
      _ = ((B₂.image shift') : Set (Fin ℓ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ bagCount X w.val := Set.ncard_le_ncard (fun _ hc ↦ by
          obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
          have hwb := (Finset.mem_filter.mp hbB).2
          have hge := hgt_all b hwb
          simp only [shift', hge, ↓reduceDIte, Set.mem_ofPred_eq]
          exact (hX₂_suffix b (by omega) hge w).mp hwb) (Set.toFinite _)
      _ ≤ Δ := hbc_o
  let shiftPair (pq : Fin ℓ × Fin ℓ) : Fin (ℓ - δ₀) × Fin (ℓ - δ₀) :=
    (⟨min (pq.1.val - δ₀) a₄', by omega⟩, ⟨min (pq.2.val - δ₀) a₄', by omega⟩)
  have hsp_val {pq : Fin ℓ × Fin ℓ} (hpq : pq ∈ tail) :
      (shiftPair pq).1.val = pq.1.val - δ₀ ∧ (shiftPair pq).2.val = pq.2.val - δ₀ := by
    have ⟨h1, h2, h3, _⟩ := htail_ok pq hpq
    exact ⟨min_eq_left (by omega), min_eq_left (by omega)⟩
  let tail₂ := tail.map shiftPair
  have htail₂_ok : ∀ pq₂ ∈ tail₂,
      (a₃' = 0 ∨ a₃' + 3 * L + 4 * Δ ≤ pq₂.1.val) ∧
      (a₄' + 1 = ℓ - δ₀ ∨ pq₂.2.val + 3 * L + 4 * Δ ≤ a₄') ∧
      a₃' + L ≤ pq₂.1.val ∧ pq₂.1.val + 6 * L < pq₂.2.val ∧ pq₂.2.val + L ≤ a₄' ∧
      IsBlockIsomorphic G₂ T₂ X₂ (fun x ↦ ρ x.val)
        (pq₂.1.val - L) (pq₂.1.val + L) (pq₂.2.val - L) (pq₂.2.val + L) := by
    intro pq₂ hpq₂
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hpq₂
    obtain ⟨h1, h2, h3, hiso⟩ := htail_ok pq hpq
    obtain ⟨hv1, hv2⟩ := hsp_val hpq
    refine ⟨Or.inr (by omega), Or.inr (by omega), by omega, by omega, by omega, ?_⟩
    rw [hv1, hv2]
    exact isBlockIsomorphic_shifted_suffix hR ha₄_lt (by omega) hT_in_U hR₂ hbag₂
      (fun w j hj hw ↦ hU_suffix w j (by omega) hw) hadj_suf
      (fun j hj1 hj2 u hu ↦ hT_bag j (by omega) hj2 u hu)
      (by omega) (by omega) (by omega) hiso
  have htail₂_sep : tail₂.Pairwise fun a b ↦ a.2.val + 6 * L + 6 * Δ < b.1.val := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ htail_sep
    intro a b ha hb hlt
    have ⟨_, ha2⟩ := hsp_val ha
    have ⟨hb1, _⟩ := hsp_val hb
    have ⟨_, ha_pq, _, _⟩ := htail_ok a ha
    have ⟨ha_lo, _, _, _⟩ := htail_ok a ha
    have ⟨hb_lo, _, _, _⟩ := htail_ok b hb
    omega
  obtain ⟨hG₂_to_H₂, _, _⟩ :=
    models_multiRewireGraph_section_iff hR₂ ha₄'_lt hΔ₂_sec tail₂ htail₂_ok htail₂_sep
  have hrewire_step : ∀ (K : _root_.SimpleGraph V) {pq : Fin ℓ × Fin ℓ}, pq ∈ tail →
      rewireGraph (K.induce U) T₂ X₂ (fun x ↦ ρ x.val) (shiftPair pq).1 (shiftPair pq).2 =
        (rewireGraph K T X ρ pq.1 pq.2).induce U := by
    intro K pq hpq
    obtain ⟨h1, h2, h3, _⟩ := htail_ok pq hpq
    obtain ⟨hv1, hv2⟩ := hsp_val hpq
    have hT₂_iff (x : U) : x ∈ terminalSet T₂ ↔ x.val ∈ terminalSet T :=
      ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    have hp_iff (x : U) : x ∈ X₂ (shiftPair pq).1 ↔ x.val ∈ X pq.1 := by
      refine (hbag₂ (shiftPair pq).1 (by omega) x).trans ?_
      rw [show (⟨(shiftPair pq).1.val + δ₀, by omega⟩ : Fin ℓ) = pq.1 from
        Fin.ext (by dsimp; omega)]
    have hq_iff (x : U) : x ∈ X₂ (shiftPair pq).2 ↔ x.val ∈ X pq.2 := by
      refine (hbag₂ (shiftPair pq).2 (by omega) x).trans ?_
      rw [show (⟨(shiftPair pq).2.val + δ₀, by omega⟩ : Fin ℓ) = pq.2 from
        Fin.ext (by dsimp; omega)]
    have hmid_iff (x : U) :
        x ∈ rewireMidSet T₂ X₂ (shiftPair pq).1 (shiftPair pq).2 ↔
          x.val ∈ rewireMidSet T X pq.1 pq.2 := by
      simp only [mem_rewireMidSet_iff, mem_nonterminalSet_iff, Set.mem_union,
        hT₂_iff, hp_iff, hq_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun ⟨b, hb1, hb2, hxb⟩ ↦ ?_, fun ⟨j, hj1, hj2, hxj⟩ ↦ ?_⟩
      · have hb1' : (shiftPair pq).1.val < b.val := hb1
        have hb2' : b.val < (shiftPair pq).2.val := hb2
        exact ⟨⟨b.val + δ₀, by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
          Fin.lt_def.mpr (by dsimp; omega), (hbag₂ b (by omega) x).mp hxb⟩
      · have hj1' : pq.1.val < j.val := hj1
        have hj2' : j.val < pq.2.val := hj2
        refine ⟨⟨j.val - δ₀, by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
          Fin.lt_def.mpr (by dsimp; omega), (hbag₂ ⟨j.val -
            δ₀, by omega⟩ (by dsimp; omega) x).mpr ?_⟩
        rwa [show (⟨j.val - δ₀ + δ₀, by omega⟩ : Fin ℓ) = j from Fin.ext (by dsimp; omega)]
    have hright_iff (x : U) :
        x ∈ rewireRightSet T₂ X₂ (shiftPair pq).2 ↔ x.val ∈ rewireRightSet T X pq.2 := by
      simp only [mem_rewireRightSet_iff, mem_nonterminalSet_iff, hT₂_iff, hq_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun ⟨b, hb1, hxb⟩ ↦ ?_, fun ⟨j, hj1, hxj⟩ ↦ ?_⟩
      · have hb1' : (shiftPair pq).2.val < b.val := hb1
        exact ⟨⟨b.val + δ₀, by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
          (hbag₂ b (by omega) x).mp hxb⟩
      · have hj1' : pq.2.val < j.val := hj1
        refine ⟨⟨j.val - δ₀, by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
          (hbag₂ ⟨j.val - δ₀, by omega⟩ (by dsimp; omega) x).mpr ?_⟩
        rwa [show (⟨j.val - δ₀ + δ₀, by omega⟩ : Fin ℓ) = j from Fin.ext (by dsimp; omega)]
    have hdel_iff (a b : U) :
        rewireDelDir (K.induce U) T₂ X₂ (shiftPair pq).1 (shiftPair pq).2 a b ↔
          rewireDelDir K T X pq.1 pq.2 a.val b.val := by
      simp only [rewireDelDir_iff, Set.mem_sdiff, hmid_iff, hright_iff, hp_iff, hq_iff, hT₂_iff]
      rfl
    have hadd_iff (a b : U) :
        rewireAddDir (K.induce U) T₂ X₂ (fun x ↦ ρ x.val) (shiftPair pq).1 (shiftPair pq).2 a b ↔
          rewireAddDir K T X ρ pq.1 pq.2 a.val b.val := by
      simp only [rewireAddDir_iff, Set.mem_sdiff, hmid_iff, hright_iff, hp_iff, hq_iff, hT₂_iff]
      exact or_congr
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦
          ⟨fun ⟨z, hz, hρz, haz⟩ ↦ ⟨z.val, hz, hρz, haz⟩,
           fun ⟨w, hw, hρw, haw⟩ ↦ ⟨⟨w, hU_suffix w pq.1 (by omega) hw.1⟩, hw, hρw, haw⟩⟩)
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦
          ⟨fun ⟨z, hz, hρz, haz⟩ ↦ ⟨z.val, hz, hρz, haz⟩,
           fun ⟨w, hw, hρw, haw⟩ ↦ ⟨⟨w, hU_suffix w pq.2 (by omega) hw.1⟩, hw, hρw, haw⟩⟩)
    ext a b
    simp only [_root_.SimpleGraph.induce_adj, rewireGraph_adj, ne_eq, Subtype.ext_iff, hdel_iff,
      hadd_iff]
  have hfold : ∀ (ts : List (Fin ℓ × Fin ℓ)), (∀ pq ∈ ts, pq ∈ tail) →
      ∀ (K : _root_.SimpleGraph V),
        multiRewireGraph (K.induce U) T₂ X₂ (fun x ↦ ρ x.val) (ts.map shiftPair) =
          (multiRewireGraph K T X ρ ts).induce U := by
    intro ts; induction ts with
    | nil => intro _ _; rfl
    | cons pq ts ih =>
      intro hmem K
      simp only [List.map_cons, multiRewireGraph_cons,
        hrewire_step K (hmem pq List.mem_cons_self)]
      exact ih (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) _
  have hH₂_eq : multiRewireGraph G₂ T₂ X₂ (fun x ↦ ρ x.val) tail₂ =
      (multiRewireGraph G T X ρ ((p₀, q₀) :: tail)).induce U := by
    rw [multiRewireGraph_cons]
    exact hfold tail (fun _ h ↦ h) (rewireGraph G T X ρ p₀ q₀)
  simpa only [hH₂_eq] using hG₂_to_H₂ hψ

/-- **Lemma (, `fopathwidth.tex:1490–1501`)**: Given a finite graph `G` with a
normalized ranked path decomposition `(X, ρ)` (`ρ : V → Fin p`), a parameter `q : ℕ`, and some
vertex `v : V` appearing in strictly more than `3 * p * Δ_{p,q}((ρ v).val + 1)` bags, there exists
a strictly smaller vertex subset `U ⊂ V`, a graph `G'` on `U`, and a normalized ranked path
decomposition `(X', ρ')` of `G'` (with `ℓ' ≤ ℓ` and `ρ' x = ρ x.val`) such that `G` and `G'` satisfy
the exact same first-order sentences of quantifier rank at most `q` (and hence all first-order
sentences with at most `q` quantifiers). -/
theorem exists_smaller_normalized_equiv {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hN : IsNormalizedPathDecomp G X ρ)
    (q : ℕ) (hover : ∃ v : V, 3 * p * pathwidthDelta p q ((ρ v).val + 1) < bagCount X v) :
    ∃ (U : Set V) (G' : _root_.SimpleGraph U) (ℓ' : ℕ) (X' : Fin ℓ' → Set U),
      U.ncard < (Set.univ : Set V).ncard ∧
      ℓ' ≤ ℓ ∧
      IsNormalizedPathDecomp G' X' (fun x ↦ ρ x.val) ∧
      ∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
        (modelsSentence G φ ↔ modelsSentence G' φ) := by
  classical
  -- Handle `q = 0` immediately via quantifier-free sentence invariance + bag deduplication.
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · have ⟨v₀, _⟩ := hover
    let U : Set V := {v₀}ᶜ
    let Y (b : Fin ℓ) : Set U := {x : U | x.val ∈ X b}
    have hPD := hN.isRanked.isPathDecomp
    have hRY : IsRankedPathDecomp (G.induce U) Y (fun x ↦ ρ x.val) := by
      refine ⟨⟨hPD.one_le, ?_, ?_, ?_⟩,
        fun b x hx y hy heq ↦ Subtype.ext (hN.isRanked.bag_injOn b hx hy heq)⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y, Set.mem_ofPred_eq]
        exact hPD.exists_mem_of_vertex x.val
      · intro x y hadj
        have ⟨b, hx, hy⟩ := hPD.exists_bag_of_adj hadj
        exact ⟨b, hx, hy⟩
      · intro a b c h1 h2 x hx
        exact hPD.inter_subset_of_le h1 h2 hx
    have hhiY : ∀ (x : U) (j : Fin p), ρ x.val < j →
        {y : U | ρ y.val = j ∧ ∃ b : Fin ℓ, x ∈ Y b ∧ y ∈ Y b}.ncard ≤ 2 := fun x j hxj ↦ by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      have hsub_s : Subtype.val ''
          {y : U | ρ y.val = j ∧ ∃ b : Fin ℓ, x ∈ Y b ∧ y ∈ Y b} ⊆
          {w : V | ρ w = j ∧ ∃ b : Fin ℓ, x.val ∈ X b ∧ w ∈ X b} := by
        rintro _ ⟨_, ⟨hρ, b, hx', hy'⟩, rfl⟩; exact ⟨hρ, b, hx', hy'⟩
      exact (Set.ncard_le_ncard hsub_s (Set.toFinite _)).trans (hN.ncard_higher_le x.val j hxj)
    obtain ⟨ℓ', X', hle, hN'⟩ := exists_dedup_normalizedPathDecomp hRY hhiY
    have hlt : U.ncard < (Set.univ : Set V).ncard :=
      Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦
        (Set.eq_univ_iff_forall.mp h v₀) (Set.mem_singleton v₀)) (Set.toFinite _)
    exact ⟨U, G.induce U, ℓ', X', hlt, hle, hN',
      fun φ hφ ↦ modelsSentence_iff_of_quantifierRank_zero G (G.induce U)
        (Nat.eq_zero_of_le_zero hφ)⟩
  -- Main case `q ≥ 1` (`fopathwidth.tex:1510–1606`).
  have hR := hN.isRanked
  have hPD := hR.isPathDecomp
  have ⟨v_wit, hvwit⟩ := hover
  have hp_pos : 1 ≤ p := by have := (ρ v_wit).isLt; omega
  -- Step 1: Pick the minimum rank `i₀ : Fin p` having an overloaded vertex `v`.
  let badRanks : Finset (Fin p) := Finset.univ.filter fun i ↦
    ∃ v : V, ρ v = i ∧ 3 * p * pathwidthDelta p q (i.val + 1) < bagCount X v
  have hbad_ne : badRanks.Nonempty :=
    ⟨ρ v_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v_wit, rfl, hvwit⟩⟩
  let i₀ : Fin p := badRanks.min' hbad_ne
  obtain ⟨v, hρv, hv_over0⟩ := (Finset.mem_filter.mp (badRanks.min'_mem hbad_ne)).2
  have hv_over : 3 * p * pathwidthDelta p q (i₀.val + 1) < bagCount X v := hv_over0
  have hi₀_pos : 1 ≤ i₀.val := by
    by_contra h0
    have hbc0 := bagCount_rank_zero_le_three_mul hN (v := v) (by rw [hρv]; omega)
    have hge : 3 * p ≤ 3 * p * pathwidthDelta p q (i₀.val + 1) :=
      Nat.le_mul_of_pos_right _ (by have := three_mul_le_pathwidthDelta p q (i₀.val + 1); omega)
    omega
  set d := pathwidthDelta p q i₀.val
  set Δ := 3 * p * d
  have hd_ge : 3 * p ≤ d := three_mul_le_pathwidthDelta p q i₀.val
  have hΔ_pos : 1 ≤ Δ := by dsimp [Δ]; nlinarith
  have hlow_bound : ∀ w : V, ρ w < i₀ → bagCount X w ≤ Δ := fun w hw ↦ by
    have hnot : ρ w ∉ badRanks := fun hm ↦ not_lt.mpr (badRanks.min'_le _ hm) hw
    simp only [badRanks, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_lt] at hnot
    exact (hnot w rfl).trans (Nat.mul_le_mul_left (3 * p)
      (pathwidthDelta_mono p q (show (ρ w).val + 1 ≤ i₀.val from hw)))
  -- Step 2: Extract constant-higher-rank section `[a₃, a₄]` inside `v`'s bag interval `[a₁, a₂]`.
  obtain ⟨a₁, a₂, ha12, ha2lt, hv_bc, hv_iff⟩ := exists_bag_interval hPD v
  obtain ⟨a₃, a₄, ha₃_lt, ha13, ha34, ha42, hsec_len, hsec_const⟩ :=
    exists_constant_higher_rank_section hN v ha12 ha2lt
      (fun j h1 h2 ↦ (hv_iff j).mpr ⟨h1, h2⟩)
  have ha₄_lt : a₄ < ℓ := by omega
  have hsec_big : 3 * 2 ^ (2 ^ (d * 2 ^ (20 * q * p ^ 2))) < 5 * (a₄ - a₃ + 1) := by
    have hdelta_eq : pathwidthDelta p q (i₀.val + 1) =
        2 ^ (2 ^ (d * 2 ^ (20 * q * p ^ 2))) := pathwidthDelta_succ_of_pos hi₀_pos
    have h4p : 4 * (p - 1) + 1 ≤ 5 * p := by omega
    have h1 : 3 * p * pathwidthDelta p q (i₀.val + 1) < (5 * p) * (a₄ - a₃ + 1) :=
      calc 3 * p * pathwidthDelta p q (i₀.val + 1)
          < a₂ - a₁ + 1 := by omega
        _ ≤ (4 * (p - 1) + 1) * (a₄ - a₃ + 1) := hsec_len
        _ ≤ (5 * p) * (a₄ - a₃ + 1) := Nat.mul_le_mul_right _ h4p
    have h1' : p * (3 * 2 ^ (2 ^ (d * 2 ^ (20 * q * p ^ 2)))) <
        p * (5 * (a₄ - a₃ + 1)) := by
      calc p * (3 * 2 ^ (2 ^ (d * 2 ^ (20 * q * p ^ 2))))
          = 3 * p * pathwidthDelta p q (i₀.val + 1) := by rw [hdelta_eq]; ring
        _ < (5 * p) * (a₄ - a₃ + 1) := h1
        _ = p * (5 * (a₄ - a₃ + 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1'
  -- Step 3: Form terminal tuple `T : Fin k → V` enumerating `{u ∈ X a₃ | i₀ ≤ ρ u}` (`k ≤ p`).
  let Tfin : Finset V := (Set.toFinite {u : V | u ∈ X ⟨a₃, by omega⟩ ∧ i₀ ≤ ρ u}).toFinset
  let k := Tfin.card
  let Tequiv : Fin k ≃ Tfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Tfin)).symm
  let T (a : Fin k) : V := (Tequiv a).val
  have hT_set : terminalSet T = {u : V | u ∈ X ⟨a₃, by omega⟩ ∧ i₀ ≤ ρ u} := by
    ext u
    simp only [mem_terminalSet_iff, T]
    refine ⟨fun ⟨a, ha⟩ ↦ by
        have hm := (Tequiv a).2
        simp only [Tfin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
        exact ha ▸ hm,
      fun hu ↦ by
        have hm : u ∈ Tfin := by simpa [Tfin] using hu
        exact ⟨Tequiv.symm ⟨u, hm⟩, by simp⟩⟩
  have hk_le : k ≤ p := by
    have hinj : Set.InjOn ρ (Tfin : Set V) := fun u₁ h₁ u₂ h₂ heq ↦ by
      simp only [Finset.mem_coe, Tfin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂
      exact hR.bag_injOn ⟨a₃, by omega⟩ h₁.1 h₂.1 heq
    calc k = (Tfin.image ρ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := Finset.card_fin p
  have hT_sec : ∀ j : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ →
      ∀ u : V, u ∈ terminalSet T ↔ u ∈ X j ∧ i₀ ≤ ρ u := fun j hj1 hj2 u ↦ by
    rw [hT_set, Set.mem_ofPred_eq]
    exact and_congr_left fun hiu ↦ (hsec_const j hj1 hj2 u (hρv ▸ hiu)).symm
  have hΔ_sec : ∀ w ∈ nonterminalSet T,
      (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) → bagCount X w ≤ Δ := by
    rintro w hwT ⟨j, hj1, hj2, hwj⟩
    refine hlow_bound w (lt_of_not_ge fun hge ↦ hwT ((hT_sec j hj1 hj2 w).mpr ⟨hwj, hge⟩))
  -- Step 4: Two-stage block-isomorphism pigeonhole inside `[t₁, t₂] ⊆ [a₃, a₄]`.
  have hconstT : ∀ j j' : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ → a₃ ≤ j'.val → j'.val ≤ a₄ →
      X j ∩ terminalSet T = X j' ∩ terminalSet T := fun j j' hj1 hj2 hj'1 hj'2 ↦ by
    ext u; simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨_, huT⟩ ↦ ⟨((hT_sec j' hj'1 hj'2 u).mp huT).1, huT⟩,
           fun ⟨_, huT⟩ ↦ ⟨((hT_sec j hj1 hj2 u).mp huT).1, huT⟩⟩
  set r := 2 ^ q - 1
  set L := hatL p q d
  have hL_eq : L = Δ * r := rfl
  have hr_pos : 1 ≤ r := by have : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2; omega
  have hΔL : Δ ≤ L := Nat.le_mul_of_pos_right Δ hr_pos
  have hmargin := hatRStar_margin_lt hp_pos hq_pos hk_le hd_ge
  have hL_ge9 : 9 ≤ L := le_trans
    (calc 9 = 3 * 1 * (3 * 1) := by rfl
      _ ≤ 3 * p * (3 * p) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 3 * p * d := Nat.mul_le_mul_left _ hd_ge) hΔL
  have hcardOut0 :
      Nat.card (Quotient (approxBlockLSetoid (G := G) (T := T) hR (hatR p q k d) a₃ a₄ ha₄_lt)) ≤
        2 ^ hatExp2 p q k d :=
    (approxBlockL_classes_le (T := T) hR (hatR p q k d) a₃ a₄ ha₄_lt hconstT).2
  have hcardIn0 :
      Nat.card (Quotient (approxBlockLSetoid (G := G) (T := T) hR (2 * L) a₃ a₄ ha₄_lt)) ≤
        2 ^ hatExp1 p q k d :=
    (approxBlockL_classes_le (T := T) hR (2 * L) a₃ a₄ ha₄_lt hconstT).2
  have hR_eq0 : hatR p q k d = 25 * L * (2 ^ hatExp1 p q k d + 1) := rfl
  have hRS_eq0 : hatRStar p q k d = 10 * hatR p q k d * ((2 ^ q + 1) * 2 ^ hatExp2 p q k d) := rfl
  generalize hE₁_gen : hatExp1 p q k d = E₁ at hcardIn0 hR_eq0
  generalize hR_gen : hatR p q k d = R at hcardOut0 hR_eq0 hRS_eq0
  generalize hE₂_gen : hatExp2 p q k d = E₂ at hcardOut0 hRS_eq0
  generalize hRS_gen : hatRStar p q k d = RStar at hmargin hRS_eq0
  have hR_ge : 25 * L ≤ R := hR_eq0 ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hspan_fit : a₃ + (4 * L + 4 * Δ) + RStar + (4 * L + 4 * Δ) ≤ a₄ := by omega
  let t₁ : ℕ := a₃ + 4 * L + 4 * Δ
  -- Outer pigeonhole: `2 ^ q + 1` pairwise `R`-block-isomorphic starts.
  let mFam : ℕ := 2 ^ q + 1
  let NFam : ℕ := mFam * 2 ^ E₂
  have hNFam_pos : 1 ≤ NFam := Nat.mul_pos (by omega) Nat.one_le_two_pow
  let sGrid (a : Fin NFam) : ℕ := t₁ + a.val * (10 * R)
  have hsGrid_bound (a : Fin NFam) : sGrid a + R + 4 * L + 4 * Δ ≤ a₄ := by
    have ha_le : a.val + 1 ≤ NFam := a.isLt
    have h1 : a.val * (10 * R) + R ≤ 10 * R * NFam :=
      calc a.val * (10 * R) + R
          ≤ a.val * (10 * R) + 10 * R := by omega
        _ = (a.val + 1) * (10 * R) := by rw [← Nat.add_one_mul]
        _ ≤ NFam * (10 * R) := Nat.mul_le_mul_right _ ha_le
        _ = 10 * R * NFam := Nat.mul_comm _ _
    have hRS_eq : 10 * R * NFam = RStar := hRS_eq0.symm
    dsimp [sGrid, t₁]; omega
  let stOut := approxBlockLSetoid (G := G) (T := T) hR R a₃ a₄ ha₄_lt
  let _ : Finite {x : ℕ // a₃ ≤ x ∧ x + R ≤ a₄} :=
    Finite.of_injective (fun x : {x : ℕ // a₃ ≤ x ∧ x + R ≤ a₄} ↦
      (⟨x.val, by have := x.2.2; omega⟩ : Fin ℓ))
      fun a b h ↦ Subtype.ext (congrArg Fin.val h)
  let _ : Finite (Quotient stOut) := Finite.of_surjective _ Quotient.mk_surjective
  let _ : Fintype (Quotient stOut) := Fintype.ofFinite _
  let qOut (a : Fin NFam) : Quotient stOut :=
    Quotient.mk stOut ⟨sGrid a, by dsimp [sGrid, t₁]; omega,
      by have := hsGrid_bound a; omega⟩
  have hex_out : ∃ yOut : Quotient stOut,
      2 ^ q < (Finset.univ.filter fun a : Fin NFam ↦ qOut a = yOut).card := by
    by_contra hall
    push Not at hall
    have hsum : NFam =
        ∑ y ∈ Finset.univ, (Finset.univ.filter fun a : Fin NFam ↦ qOut a = y).card :=
      (Finset.card_fin NFam).symm.trans
        (Finset.card_eq_sum_card_fiberwise fun a _ ↦ Finset.mem_univ (qOut a))
    have hle : NFam ≤ Fintype.card (Quotient stOut) * 2 ^ q := by
      rw [hsum]
      calc ∑ y ∈ Finset.univ, (Finset.univ.filter fun a : Fin NFam ↦ qOut a = y).card
          ≤ ∑ _y ∈ (Finset.univ : Finset (Quotient stOut)), 2 ^ q :=
            Finset.sum_le_sum fun y _ ↦ hall y
        _ = Fintype.card (Quotient stOut) * 2 ^ q := by simp
    have hcard_le : Fintype.card (Quotient stOut) ≤ 2 ^ E₂ := by
      rw [← Nat.card_eq_fintype_card]; exact hcardOut0
    have hlt : Fintype.card (Quotient stOut) * 2 ^ q < NFam :=
      calc Fintype.card (Quotient stOut) * 2 ^ q
          ≤ 2 ^ E₂ * 2 ^ q := Nat.mul_le_mul_right _ hcard_le
        _ < 2 ^ E₂ * 2 ^ q + 2 ^ E₂ := Nat.lt_add_of_pos_right (Nat.two_pow_pos E₂)
        _ = NFam := by dsimp [NFam, mFam]; ring
    omega
  obtain ⟨yOut, hfibOut⟩ := hex_out
  let FOut : Finset (Fin NFam) := Finset.univ.filter fun a ↦ qOut a = yOut
  have hFOut_card : mFam ≤ FOut.card := Nat.succ_le_of_lt hfibOut
  let embOut := FOut.orderEmbOfFin rfl
  let idx (c : Fin mFam) : Fin NFam := embOut ⟨c.val, c.isLt.trans_le hFOut_card⟩
  have hidx_mono : StrictMono idx := fun c₁ c₂ hc ↦ embOut.strictMono (Fin.lt_def.mpr hc)
  have hidx_eq (c : Fin mFam) : qOut (idx c) = yOut :=
    (Finset.mem_filter.mp (FOut.orderEmbOfFin_mem rfl _)).2
  let s (c : Fin mFam) : ℕ := sGrid (idx c)
  have hfam_iso (c₁ c₂ : Fin mFam) : ApproxBlockL G T X ρ R (s c₁) (s c₂) :=
    Quotient.exact ((hidx_eq c₁).trans (hidx_eq c₂).symm)
  have hs_sep {c₁ c₂ : Fin mFam} (hc : c₁ < c₂) : s c₁ + 10 * R ≤ s c₂ := by
    have hmul : ((idx c₁).val + 1) * (10 * R) ≤ (idx c₂).val * (10 * R) :=
      Nat.mul_le_mul_right _ (hidx_mono hc)
    rw [Nat.add_one_mul] at hmul
    dsimp [s, sGrid]; omega
  have hs_lo (c : Fin mFam) : t₁ ≤ s c := Nat.le_add_right _ _
  have hs_hi (c : Fin mFam) : s c + R + 4 * L + 4 * Δ ≤ a₄ := hsGrid_bound (idx c)
  -- Inner pigeonhole: `j₁ < j₂` inside `[s 0, s 0 + R]` with `2L`-iso blocks.
  let NIn : ℕ := 2 ^ E₁ + 1
  let bGrid (a : Fin NIn) : ℕ := s 0 + a.val * (20 * L)
  have hbGrid_in (a : Fin NIn) : a.val * (20 * L) + 2 * L < R := by
    have ha_le : a.val + 1 ≤ 2 ^ E₁ + 1 := a.isLt
    have h20 : a.val * (20 * L) ≤ a.val * (25 * L) := Nat.mul_le_mul_left _ (by omega)
    calc a.val * (20 * L) + 2 * L
        < a.val * (25 * L) + 25 * L := by omega
      _ = (a.val + 1) * (25 * L) := by rw [← Nat.add_one_mul]
      _ ≤ (2 ^ E₁ + 1) * (25 * L) := Nat.mul_le_mul_right _ ha_le
      _ = R := by rw [hR_eq0, Nat.mul_comm]
  let stIn := approxBlockLSetoid (G := G) (T := T) hR (2 * L) a₃ a₄ ha₄_lt
  let _ : Finite {x : ℕ // a₃ ≤ x ∧ x + 2 * L ≤ a₄} :=
    Finite.of_injective (fun x : {x : ℕ // a₃ ≤ x ∧ x + 2 * L ≤ a₄} ↦
      (⟨x.val, by have := x.2.2; omega⟩ : Fin ℓ))
      fun a b h ↦ Subtype.ext (congrArg Fin.val h)
  let _ : Finite (Quotient stIn) := Finite.of_surjective _ Quotient.mk_surjective
  let _ : Fintype (Quotient stIn) := Fintype.ofFinite _
  let qIn (a : Fin NIn) : Quotient stIn :=
    Quotient.mk stIn ⟨bGrid a, by have := hs_lo 0; dsimp [bGrid, t₁] at *; omega,
      by have := hbGrid_in a; have := hs_hi 0; dsimp [bGrid]; omega⟩
  have hcard_in : Fintype.card (Quotient stIn) < Fintype.card (Fin NIn) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le hcardIn0
  obtain ⟨m₁₀, m₂₀, hm_ne, hq_in0⟩ := Fintype.exists_ne_map_eq_of_card_lt qIn hcard_in
  have hm_pair : ∃ m₁ m₂ : Fin NIn, m₁ < m₂ ∧
      ApproxBlockL G T X ρ (2 * L) (bGrid m₁) (bGrid m₂) := by
    have hiso0 : ApproxBlockL G T X ρ (2 * L) (bGrid m₁₀) (bGrid m₂₀) := Quotient.exact hq_in0
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · exact ⟨m₁₀, m₂₀, hlt, hiso0⟩
    · exact ⟨m₂₀, m₁₀, hgt, hiso0.symm hR⟩
  obtain ⟨m₁, m₂, hm_lt, hin_iso⟩ := hm_pair
  let j₁ : ℕ := m₁.val * (20 * L) + L
  let j₂ : ℕ := m₂.val * (20 * L) + L
  have hj₁_lo : L ≤ j₁ := Nat.le_add_left _ _
  have hj_gap : j₁ + 20 * L ≤ j₂ := by
    have hmul : (m₁.val + 1) * (20 * L) ≤ m₂.val * (20 * L) := Nat.mul_le_mul_right _ hm_lt
    rw [Nat.add_one_mul] at hmul
    dsimp [j₁, j₂]; omega
  have hj₂_hi : j₂ + L < R := by
    have := hbGrid_in m₂; dsimp [j₂]; omega
  -- Transfer inner `2L`-block isomorphism from `s 0` to every `s c` via subblock restriction.
  have hpair_iso (c : Fin mFam) :
      IsBlockIsomorphic G T X ρ (s c + j₁ - L) (s c + j₁ + L)
        (s c + j₂ - L) (s c + j₂ + L) := by
    have h0 : IsBlockIsomorphic G T X ρ (s 0 + j₁ - L) (s 0 + j₁ + L)
        (s 0 + j₂ - L) (s 0 + j₂ + L) := by
      have h1 : s 0 + j₁ - L = bGrid m₁ := by dsimp [bGrid, j₁]; omega
      have h2 : s 0 + j₁ + L = bGrid m₁ + 2 * L := by dsimp [bGrid, j₁]; omega
      have h3 : s 0 + j₂ - L = bGrid m₂ := by dsimp [bGrid, j₂]; omega
      have h4 : s 0 + j₂ + L = bGrid m₂ + 2 * L := by dsimp [bGrid, j₂]; omega
      rw [h1, h2, h3, h4]; exact hin_iso
    have h0c : ApproxBlockL G T X ρ R (s 0) (s c) := hfam_iso 0 c
    have hsub1 : IsBlockIsomorphic G T X ρ (s 0 + j₁ - L) (s 0 + j₁ + L)
        (s c + j₁ - L) (s c + j₁ + L) := by
      have := h0c.subblock hR (a := j₁ - L) (b := j₁ + L) (by omega) (by omega)
      convert this using 1 <;> omega
    have hsub2 : IsBlockIsomorphic G T X ρ (s 0 + j₂ - L) (s 0 + j₂ + L)
        (s c + j₂ - L) (s c + j₂ + L) := by
      have := h0c.subblock hR (a := j₂ - L) (b := j₂ + L) (by omega) (by omega)
      convert this using 1 <;> omega
    exact (hsub1.symm hR).trans hR (h0.trans hR hsub2)
  -- Step 5: Multi-rewire all `2 ^ q + 1` pairs, delete `C 0`, and undo the remaining `2 ^ q` pairs!
  let fp (c : Fin mFam) : Fin ℓ := ⟨s c + j₁, by have := hs_hi c; omega⟩
  let fq (c : Fin mFam) : Fin ℓ := ⟨s c + j₂, by have := hs_hi c; omega⟩
  let pairs : List (Fin ℓ × Fin ℓ) := List.ofFn fun c : Fin mFam ↦ (fp c, fq c)
  have hpairs_ok : ∀ pq ∈ pairs,
      (a₃ = 0 ∨ a₃ + 3 * L + 4 * Δ ≤ pq.1.val) ∧
      (a₄ + 1 = ℓ ∨ pq.2.val + 3 * L + 4 * Δ ≤ a₄) ∧
      a₃ + L ≤ pq.1.val ∧ pq.1.val + 6 * L < pq.2.val ∧ pq.2.val + L ≤ a₄ ∧
      IsBlockIsomorphic G T X ρ (pq.1.val - L) (pq.1.val + L) (pq.2.val - L) (pq.2.val + L) := by
    intro pq hpq
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hpq
    have hlo := hs_lo c; have hhi := hs_hi c
    exact ⟨Or.inr (by dsimp [fp, t₁] at *; omega), Or.inr (by dsimp [fq] at *; omega),
      by dsimp [fp, t₁] at *; omega, by dsimp [fp, fq]; omega, by dsimp [fq] at *; omega,
      hpair_iso c⟩
  have hpairs_sep : pairs.Pairwise fun pq₁ pq₂ ↦ pq₁.2.val + 6 * L + 6 * Δ < pq₂.1.val := by
    rw [List.pairwise_ofFn]
    intro c₁ c₂ hc
    have := hs_sep hc
    dsimp [fp, fq]; omega
  obtain ⟨hG_to_H, _, hH_win⟩ :=
    models_multiRewireGraph_section_iff hR ha₄_lt hΔ_sec pairs hpairs_ok hpairs_sep
  set H := multiRewireGraph G T X ρ pairs
  let C (c : Fin mFam) : Set V := rewireRingSet T X (fp c) (fq c)
  have hC_win (c : Fin mFam) : ∀ x y : V, x ∈ C c →
      (H.Adj x y ↔ (rewireGraph G T X ρ (fp c) (fq c)).Adj x y) := by
    intro x y hx
    have hxj : ∃ j : Fin ℓ, x ∈ X j ∧ s c + j₁ < j.val ∧ j.val ≤ s c + j₂ := by
      rcases ((rewireRingSet_eq T X (fp c) (fq c)).subset hx) with ⟨_, _, j, h1, h2, hxj⟩ | ⟨hxq, _⟩
      · exact ⟨j, hxj, h1, le_of_lt h2⟩
      · exact ⟨fq c, hxq, by dsimp [fq]; omega, le_rfl⟩
    have ⟨j, hxj, hj1, hj2⟩ := hxj
    refine hH_win (fp c, fq c) (List.mem_ofFn.mpr ⟨c, rfl⟩) x y ⟨j, hxj, fun pq' hpq' hne ↦ ?_⟩
    obtain ⟨c', rfl⟩ := List.mem_ofFn.mp hpq'
    have hc_ne : c' ≠ c := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have := hs_sep hlt; exact Or.inr (by dsimp [fq]; omega)
    · have := hs_sep hgt; exact Or.inl (by dsimp [fp]; omega)
  have hC_id : ∀ {c₁ c₂ : Fin mFam}, c₁ < c₂ → AreIdenticalSets H T (C c₁) (C c₂) :=
    fun {c₁ c₂} hc ↦ areIdenticalSets_of_rewired_rings hR ha₄_lt hΔ_sec (by omega)
      (by have := hs_lo c₁; dsimp [t₁] at *; omega)
      (by have := hs_sep hc; omega)
      (by have := hs_hi c₂; omega)
      (hfam_iso c₁ c₂) (by omega) (by omega) (by omega) (hC_win c₁) (hC_win c₂)
  have hC_symm : Pairwise fun c₁ c₂ : Fin mFam ↦ AreIdenticalSets H T (C c₁) (C c₂) :=
    fun c₁ c₂ hne ↦ (lt_or_gt_of_ne hne).elim hC_id fun h ↦ (hC_id h).symm
  -- Step 6: Build the spliced normalized decomposition `(G₂, X₂, ρ₂)` on `U = (C 0)ᶜ`.
  let U : Set V := (C 0)ᶜ
  let G₁ := rewireGraph G T X ρ (fp 0) (fq 0)
  let G₂ : _root_.SimpleGraph U := G₁.induce U
  let δ : ℕ := j₂ - j₁
  have hδ_eq : (fq 0).val - (fp 0).val = δ := by dsimp [fp, fq, δ]; omega
  let ℓ₂ : ℕ := ℓ - ((fq 0).val - (fp 0).val)
  let X₂ : Fin ℓ₂ → Set U := fun b ↦
    if hb : b.val ≤ (fp 0).val then {x : U | x.val ∈ X ⟨b.val, by dsimp [ℓ₂] at *; omega⟩}
    else {x : U | ∃ w ∈ X ⟨b.val + ((fq 0).val - (fp 0).val), by dsimp [ℓ₂] at *; omega⟩,
      w ∈ X (fq 0) \ terminalSet T ∧ canonicalBlockMap X ρ (hpair_iso 0).choose.symm w = x.val ∨
      w ∉ X (fq 0) \ terminalSet T ∧ w = x.val}
  obtain ⟨hU_lt, hN₂, hX₂_suffix, hU_suffix⟩ :=
    isNormalizedPathDecomp_splice hN ha₄_lt hT_sec hΔ_sec hΔ_pos hΔL
      (p₀ := (fp 0).val) (q₀ := (fq 0).val)
      (by have := hs_lo 0; dsimp [fp, t₁] at *; omega)
      (by dsimp [fp, fq]; omega)
      (by have := hs_hi 0; dsimp [fq] at *; omega)
      (hpair_iso 0)
  have hT_in_U (i : Fin k) : T i ∈ U := fun hC ↦ hC.2 ⟨i, rfl⟩
  let T₂ (i : Fin k) : U := ⟨T i, hT_in_U i⟩
  let tailLen : ℕ := 2 ^ q
  let tailC (t : Fin tailLen) : Fin mFam := ⟨t.val + 1, by dsimp [mFam, tailLen]; omega⟩
  let tail : List (Fin ℓ × Fin ℓ) := List.ofFn fun t : Fin tailLen ↦ (fp (tailC t), fq (tailC t))
  have hpairs_split : pairs = (fp 0, fq 0) :: tail :=
    List.ofFn_succ (f := fun c : Fin (tailLen + 1) ↦ (fp c, fq c))
  have hrnt₀ : RankPreservesNonterminal T X ρ (fp 0) (fq 0) := by
    convert (hpair_iso 0).rankPreservesNonterminal hR (d := L) (by omega) using 1 <;>
      (ext; dsimp [fp, fq]; omega)
  have htail_ok : ∀ pq ∈ tail,
      (fq 0).val + 6 * L + 8 * Δ ≤ pq.1.val ∧
      pq.1.val + 6 * L < pq.2.val ∧
      pq.2.val + 3 * L + 4 * Δ ≤ a₄ ∧
      IsBlockIsomorphic G T X ρ (pq.1.val - L) (pq.1.val + L) (pq.2.val - L) (pq.2.val + L) := by
    intro pq hpq
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hpq
    have h0t := hs_sep (show (0 : Fin mFam) < tailC t from
      Fin.lt_def.mpr (by dsimp [tailC]; omega))
    have hhi_t := hs_hi (tailC t)
    exact ⟨by dsimp [fp, fq]; omega, by dsimp [fp, fq]; omega,
      by dsimp [fq] at *; omega, hpair_iso (tailC t)⟩
  have htail_sep : tail.Pairwise fun pq₁ pq₂ ↦ pq₁.2.val + 6 * L + 6 * Δ < pq₂.1.val :=
    (List.pairwise_cons.mp (hpairs_split ▸ hpairs_sep)).2
  -- Chain the 4 first-order equivalences `G ↔ H ↔ H[U] ↔ G₂`!
  refine ⟨U, G₂, ℓ₂, X₂, hU_lt, Nat.sub_le _ _, hN₂, fun φ hφ ↦ ?_⟩
  let ψ : Language.graph.BoundedFormula Empty k := liftSentence k φ
  have hψ_qr : quantifierRank ψ ≤ q := by simpa [ψ] using hφ
  have hdel := models_induce_compl_iff_of_pairwise_identical H (q := 2 ^ q)
    Nat.one_le_two_pow T C hC_symm (hψ_qr.trans Nat.lt_two_pow_self.le)
  have hp₀_lo' : a₃ + 3 * L + 4 * Δ ≤ (fp 0).val := by have := hs_lo 0; dsimp [fp, t₁] at *; omega
  have hpq₀' : (fp 0).val + 6 * L < (fq 0).val := by dsimp [fp, fq]; omega
  have hq₀_hi' : (fq 0).val + 3 * L + 4 * Δ ≤ a₄ := by have := hs_hi 0; dsimp [fq] at *; omega
  have htail_eq := models_spliced_tail_multiRewire_iff hR ha₄_lt
    (fun j hj1 hj2 u hu ↦ ((hT_sec j hj1 hj2 u).mp hu).1) hΔ_sec hΔ_pos hΔL
    hp₀_lo' hpq₀' hq₀_hi'
    hrnt₀ hT_in_U hN₂.isRanked hX₂_suffix hU_suffix tail htail_ok htail_sep hψ_qr
  rw [← models_liftSentence_iff G T φ, hG_to_H hψ_qr, hdel,
    show H.induce U = (multiRewireGraph G T X ρ ((fp 0, fq 0) :: tail)).induce U by
      rw [← hpairs_split],
    ← htail_eq, models_liftSentence_iff G₂ T₂ φ]

/-- Corollary of  for quantifier count (`fopathwidth.tex:1490–1501`). -/
theorem exists_smaller_normalized_equiv_quantifierCount {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p}
    (hN : IsNormalizedPathDecomp G X ρ) (q : ℕ)
    (hover : ∃ v : V, 3 * p * pathwidthDelta p q ((ρ v).val + 1) < bagCount X v) :
    ∃ (U : Set V) (G' : _root_.SimpleGraph U) (ℓ' : ℕ) (X' : Fin ℓ' → Set U),
      U.ncard < (Set.univ : Set V).ncard ∧
      ℓ' ≤ ℓ ∧
      IsNormalizedPathDecomp G' X' (fun x ↦ ρ x.val) ∧
      ∀ φ : Language.graph.Sentence, quantifierCount φ ≤ q →
        (modelsSentence G φ ↔ modelsSentence G' φ) := by
  obtain ⟨U, G', ℓ', X', hlt, hle, hN', heq⟩ := exists_smaller_normalized_equiv hN q hover
  exact ⟨U, G', ℓ', X', hlt, hle, hN',
    fun φ hφ ↦ heq φ ((quantifierRank_le_quantifierCount φ).trans hφ)⟩

/-- Iterated bounded-degree kernelization (`fopathwidth.tex:1620–1635`): repeatedly applying
 at most `|V|` times transforms any finite graph `G` with a normalized ranked
path decomposition `(X, ρ)` (`ρ : V → Fin p`) into a finite graph `G*` on a subset `U ⊆ V` with a
normalized ranked path decomposition in which every vertex appears in at most
`3 * p * pathwidthDelta p q p` bags (hence has maximum degree at most
`3 * p ^ 2 * pathwidthDelta p q p`), agreeing with `G` on all FO sentences of quantifier rank at
most `q`. -/
theorem exists_bounded_degree_equiv.{u} {V : Type u} [Finite V] {G : _root_.SimpleGraph V}
    {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hN : IsNormalizedPathDecomp G X ρ)
    (q : ℕ) :
    ∃ (U : Set V) (G' : _root_.SimpleGraph U) (ℓ' : ℕ) (X' : Fin ℓ' → Set U),
      ℓ' ≤ ℓ ∧
      IsNormalizedPathDecomp G' X' (fun x ↦ ρ x.val) ∧
      (∀ x : U, bagCount X' x ≤ 3 * p * pathwidthDelta p q p) ∧
      (∀ (x : U) [Fintype (G'.neighborSet x)],
        G'.degree x ≤ 3 * p ^ 2 * pathwidthDelta p q p) ∧
      ∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
        (modelsSentence G φ ↔ modelsSentence G' φ) := by
  classical
  have hind : ∀ (n : ℕ) {W : Type u} [Finite W] {H : _root_.SimpleGraph W} {m : ℕ}
      {Y : Fin m → Set W} {σ : W → Fin p},
      (Set.univ : Set W).ncard ≤ n → IsNormalizedPathDecomp H Y σ →
      ∃ (U : Set W) (G' : _root_.SimpleGraph U) (ℓ' : ℕ) (X' : Fin ℓ' → Set U),
        ℓ' ≤ m ∧ IsNormalizedPathDecomp G' X' (fun x ↦ σ x.val) ∧
        (∀ x : U, bagCount X' x ≤ 3 * p * pathwidthDelta p q p) ∧
        ∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
          (modelsSentence H φ ↔ modelsSentence G' φ) := by
    intro n; induction n with
    | zero =>
      intro W _ H m Y σ hn hNH
      have hempty : IsEmpty W := ⟨fun w ↦ by
        have hpos : 0 < (Set.univ : Set W).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, Set.mem_univ w⟩
        omega⟩
      exact ⟨Set.univ, H.induce Set.univ, m, fun b ↦ {x | x.val ∈ Y b}, le_rfl,
        ⟨⟨⟨hNH.isRanked.isPathDecomp.one_le,
          by ext x; exact (hempty.false x.val).elim,
          fun x ↦ (hempty.false x.val).elim,
          fun _ _ _ _ _ x ↦ (hempty.false x.val).elim⟩,
          fun _ x ↦ (hempty.false x.val).elim⟩,
          fun x ↦ (hempty.false x.val).elim,
          fun b hb _ ↦ hNH.not_subset_prev b hb fun w _ ↦ (hempty.false w).elim⟩,
        fun x ↦ (hempty.false x.val).elim,
        fun φ _ ↦ by
          let f : H ≃g H.induce Set.univ :=
            { toFun := fun w ↦ ⟨w, Set.mem_univ w⟩
              invFun := Subtype.val
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          have hiso : IsTerminalIso H (Fin.elim0 : Fin 0 → W)
              (H.induce Set.univ) (Fin.elim0 : Fin 0 → (Set.univ : Set W)) f :=
            fun i ↦ Fin.elim0 i
          rw [← models_liftSentence_iff H (Fin.elim0 : Fin 0 → W) φ,
            ← models_liftSentence_iff (H.induce Set.univ)
              (Fin.elim0 : Fin 0 → (Set.univ : Set W)) φ]
          exact models_iff_of_isTerminalIso f hiso (liftSentence 0 φ)⟩
    | succ n ih =>
      intro W _ H m Y σ hn hNH
      by_cases hover : ∃ w : W, 3 * p * pathwidthDelta p q ((σ w).val + 1) < bagCount Y w
      · obtain ⟨U₁, H₁, m₁, Y₁, hlt₁, hle₁, hNH₁, heq₁⟩ :=
          exists_smaller_normalized_equiv hNH q hover
        have hcard₁ : (Set.univ : Set U₁).ncard ≤ n := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
            Subtype.coe_image_univ]
          omega
        obtain ⟨U₂, G', ℓ', X', hle₂, hN', hbc', heq₂⟩ := ih hcard₁ hNH₁
        let U : Set W := (fun u : U₁ ↦ u.val) '' U₂
        let toU₂ (x : U) : U₂ :=
          let u₁ : U₁ := ⟨x.1, (x.2.choose_spec.2 ▸ x.2.choose.2)⟩
          have hu₁ : u₁ = x.2.choose := Subtype.ext x.2.choose_spec.2.symm
          ⟨u₁, hu₁.symm ▸ x.2.choose_spec.1⟩
        let e : U ≃ U₂ :=
          { toFun := toU₂
            invFun := fun y ↦ ⟨y.1.1, y.1, y.2, rfl⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let G'' : _root_.SimpleGraph U := G'.comap e
        let X'' (b : Fin ℓ') : Set U := {x : U | e x ∈ X' b}
        have hN'' : IsNormalizedPathDecomp G'' X'' (fun x ↦ σ x.val) := by
          refine ⟨⟨⟨hN'.isRanked.isPathDecomp.one_le, ?_, ?_, ?_⟩,
            fun b x hx y hy hσ ↦ e.injective (hN'.isRanked.bag_injOn b hx hy hσ)⟩,
            fun x j hxj ↦ ?_,
            fun b hb hsub ↦ hN'.not_subset_prev b hb fun y hy ↦ by
              have hm : e.symm y ∈ X'' b := by simpa [X''] using hy
              simpa [X''] using hsub hm⟩
          · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X'', Set.mem_ofPred_eq]
            exact hN'.isRanked.isPathDecomp.exists_mem_of_vertex (e x)
          · intro x y hadj
            exact hN'.isRanked.isPathDecomp.exists_bag_of_adj hadj
          · intro a b c h1 h2 x hx
            exact hN'.isRanked.isPathDecomp.inter_subset_of_le h1 h2 hx
          · have himg : e '' {z : U | σ z.val = j ∧ ∃ b : Fin ℓ', x ∈ X'' b ∧ z ∈ X'' b} =
                {y : U₂ | σ y.1.1 = j ∧ ∃ b : Fin ℓ', e x ∈ X' b ∧ y ∈ X' b} := by
              ext y; constructor
              · rintro ⟨z, ⟨hσ, b, hx', hz'⟩, rfl⟩; exact ⟨hσ, b, hx', hz'⟩
              · rintro ⟨hσ, b, hx', hy'⟩
                exact ⟨e.symm y, ⟨hσ, b, hx', by simp [X'', hy']⟩, e.apply_symm_apply y⟩
            rw [← Set.ncard_image_of_injective _ e.injective, himg]
            exact hN'.ncard_higher_le (e x) j hxj
        refine ⟨U, G'', ℓ', X'', hle₂.trans hle₁, hN'', fun x ↦ hbc' (e x),
          fun φ hφ ↦ ((heq₁ φ hφ).trans (heq₂ φ hφ)).trans ?_⟩
        let f : G' ≃g G'' :=
          { toEquiv := e.symm
            map_rel_iff' := fun {a b} ↦ by
              change G'.Adj (e (e.symm a)) (e (e.symm b)) ↔ G'.Adj a b; simp }
        have hiso : IsTerminalIso G' (Fin.elim0 : Fin 0 → U₂)
            G'' (Fin.elim0 : Fin 0 → U) f := fun i ↦ Fin.elim0 i
        rw [← models_liftSentence_iff G' (Fin.elim0 : Fin 0 → U₂) φ,
          ← models_liftSentence_iff G'' (Fin.elim0 : Fin 0 → U) φ]
        exact models_iff_of_isTerminalIso f hiso (liftSentence 0 φ)
      · push Not at hover
        refine ⟨Set.univ, H.induce Set.univ, m, fun b ↦ {x | x.val ∈ Y b}, le_rfl, ?_, ?_, ?_⟩
        · refine ⟨⟨⟨hNH.isRanked.isPathDecomp.one_le, ?_, ?_, ?_⟩,
            fun b x hx y hy hσ ↦ Subtype.ext (hNH.isRanked.bag_injOn b hx hy hσ)⟩,
            fun x j hxj ↦ ?_,
            fun b hb hsub ↦ hNH.not_subset_prev b hb fun w hw ↦ @hsub ⟨w, trivial⟩ hw⟩
          · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
            exact hNH.isRanked.isPathDecomp.exists_mem_of_vertex x.val
          · intro x y hadj; exact hNH.isRanked.isPathDecomp.exists_bag_of_adj hadj
          · intro a b c h1 h2 x hx; exact hNH.isRanked.isPathDecomp.inter_subset_of_le h1 h2 hx
          · have hsub_s : Subtype.val ''
                {y : (Set.univ : Set W) | σ y.val = j ∧ ∃ b : Fin m, x.val ∈ Y b ∧ y.val ∈ Y b} ⊆
                {w : W | σ w = j ∧ ∃ b : Fin m, x.val ∈ Y b ∧ w ∈ Y b} := by
              rintro _ ⟨_, h, rfl⟩; exact h
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
            exact (Set.ncard_le_ncard hsub_s (Set.toFinite _)).trans
              (hNH.ncard_higher_le x.val j hxj)
        · intro x
          exact (hover x.val).trans (Nat.mul_le_mul_left (3 * p)
            (pathwidthDelta_mono p q (σ x.val).isLt))
        · intro φ _
          let f : H ≃g H.induce Set.univ :=
            { toFun := fun w ↦ ⟨w, trivial⟩, invFun := Subtype.val
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
          have hiso : IsTerminalIso H (Fin.elim0 : Fin 0 → W)
              (H.induce Set.univ) (Fin.elim0 : Fin 0 → (Set.univ : Set W)) f :=
            fun i ↦ Fin.elim0 i
          rw [← models_liftSentence_iff H (Fin.elim0 : Fin 0 → W) φ,
            ← models_liftSentence_iff (H.induce Set.univ)
              (Fin.elim0 : Fin 0 → (Set.univ : Set W)) φ]
          exact models_iff_of_isTerminalIso f hiso (liftSentence 0 φ)
  have ⟨U, G', ℓ', X', hle, hN', hbc', heq⟩ := hind (Set.univ : Set V).ncard le_rfl hN
  refine ⟨U, G', ℓ', X', hle, hN', hbc', fun x _ ↦ ?_, heq⟩
  have hdeg_le : G'.degree x ≤ p * bagCount X' x := by
    let Bx : Finset (Fin ℓ') := Finset.univ.filter fun b ↦ x ∈ X' b
    let bagFs (b : Fin ℓ') : Finset U := (hN'.isRanked.finite_and_ncard_le b).1.toFinset
    have hsub_n : G'.neighborFinset x ⊆ Bx.biUnion bagFs := fun y hy ↦ by
      obtain ⟨b, hxb, hyb⟩ := hN'.isRanked.isPathDecomp.exists_bag_of_adj
        ((G'.mem_neighborFinset x y).mp hy)
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩,
        (hN'.isRanked.finite_and_ncard_le b).1.mem_toFinset.mpr hyb⟩
    have hBx_eq : Bx.card = bagCount X' x := by
      rw [bagCount_eq_ncard, ← Set.ncard_coe_finset]; congr 1; ext b; simp [Bx]
    calc G'.degree x = (G'.neighborFinset x).card := rfl
      _ ≤ (Bx.biUnion bagFs).card := Finset.card_le_card hsub_n
      _ ≤ ∑ b ∈ Bx, (bagFs b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Bx, p := Finset.sum_le_sum fun b _ ↦ by
          have ⟨hfin, hle_p⟩ := hN'.isRanked.finite_and_ncard_le b
          rwa [← Set.ncard_eq_toFinset_card (X' b) hfin]
      _ = p * bagCount X' x := by simp [hBx_eq, Nat.mul_comm]
  calc G'.degree x ≤ p * bagCount X' x := hdeg_le
    _ ≤ p * (3 * p * pathwidthDelta p q p) := Nat.mul_le_mul_left p (hbc' x)
    _ = 3 * p ^ 2 * pathwidthDelta p q p := by ring

end Papers.arxiv_2210_09899
