module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs
import Papers.arxiv_2208_06689.HCConstructionState
import Papers.arxiv_2208_06689.HCConstructionStep
import Papers.arxiv_2208_06689.HCConstructionInv

/-!
# Limit Forest, Diagonalization, and Necessity of Fullness for `HCOMP`

This module assembles the `HCOMP` diagonalization forest construction from Felix Weilacher,
*Computable vs Descriptive Combinatorics of Local Problems on Trees* (`arXiv:2208.06689`,
Proposition 10 and Claim 11, `main.tex:173-262`):

- constructs the disjoint union `hcLimitGraph` of the per-slice limit forests via Cantor pairing,
- proves computability, true `Δ`-regularity, and acyclicity of `hcLimitGraph`,
- diagonalizes against every computable `P`-coloring to obtain
  `exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull` and `isFull_of_inHCOMP`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Part 1: Computable Limit Forest `hcLimitGraph` -/

/-- Incidence relation on `ℕ × ℕ` for the disjoint union of per-slice limit forests, where
vertices `(t, v)` and edges `(t, e)` are encoded via Cantor pairing `Nat.pair`. -/
private def hcInc {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) (x y : ℕ) : Prop :=
  (Nat.unpair x).1 = (Nat.unpair y).1 ∧
    (Nat.unpair y).2 ∈
      ((sliceState L W (Nat.unpair x).1 ((Nat.unpair x).2 + L.nV)).g.vEdges[(Nat.unpair x).2]?).getD
        []

/-- Decidable boolean version of `hcInc` used to witness computability. -/
private noncomputable def hcIncBool {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (p : ℕ × ℕ) : Bool :=
  ((Nat.unpair p.1).1 == (Nat.unpair p.2).1) &&
    (((sliceState L W (Nat.unpair p.1).1
      ((Nat.unpair p.1).2 + L.nV)).g.vEdges[(Nat.unpair p.1).2]?).getD []).any
      (· == (Nat.unpair p.2).2)

private lemma hcIncBool_eq_true_iff {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (p : ℕ × ℕ) : hcIncBool L W p = true ↔ hcInc L W p.1 p.2 := by
  simp only [hcIncBool, hcInc, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha, fun h ↦ ⟨(Nat.unpair p.2).2, h, rfl⟩⟩

private lemma primrec_list_any_beq : Primrec₂ (fun (l : List ℕ) (a : ℕ) ↦ l.any (· == a)) :=
  hc_primrec_list_any Primrec.fst
    (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂

private lemma computable_hcIncBool {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) :
    Computable (hcIncBool L W) := by
  let hu1 : Primrec (fun p : ℕ × ℕ ↦ Nat.unpair p.1) := Primrec.unpair.comp Primrec.fst
  let hu2 : Primrec (fun p : ℕ × ℕ ↦ Nat.unpair p.2) := Primrec.unpair.comp Primrec.snd
  let ht1 : Primrec (fun p : ℕ × ℕ ↦ (Nat.unpair p.1).1) := Primrec.fst.comp hu1
  let hv1 : Primrec (fun p : ℕ × ℕ ↦ (Nat.unpair p.1).2) := Primrec.snd.comp hu1
  let ht2 : Primrec (fun p : ℕ × ℕ ↦ (Nat.unpair p.2).1) := Primrec.fst.comp hu2
  let he2 : Primrec (fun p : ℕ × ℕ ↦ (Nat.unpair p.2).2) := Primrec.snd.comp hu2
  let hst : Computable (fun p : ℕ × ℕ ↦
      sliceState L W (Nat.unpair p.1).1 ((Nat.unpair p.1).2 + L.nV)) :=
    (computable_sliceState L W).comp ht1.to_comp
      (Primrec.nat_add.comp hv1 (Primrec.const L.nV)).to_comp
  let hvEdges : Computable (fun p : ℕ × ℕ ↦
      ((sliceState L W (Nat.unpair p.1).1
        ((Nat.unpair p.1).2 + L.nV)).g.vEdges[(Nat.unpair p.1).2]?).getD []) :=
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const [])).to_comp.comp
      (Computable.pair
        ((primrec_finGraph_vEdges.comp primrec_sliceState_g).to_comp.comp hst) hv1.to_comp)
  have h1 : Computable (fun p : ℕ × ℕ ↦ (Nat.unpair p.1).1 == (Nat.unpair p.2).1) :=
    (Primrec.beq.comp ht1 ht2).to_comp
  have h2 : Computable (fun p : ℕ × ℕ ↦
      (((sliceState L W (Nat.unpair p.1).1
        ((Nat.unpair p.1).2 + L.nV)).g.vEdges[(Nat.unpair p.1).2]?).getD []).any
        (· == (Nat.unpair p.2).2)) :=
    primrec_list_any_beq.to_comp.comp hvEdges he2.to_comp
  exact Primrec.and.to_comp.comp h1 h2

private lemma nat_pair_right_injective (t : ℕ) : Function.Injective (Nat.pair t) := by
  intro a b h
  have h' := congrArg Nat.unpair h
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
  exact h'.2

private lemma hcInc_iff_stage {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    {t v e m : ℕ} (hv : v < (sliceState L W t m).g.nextV) :
    hcInc L W (Nat.pair t v) (Nat.pair t e) ↔
      e ∈ (sliceState L W t m).g.vEdges[v]'hv := by
  have hv0 := sliceState_v_lt hΔ L W t v
  simp only [hcInc, Nat.unpair_pair, true_and, List.getElem?_eq_getElem hv0, Option.getD_some]
  rcases le_total m (v + L.nV) with hle | hle
  · rw [(sliceState_ext hΔ L W t hle).vEdges_eq v hv]
  · rw [(sliceState_ext hΔ L W t hle).vEdges_eq v hv0]

private lemma hcLimit_endpoints_eq {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (y : {e : ℕ // e ∈ Set.univ}) :
    let t := (Nat.unpair y.1).1
    ∃ u w : ℕ, u ≠ w ∧
      {x : {x : ℕ // x ∈ Set.univ} | hcInc L W x.1 y.1} =
        {⟨Nat.pair t u, Set.mem_univ _⟩, ⟨Nat.pair t w, Set.mem_univ _⟩} := by
  intro t
  let e := (Nat.unpair y.1).2
  let m₁ := e + 2 * L.nV + 1
  let g₁ := (sliceState L W t m₁).g
  obtain ⟨he₁, hsome⟩ := sliceState_e_true hΔ L W t e
  have hval₁ := (sliceState_inv hΔ L W t m₁).valid
  cases hopt : (g₁.eEnds[e]'he₁).2 with
  | none => rw [hopt] at hsome; simp at hsome
  | some w =>
    set u := (g₁.eEnds[e]'he₁).1
    have hu_lt : u < g₁.nextV := hval₁.eEnds_fst_lt e he₁
    have ⟨hw_lt, hwu⟩ := hval₁.eEnds_snd_lt e he₁ w hopt
    have hy_eq : y.1 = Nat.pair t e := (Nat.pair_unpair y.1).symm
    refine ⟨u, w, hwu.symm, ?_⟩
    ext ⟨x, _⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro hinc
      have ht_eq : (Nat.unpair x).1 = t := hinc.1
      set v := (Nat.unpair x).2
      have hx_eq : x = Nat.pair t v := by rw [← ht_eq, Nat.pair_unpair]
      rw [hx_eq, hy_eq] at hinc
      let M := max m₁ (v + L.nV)
      have hext₁ := sliceState_ext hΔ L W t (le_max_left m₁ (v + L.nV))
      have hext₂ := sliceState_ext hΔ L W t (le_max_right m₁ (v + L.nV))
      have hvalM := (sliceState_inv hΔ L W t M).valid
      have hvM : v < (sliceState L W t M).g.nextV :=
        Nat.lt_of_lt_of_le (sliceState_v_lt hΔ L W t v) hext₂.nextV_le
      have heM : e < (sliceState L W t M).g.nextE := Nat.lt_of_lt_of_le he₁ hext₁.nextE_le
      have hv_inc : e ∈ (sliceState L W t M).g.vEdges[v]'hvM :=
        (hcInc_iff_stage hΔ L W hvM).mp hinc
      have h1 : ((sliceState L W t M).g.eEnds[e]'heM).1 = u := hext₁.eEnds_fst_eq e he₁
      have h2 : ((sliceState L W t M).g.eEnds[e]'heM).2 = some w :=
        hext₁.eEnds_snd_mono e he₁ w hopt
      rcases (hvalM.inc_iff v hvM e heM).mp hv_inc with hf | hs
      · left; rw [hx_eq, ← hf, h1]
      · right; rw [h2] at hs; simp only [Option.some.injEq] at hs; rw [hx_eq, hs]
    · rintro (rfl | rfl)
      · rw [hy_eq, hcInc_iff_stage hΔ L W hu_lt]
        exact (hval₁.inc_iff u hu_lt e he₁).mpr (Or.inl rfl)
      · rw [hy_eq, hcInc_iff_stage hΔ L W hw_lt]
        exact (hval₁.inc_iff w hw_lt e he₁).mpr (Or.inr hopt)

/-- The computable truly `Δ`-regular acyclic limit graph `hcLimitGraph hΔ L W` formed by taking
the disjoint union over all codes `t : ℕ` of the stagewise limit forests of `sliceState L W t`. -/
private noncomputable def hcLimitGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ)
    (W : BadWitnessTable L) : ComputableRegGraph Δ where
  V := Set.univ
  E := Set.univ
  graph :=
    { halfEdges := {p | hcInc L W p.1.1 p.2.1}
      incidentEdges_finite := fun x ↦ by
        set t := (Nat.unpair x.1).1
        set v := (Nat.unpair x.1).2
        have hv0 := sliceState_v_lt hΔ L W t v
        let S : Finset ℕ := (((sliceState L W t (v + L.nV)).g.vEdges[v]'hv0).map
          (Nat.pair t)).toFinset
        refine (S.finite_toSet.preimage Subtype.val_injective.injOn).subset fun y hy ↦ ?_
        simp only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset, List.mem_map, S]
        have hy' : hcInc L W x.1 y.1 := hy
        refine ⟨(Nat.unpair y.1).2, ?_, ?_⟩
        · have hmem := hy'.2
          rw [List.getElem?_eq_getElem hv0, Option.getD_some] at hmem
          exact hmem
        · dsimp only [t]; rw [hy'.1, Nat.pair_unpair]
      incidentEdges_ncard := fun x ↦ by
        set t := (Nat.unpair x.1).1
        set v := (Nat.unpair x.1).2
        have hv0 := sliceState_v_lt hΔ L W t v
        have hval0 := (sliceState_inv hΔ L W t (v + L.nV)).valid
        let Lx := (sliceState L W t (v + L.nV)).g.vEdges[v]'hv0
        have himg : Subtype.val '' {y : {e : ℕ // e ∈ Set.univ} | hcInc L W x.1 y.1} =
            ((Lx.map (Nat.pair t)).toFinset : Set ℕ) := by
          ext y
          simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_univ,
            exists_true_left, exists_eq_right, Finset.mem_coe, List.mem_toFinset, List.mem_map,
            hcInc, List.getElem?_eq_getElem hv0, Option.getD_some, Lx, t, v]
          constructor
          · rintro ⟨ht, he⟩; exact ⟨(Nat.unpair y).2, he, by rw [ht, Nat.pair_unpair]⟩
          · rintro ⟨e, he, rfl⟩; simp [he]
        simp only [mem_ofPred_eq]
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup ((hval0.vEdges_nodup v hv0).map (nat_pair_right_injective t)),
          List.length_map, hval0.vEdges_len v hv0]
      endpoints_finite := fun y ↦ by
        obtain ⟨_, _, _, hset⟩ := hcLimit_endpoints_eq hΔ L W y
        simp only [mem_ofPred_eq]
        rw [hset]; exact Set.toFinite _
      endpoints_ncard := fun y ↦ by
        obtain ⟨u, w, huw, hset⟩ := hcLimit_endpoints_eq hΔ L W y
        simp only [mem_ofPred_eq]
        right; rw [hset]
        exact Set.ncard_pair fun h ↦
          huw (nat_pair_right_injective (Nat.unpair y.1).1 (congrArg Subtype.val h))
      unique_edge := fun x z hxz y₁ hy₁ y₂ hy₂ ↦ by
        apply Subtype.ext
        have ht1 : (Nat.unpair x.1).1 = (Nat.unpair y₁.1).1 := hy₁.1.1
        have ht2 : (Nat.unpair x.1).1 = (Nat.unpair y₂.1).1 := hy₂.1.1
        have htz : (Nat.unpair z.1).1 = (Nat.unpair x.1).1 := hy₁.2.1.trans ht1.symm
        set t := (Nat.unpair x.1).1
        set v₁ := (Nat.unpair x.1).2
        set v₂ := (Nat.unpair z.1).2
        set e₁ := (Nat.unpair y₁.1).2
        set e₂ := (Nat.unpair y₂.1).2
        have hx_eq : x.1 = Nat.pair t v₁ := (Nat.pair_unpair x.1).symm
        have hz_eq : z.1 = Nat.pair t v₂ := by rw [← htz, Nat.pair_unpair]
        have hy₁_eq : y₁.1 = Nat.pair t e₁ := by rw [ht1, Nat.pair_unpair]
        have hy₂_eq : y₂.1 = Nat.pair t e₂ := by rw [ht2, Nat.pair_unpair]
        have hv_ne : v₁ ≠ v₂ := fun h ↦ hxz (Subtype.ext (by rw [hx_eq, hz_eq, h]))
        let M := max (v₁ + L.nV) (v₂ + L.nV)
        have hvalM := (sliceState_inv hΔ L W t M).valid
        have hv₁M : v₁ < (sliceState L W t M).g.nextV :=
          Nat.lt_of_lt_of_le (sliceState_v_lt hΔ L W t v₁)
            (sliceState_ext hΔ L W t (le_max_left _ _)).nextV_le
        have hv₂M : v₂ < (sliceState L W t M).g.nextV :=
          Nat.lt_of_lt_of_le (sliceState_v_lt hΔ L W t v₂)
            (sliceState_ext hΔ L W t (le_max_right _ _)).nextV_le
        have h1x := (hcInc_iff_stage hΔ L W hv₁M).mp (by simpa [hx_eq, hy₁_eq] using hy₁.1)
        have h1z := (hcInc_iff_stage hΔ L W hv₂M).mp (by simpa [hz_eq, hy₁_eq] using hy₁.2)
        have h2x := (hcInc_iff_stage hΔ L W hv₁M).mp (by simpa [hx_eq, hy₂_eq] using hy₂.1)
        have h2z := (hcInc_iff_stage hΔ L W hv₂M).mp (by simpa [hz_eq, hy₂_eq] using hy₂.2)
        have he₁M := hvalM.vEdges_lt v₁ hv₁M e₁ h1x
        have he₂M := hvalM.vEdges_lt v₁ hv₁M e₂ h2x
        have hend : ∀ (e : ℕ) (he : e < (sliceState L W t M).g.nextE),
            e ∈ (sliceState L W t M).g.vEdges[v₁]'hv₁M →
            e ∈ (sliceState L W t M).g.vEdges[v₂]'hv₂M →
            (sliceState L W t M).g.eEnds[e]'he = (v₁, some v₂) ∨
              (sliceState L W t M).g.eEnds[e]'he = (v₂, some v₁) := by
          intro e he hmv₁ hmv₂
          rcases (hvalM.inc_iff v₁ hv₁M e he).mp hmv₁ with h1 | h1 <;>
            rcases (hvalM.inc_iff v₂ hv₂M e he).mp hmv₂ with h2 | h2
          · exact (hv_ne (h1.symm.trans h2)).elim
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h2 h1)
          · exact (hv_ne (Option.some.inj (h1.symm.trans h2))).elim
        have heq := hvalM.unique_edge e₁ he₁M e₂ he₂M v₁ v₂ hv_ne
          (hend e₁ he₁M h1x h1z) (hend e₂ he₂M h2x h2z)
        rw [hy₁_eq, hy₂_eq, heq] }
  V_computable := (computablePred_iff_computable_decide (p := (· ∈ Set.univ))).mpr
    (Computable.const true)
  E_computable := (computablePred_iff_computable_decide (p := (· ∈ Set.univ))).mpr
    (Computable.const true)
  inc_computable := by
    classical
    have hcomp : ComputablePred (fun p : ℕ × ℕ ↦ hcInc L W p.1 p.2) := by
      refine (computablePred_iff_computable_decide (p := fun p : ℕ × ℕ ↦ hcInc L W p.1 p.2)).mpr ?_
      exact (computable_hcIncBool L W).of_eq fun p ↦ by
        apply Bool.eq_iff_iff.mpr
        rw [hcIncBool_eq_true_iff, decide_eq_true_eq]
    exact hcomp.of_eq fun _ ↦ by
      simp only [Set.mem_univ, exists_true_left, RegGraph.inc_def, mem_ofPred_eq]

private lemma hcLimitGraph_trulyRegular {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ)
    (W : BadWitnessTable L) : (hcLimitGraph hΔ L W).graph.IsTrulyRegular := by
  rw [RegGraph.isTrulyRegular_iff_no_virtual]
  intro y
  rw [RegGraph.isTrueEdge_iff, RegGraph.endpoints_def]
  obtain ⟨u, w, huw, hset⟩ := hcLimit_endpoints_eq hΔ L W y
  have hcard : {x : {x : ℕ // x ∈ Set.univ} | hcInc L W x.1 y.1}.ncard = 2 := by
    rw [hset]
    exact Set.ncard_pair fun h ↦
      huw (nat_pair_right_injective (Nat.unpair y.1).1 (congrArg Subtype.val h))
  rw [← Set.ncard_eq_toFinset_card _ ((hcLimitGraph hΔ L W).graph.endpoints_finite y)]
  exact hcard

private lemma hcLimitGraph_acyclic {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ)
    (W : BadWitnessTable L) : (hcLimitGraph hΔ L W).graph.IsAcyclic := by
  let G := hcLimitGraph hΔ L W
  change G.graph.IsAcyclic
  rw [RegGraph.isAcyclic_iff]
  intro v c hc
  set t := (Nat.unpair v.1).1
  have hsame_slice_adj : ∀ {a b : {x : ℕ // x ∈ G.V}},
      G.graph.toSimpleGraph.Adj a b → (Nat.unpair a.1).1 = (Nat.unpair b.1).1 := by
    intro a b hab
    obtain ⟨_, y, ha, hb⟩ := (RegGraph.toSimpleGraph_adj _).mp hab
    have ha' : hcInc L W a.1 y.1 := ha
    have hb' : hcInc L W b.1 y.1 := hb
    exact ha'.1.trans hb'.1.symm
  have hsame_slice : ∀ {a b : {x : ℕ // x ∈ G.V}}
      (w : G.graph.toSimpleGraph.Walk a b),
      ∀ u ∈ w.support, (Nat.unpair u.1).1 = (Nat.unpair a.1).1 := by
    intro a b w
    induction w with
    | nil =>
      intro u hu
      exact congrArg (fun z ↦ (Nat.unpair z.1).1) (List.mem_singleton.mp hu)
    | cons hadj rest ih =>
      intro u hu
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · rfl
      · exact (ih u hu').trans (hsame_slice_adj hadj).symm
  let N := c.support.foldl (fun acc (u : {x : ℕ // x ∈ G.V}) ↦ max acc (Nat.unpair u.1).2) 0
  have hle_N : ∀ u ∈ c.support, (Nat.unpair u.1).2 ≤ N := by
    have hgen : ∀ (l : List {x : ℕ // x ∈ G.V}) (acc : ℕ),
        acc ≤ l.foldl (fun a b ↦ max a (Nat.unpair b.1).2) acc ∧
        ∀ u ∈ l, (Nat.unpair u.1).2 ≤ l.foldl (fun a b ↦ max a (Nat.unpair b.1).2) acc := by
      intro l; induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
      | cons a l ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc (Nat.unpair a.1).2)
        exact ⟨le_trans (le_max_left _ _) h1, fun u hu ↦ by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact le_trans (le_max_right _ _) h1
          · exact h2 u hu'⟩
    exact (hgen c.support 0).2
  let M := N + L.nV
  set gM := (sliceState L W t M).g
  have hvalM := (sliceState_inv hΔ L W t M).valid
  have hadj_lift : ∀ {u w : {x : ℕ // x ∈ G.V}}, u ∈ c.support → w ∈ c.support →
      G.graph.toSimpleGraph.Adj u w →
      gM.toSimpleGraph.Adj (Nat.unpair u.1).2 (Nat.unpair w.1).2 := by
    intro u w hu hw hadj
    obtain ⟨hne, y, huy, hwy⟩ := (RegGraph.toSimpleGraph_adj _).mp hadj
    have huy0 : hcInc L W u.1 y.1 := huy
    have hwy0 : hcInc L W w.1 y.1 := hwy
    have htu : (Nat.unpair u.1).1 = t := hsame_slice c u hu
    have htw : (Nat.unpair w.1).1 = t := hsame_slice c w hw
    have hty : (Nat.unpair y.1).1 = t := huy0.1.symm.trans htu
    set vu := (Nat.unpair u.1).2
    set vw := (Nat.unpair w.1).2
    set ey := (Nat.unpair y.1).2
    have hu_eq : u.1 = Nat.pair t vu := by rw [← htu, Nat.pair_unpair]
    have hw_eq : w.1 = Nat.pair t vw := by rw [← htw, Nat.pair_unpair]
    have hy_eq : y.1 = Nat.pair t ey := by rw [← hty, Nat.pair_unpair]
    have hvuM : vu < gM.nextV :=
      Nat.lt_of_lt_of_le (sliceState_v_lt hΔ L W t vu)
        (sliceState_ext hΔ L W t (by have := hle_N u hu; omega : vu + L.nV ≤ M)).nextV_le
    have hvwM : vw < gM.nextV :=
      Nat.lt_of_lt_of_le (sliceState_v_lt hΔ L W t vw)
        (sliceState_ext hΔ L W t (by have := hle_N w hw; omega : vw + L.nV ≤ M)).nextV_le
    have huy' : ey ∈ gM.vEdges[vu]'hvuM :=
      (hcInc_iff_stage hΔ L W hvuM).mp (by simpa [hu_eq, hy_eq] using huy0)
    have hwy' : ey ∈ gM.vEdges[vw]'hvwM :=
      (hcInc_iff_stage hΔ L W hvwM).mp (by simpa [hw_eq, hy_eq] using hwy0)
    have heyM : ey < gM.nextE := hvalM.vEdges_lt vu hvuM ey huy'
    have hne_v : vu ≠ vw := fun h ↦ hne (Subtype.ext (by rw [hu_eq, hw_eq, h]))
    refine (FinGraph.toSimpleGraph_adj gM).mpr ((FinGraph.adj_iff gM).mpr ⟨hne_v, ey, heyM, ?_⟩)
    rcases (hvalM.inc_iff vu hvuM ey heyM).mp huy' with h1 | h1 <;>
      rcases (hvalM.inc_iff vw hvwM ey heyM).mp hwy' with h2 | h2
    · exact (hne_v (h1.symm.trans h2)).elim
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h2 h1)
    · exact (hne_v (Option.some.inj (h1.symm.trans h2))).elim
  let f : {x : ℕ // x ∈ G.V} → ℕ := fun u ↦ (Nat.unpair u.1).2
  let G_sub : SimpleGraph {x : ℕ // x ∈ G.V} := gM.toSimpleGraph.comap f
  have hedge : ∀ e ∈ c.edges, e ∈ G_sub.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      exact hadj_lift (SimpleGraph.Walk.fst_mem_support_of_mem_edges c he)
        (SimpleGraph.Walk.snd_mem_support_of_mem_edges c he)
        (SimpleGraph.Walk.adj_of_mem_edges c he)
  let c_sub := c.transfer G_sub hedge
  have hcyc_sub : c_sub.IsCycle := hc.transfer hedge
  have hsupp_sub : c_sub.support = c.support := SimpleGraph.Walk.support_transfer c hedge
  have hf_inj : ∀ u ∈ c_sub.support, ∀ w ∈ c_sub.support, f u = f w → u = w := by
    intro u hu w hw hfuw
    rw [hsupp_sub] at hu hw
    apply Subtype.ext
    have hfuw' : (Nat.unpair u.1).2 = (Nat.unpair w.1).2 := hfuw
    rw [← Nat.pair_unpair u.1, ← Nat.pair_unpair w.1, hsame_slice c u hu, hsame_slice c w hw,
      hfuw']
  have hcyc_nat : (c_sub.map (SimpleGraph.Hom.comap f gM.toSimpleGraph)).IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_map]
      refine hcyc_sub.edges_nodup.map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have ha₁ := SimpleGraph.Walk.fst_mem_support_of_mem_edges c_sub he₁
          have hb₁ := SimpleGraph.Walk.snd_mem_support_of_mem_edges c_sub he₁
          have ha₂ := SimpleGraph.Walk.fst_mem_support_of_mem_edges c_sub he₂
          have hb₂ := SimpleGraph.Walk.snd_mem_support_of_mem_edges c_sub he₂
          simp only [SimpleGraph.Hom.comap_apply, Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hf_inj a₁ ha₁ a₂ ha₂ h1, hf_inj b₁ hb₁ b₂ hb₂ h2]
          · rw [hf_inj a₁ ha₁ b₂ hb₂ h1, hf_inj b₁ hb₁ a₂ ha₂ h2, Sym2.eq_swap]
    · intro hnil
      have hlen := congrArg SimpleGraph.Walk.length hnil
      rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_nil] at hlen
      cases hsub : c_sub with
      | nil => exact hcyc_sub.ne_nil hsub
      | cons _ _ => rw [hsub, SimpleGraph.Walk.length_cons] at hlen; omega
    · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
      exact hcyc_sub.support_nodup.map_on fun u hu w hw hfuw ↦
        hf_inj u (List.mem_of_mem_tail hu) w (List.mem_of_mem_tail hw) hfuw
  exact hvalM.acyclic _ hcyc_nat

/-! ### Part 2: Empty-Constraint Witness and Computable-Coloring Code -/

/-- A trivial non-full LCL on `Fin 1` with nonempty vertex constraints and empty edge constraints,
used to build an inhabited truly `Δ`-regular acyclic computable graph when `P.V = ∅`. -/
private def emptyEdgeLCL (Δ : ℕ) : LCL Δ (Fin 1) where
  V := {Multiset.replicate Δ (0 : Fin 1)}
  E := ∅
  V_card m hm := by simp only [Set.mem_singleton_iff] at hm; rw [hm, Multiset.card_replicate]
  E_card _ hm := (Set.notMem_empty _ hm).elim

private lemma not_isFull_emptyEdgeLCL {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ IsFull hΔ (emptyEdgeLCL Δ) := by
  rw [isFull_iff]
  rintro ⟨l, V', ⟨m, hmV'⟩, hlf⟩
  obtain ⟨hl1, hsub, hfull⟩ := (isLFullSet_iff ..).mp hlf
  have hm_eq : m = Multiset.replicate Δ (0 : Fin 1) := hsub hmV'
  let c₀ : (regPath hΔ l).HalfEdge → Fin 1 := fun _ ↦ 0
  have hvc : ∀ z : Fin (l + 1), LCL.vertexColors (regPath hΔ l) c₀ z = m := fun z ↦ by
    rw [vertexColors_regPath, hm_eq]
    change (Finset.univ : Finset (Fin Δ)).val.map (fun _ ↦ (0 : Fin 1)) = _
    rw [Multiset.map_const', Finset.card_val, Finset.card_fin]
  obtain ⟨c, _, hcP, _⟩ := hfull l le_rfl c₀ (by rw [hvc 0]; exact hmV')
    (by rw [hvc (Fin.last l)]; exact hmV')
  have h0 : 0 < l := by omega
  have hE := ((emptyEdgeLCL Δ).isColoring_iff _ c).mp hcP |>.2 (Sum.inl ⟨0, h0⟩)
    (⟨0, h0⟩ : Fin l).castSucc (⟨0, h0⟩ : Fin l).succ
    ((regPath_inc_inl hΔ l _ _).mpr (Or.inl rfl))
    ((regPath_inc_inl hΔ l _ _).mpr (Or.inr rfl))
    (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := ⟨0, h0⟩)))
  exact hE

/-- Every computable coloring of a `ComputableRegGraph` into `Λ ≃ Fin q` is computed on incident
half-edges by some partial recursive code `t : ℕ`. -/
private lemma exists_code_of_isComputableColoring {Δ : ℕ} (G : ComputableRegGraph Δ)
    {Λ : Type*} {q : ℕ} (eΛ : Λ ≃ Fin q)
    {c : G.graph.HalfEdge → Λ} (hc : IsComputableColoring G c) :
    ∃ t : ℕ, ∀ (v e : ℕ) (hv : v ∈ G.V) (he : e ∈ G.E) (hinc : G.graph.inc ⟨v, hv⟩ ⟨e, he⟩),
      (Nat.Partrec.Code.ofNatCode t).eval (Nat.pair v e) =
        Part.some (eΛ (c ⟨(⟨v, hv⟩, ⟨e, he⟩), hinc⟩)).val := by
  classical
  let d : Fin q → ℕ × ℕ → Bool := fun i p ↦
    decide (∃ (hv : p.1 ∈ G.V) (he : p.2 ∈ G.E) (hinc : G.graph.inc ⟨p.1, hv⟩ ⟨p.2, he⟩),
      c ⟨(⟨p.1, hv⟩, ⟨p.2, he⟩), hinc⟩ = eΛ.symm i)
  have hd : ∀ i : Fin q, Computable (d i) := fun i ↦
    computablePred_iff_computable_decide.mp ((isComputableColoring_iff G c).mp hc (eΛ.symm i))
  have hfold_comp : ∀ l : List (Fin q),
      Computable (fun m : ℕ ↦
        l.foldr (fun i acc ↦ if d i (Nat.unpair m) then i.val else acc) 0) := by
    intro l
    induction l with
    | nil => exact Computable.const 0
    | cons i l ih =>
      exact (Computable.cond ((hd i).comp Primrec.unpair.to_comp) (Computable.const i.val) ih).of_eq
        fun m ↦ by cases hd' : d i (Nat.unpair m) <;> simp [List.foldr_cons, hd']
  let f : ℕ → ℕ := fun m ↦
    (List.finRange q).foldr (fun i acc ↦ if d i (Nat.unpair m) then i.val else acc) 0
  have hf_comp : Computable f := hfold_comp (List.finRange q)
  have hf_eq : ∀ (v e : ℕ) (hv : v ∈ G.V) (he : e ∈ G.E) (hinc : G.graph.inc ⟨v, hv⟩ ⟨e, he⟩),
      f (Nat.pair v e) = (eΛ (c ⟨(⟨v, hv⟩, ⟨e, he⟩), hinc⟩)).val := by
    intro v e hv he hinc
    set i₀ : Fin q := eΛ (c ⟨(⟨v, hv⟩, ⟨e, he⟩), hinc⟩)
    have hdi : ∀ j : Fin q, d j (v, e) = true ↔ j = i₀ := by
      intro j
      simp only [d, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, _, hcej⟩
        simpa [i₀] using (congrArg eΛ hcej).symm
      · rintro rfl
        exact ⟨hv, he, hinc, by simp [i₀]⟩
    have hgen : ∀ l : List (Fin q), i₀ ∈ l →
        l.foldr (fun i acc ↦ if d i (v, e) then i.val else acc) 0 = i₀.val := by
      intro l hmem
      induction l with
      | nil => simp at hmem
      | cons j l ih =>
        simp only [List.foldr_cons]
        by_cases hj : j = i₀
        · subst hj
          have ht : d i₀ (v, e) = true := (hdi i₀).mpr rfl
          simp [ht]
        · have hfalse : d j (v, e) = false := Bool.eq_false_iff.mpr fun h ↦ hj ((hdi j).mp h)
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          exact ih ((List.mem_cons.mp hmem).resolve_left (Ne.symm hj))
    simpa only [f, Nat.unpair_pair] using hgen (List.finRange q) (List.mem_finRange i₀)
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp (Computable.partrec hf_comp)
  refine ⟨Encodable.encode code, fun v e hv he hinc ↦ ?_⟩
  have hcode' : code.eval (Nat.pair v e) = Part.some (f (Nat.pair v e)) := by
    simpa using congrFun hcode (Nat.pair v e)
  rw [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode, hcode',
    hf_eq v e hv he hinc]

/-! ### Part 3: Diagonalization and Main Theorems -/

/-- In every slice `t`, the interesting-stage trigger can fire at most `L.nV` times, so from some
stage `m₀` onward all stages are uninteresting and `paths` stays constant. -/
private lemma exists_frozen_stage {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      isInteresting L t m (sliceState L W t m) = false ∧
      (sliceState L W t m).paths = (sliceState L W t m₀).paths := by
  let r (m : ℕ) : ℕ := (sliceState L W t m).vPrime.length
  have hr_le : ∀ m, r m ≤ L.nV := fun m ↦ sliceInv_vp_le (sliceState_inv hΔ L W t m)
  have hr_mono : ∀ {a b}, a ≤ b → r a ≤ r b := fun h ↦ sliceState_vp_mono hΔ L W t h
  have hmax : ∀ d m, L.nV - r m ≤ d → ∃ m₀ ≥ m, ∀ k ≥ m₀, r k = r m₀ := by
    intro d
    induction d with
    | zero =>
      intro m hm
      refine ⟨m, le_rfl, fun k hk ↦ ?_⟩
      have h1 := hr_mono hk; have h2 := hr_le k; have h3 := hr_le m; omega
    | succ d ih =>
      intro m hm
      by_cases hall : ∀ k ≥ m, r k = r m
      · exact ⟨m, le_rfl, hall⟩
      · push Not at hall
        obtain ⟨k, hk, hne⟩ := hall
        have hlt : r m < r k := lt_of_le_of_ne (hr_mono hk) (Ne.symm hne)
        have hk_le := hr_le k
        obtain ⟨m₀, hm₀, hconst⟩ := ih k (by omega)
        exact ⟨m₀, le_trans hk hm₀, hconst⟩
  obtain ⟨m₀, _, hconst⟩ := hmax L.nV 0 (by omega)
  have hfalse : ∀ m ≥ m₀, isInteresting L t m (sliceState L W t m) = false := by
    intro m hm
    cases h : isInteresting L t m (sliceState L W t m)
    · rfl
    · have hsucc := sliceState_vp_succ_of_interesting hΔ L W h
      have h1 := hconst m hm
      have h2 := hconst (m + 1) (by omega)
      dsimp only [r] at h1 h2
      omega
  refine ⟨m₀, fun m hm ↦ ⟨hfalse m hm, ?_⟩⟩
  induction hm with
  | refl => rfl
  | @step k hk ih =>
    rw [sliceState_paths_succ_of_not_interesting L W (hfalse k hk), ih]

/-- Proposition 10 and Claim 11 (`main.tex:173-175`, `243-245`): if an LCL `P` on `Δ`-regular
graphs (`Δ ≥ 2`) is not full, then there exists a computable, truly `Δ`-regular, acyclic graph `G`
(a forest) admitting no computable `P`-coloring. -/
theorem exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] {P : LCL Δ Λ}
    (h : ¬ IsFull hΔ P) :
    ∃ G : ComputableRegGraph Δ, G.graph.IsTrulyRegular ∧ G.graph.IsAcyclic ∧
      ¬ ∃ c : G.graph.HalfEdge → Λ, P.IsColoring G.graph c ∧ IsComputableColoring G c := by
  classical
  have := Fintype.ofFinite Λ
  by_cases hVne : P.V.Nonempty
  · obtain ⟨T⟩ := exists_lclTransfer P hVne hΔ
    obtain ⟨W⟩ := exists_badWitnessTable hΔ T h
    let G := hcLimitGraph hΔ T.L W
    refine ⟨G, hcLimitGraph_trulyRegular hΔ T.L W, hcLimitGraph_acyclic hΔ T.L W, ?_⟩
    rintro ⟨c, hcP, hc_comp⟩
    obtain ⟨t, ht_code⟩ := exists_code_of_isComputableColoring G T.eΛ hc_comp
    obtain ⟨m₀, hfrozen⟩ := exists_frozen_stage hΔ T.L W t
    set st₀ := sliceState T.L W t m₀
    have inv₀ := sliceState_inv hΔ T.L W t m₀
    -- Uniform stage `M ≥ m₀` at which `evalCol` has converged on all half-edges of `st₀.g`.
    have hconv_one : ∀ (v : ℕ) (hv : v < st₀.g.nextV) (e : ℕ) (he : e ∈ st₀.g.vEdges[v]'hv),
        ∃ m : ℕ, evalCol T.L.q t m v e =
          some (T.eΛ (c ⟨(⟨Nat.pair t v, trivial⟩, ⟨Nat.pair t e, trivial⟩),
            (hcInc_iff_stage hΔ T.L W hv).mpr he⟩)).val := by
      intro v hv e he
      have hinc : G.graph.inc ⟨Nat.pair t v, trivial⟩ ⟨Nat.pair t e, trivial⟩ :=
        (hcInc_iff_stage hΔ T.L W hv).mpr he
      have hev := ht_code (Nat.pair t v) (Nat.pair t e) trivial trivial hinc
      obtain ⟨m, hm⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.eq_some_iff.mp hev)
      exact ⟨m, evalCol_eq_some_iff.mpr ⟨(T.eΛ _).isLt, hm⟩⟩
    have hconv_list : ∀ (v : ℕ) (hv : v < st₀.g.nextV) (l : List ℕ)
        (hsub : ∀ e ∈ l, e ∈ st₀.g.vEdges[v]'hv),
        ∃ Mv : ℕ, ∀ e (he : e ∈ l),
          evalCol T.L.q t Mv v e =
            some (T.eΛ (c ⟨(⟨Nat.pair t v, trivial⟩, ⟨Nat.pair t e, trivial⟩),
              (hcInc_iff_stage hΔ T.L W hv).mpr (hsub e he)⟩)).val := by
      intro v hv l
      induction l with
      | nil => intro _; exact ⟨0, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons a l ih =>
        intro hsub
        obtain ⟨ma, hma⟩ := hconv_one v hv a (hsub a (List.mem_cons_self ..))
        obtain ⟨ml, hml⟩ := ih (fun e he ↦ hsub e (List.mem_cons_of_mem a he))
        refine ⟨max ma ml, fun e he ↦ ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact evalCol_mono (le_max_left ma ml) hma
        · exact evalCol_mono (le_max_right ma ml) (hml e he')
    have hconv_all : ∀ k ≤ st₀.g.nextV, ∃ M ≥ m₀, ∀ (v : ℕ) (_ : v < k) (hv : v < st₀.g.nextV)
        (e : ℕ) (he : e ∈ st₀.g.vEdges[v]'hv),
        evalCol T.L.q t M v e =
          some (T.eΛ (c ⟨(⟨Nat.pair t v, trivial⟩, ⟨Nat.pair t e, trivial⟩),
            (hcInc_iff_stage hΔ T.L W hv).mpr he⟩)).val := by
      intro k
      induction k with
      | zero => intro _; exact ⟨m₀, le_rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
      | succ k ih =>
        intro hk
        obtain ⟨M₁, hM₁, h1⟩ := ih (by omega)
        have hk_lt : k < st₀.g.nextV := by omega
        obtain ⟨Mk, hMk⟩ := hconv_list k hk_lt (st₀.g.vEdges[k]'hk_lt) (fun _ h ↦ h)
        refine ⟨max M₁ Mk, le_trans hM₁ (le_max_left M₁ Mk), fun v hvk hv e he ↦ ?_⟩
        by_cases hlt : v < k
        · exact evalCol_mono (le_max_left M₁ Mk) (h1 v hlt hv e he)
        · obtain rfl : v = k := by omega
          exact evalCol_mono (le_max_right M₁ Mk) (hMk e he)
    obtain ⟨M, hM_ge, hM_eval⟩ := hconv_all st₀.g.nextV le_rfl
    set stM := sliceState T.L W t M
    have hext : FinGraphExt st₀.g stM.g := sliceState_ext hΔ T.L W t hM_ge
    have hpaths_eq : stM.paths = st₀.paths := (hfrozen M hM_ge).2
    -- Every vertex `v < st₀.g.nextV` receives a valid `vertColorIdx` at stage `M`.
    have hvert_ok : ∀ (v : ℕ) (hv₀ : v < st₀.g.nextV),
        (vertColorIdx T.L t M stM.g v).isSome = true := by
      intro v hv₀
      have hvM : v < stM.g.nextV := Nat.lt_of_lt_of_le hv₀ hext.nextV_le
      have hvEdges_eq : stM.g.vEdges[v]'hvM = st₀.g.vEdges[v]'hv₀ := hext.vEdges_eq v hv₀
      set Lv := st₀.g.vEdges[v]'hv₀
      have hLv_len : Lv.length = Δ := inv₀.valid.vEdges_len v hv₀
      have hLv_nodup : Lv.Nodup := inv₀.valid.vEdges_nodup v hv₀
      have hV_mem : LCL.vertexColors G.graph c ⟨Nat.pair t v, trivial⟩ ∈ P.V :=
        ((P.isColoring_iff G.graph c).mp hcP).1 ⟨Nat.pair t v, trivial⟩
      obtain ⟨cv, hcv_lt, hcv_eq⟩ := (T.mem_V_iff _).mp hV_mem
      have hvc_bij : LCL.vertexColors G.graph c ⟨Nat.pair t v, trivial⟩ =
          (Finset.univ : Finset (Fin Δ)).val.map fun i : Fin Δ ↦
            c ⟨(⟨Nat.pair t v, trivial⟩, ⟨Nat.pair t (Lv[i.val]'(hLv_len.symm ▸ i.isLt)),
              trivial⟩), (hcInc_iff_stage hΔ T.L W hv₀).mpr (List.getElem_mem _)⟩ := by
        refine LCL.vertexColors_eq_map_of_bij G.graph c ⟨Nat.pair t v, trivial⟩
          (fun i : Fin Δ ↦ ⟨Nat.pair t (Lv[i.val]'(hLv_len.symm ▸ i.isLt)), trivial⟩)
          (fun i ↦ (hcInc_iff_stage hΔ T.L W hv₀).mpr (List.getElem_mem _))
          (fun i j h ↦ ?_) (Fintype.card_fin Δ)
        have hval := nat_pair_right_injective t (congrArg Subtype.val h)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hLv_nodup).mp hval)
      have hmap_eq :
          (↑(Lv.map fun e ↦ (evalCol T.L.q t M v e).getD 0) : Multiset ℕ) =
            ↑(T.L.vList[cv]'(T.L.vList_len.symm ▸ hcv_lt)) := by
        rw [← hcv_eq, hvc_bij, Multiset.map_map, Fin.univ_def]
        dsimp only
        rw [Multiset.map_coe]
        congr 1
        apply List.ext_getElem (by simp [hLv_len])
        intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
        have hme : Lv[i]'(by simpa using hi₁) ∈ st₀.g.vEdges[v]'hv₀ := List.getElem_mem _
        rw [hM_eval v hv₀ hv₀ _ hme]
        rfl
      have hperm : ((stM.g.vEdges[v]'hvM).map fun e ↦ (evalCol T.L.q t M v e).getD 0).Perm
          (T.L.vList[cv]'(T.L.vList_len.symm ▸ hcv_lt)) := by
        rw [hvEdges_eq]
        exact Multiset.coe_eq_coe.mp hmap_eq
      have hall_some : ∀ e ∈ stM.g.vEdges[v]'hvM, (evalCol T.L.q t M v e).isSome = true := by
        intro e he
        rw [hvEdges_eq] at he
        rw [hM_eval v hv₀ hv₀ e he]; rfl
      have hidx : vertColorIdx T.L t M stM.g v = some cv :=
        (vertColorIdx_eq_some_iff T.L hvM).mpr ⟨hcv_lt, hall_some, hperm⟩
      rw [hidx]; rfl
    -- Therefore every path in `stM.paths` passes `pathColorOk`, making stage `M` interesting.
    have hint_true : isInteresting T.L t M stM = true := by
      rw [isInteresting_eq_true_iff]
      intro p hp
      rw [hpaths_eq] at hp
      have hvp : ValidPath st₀.g p := inv₀.paths_valid p hp
      rw [pathColorOk_eq_true_iff]
      refine ⟨fun v hv ↦ hvert_ok v (hvp.v_lt v hv), fun j hj ↦ ?_⟩
      have hv1 : j < p.1.length := by rw [hvp.len]; omega
      have hv2 : j + 1 < p.1.length := by rw [hvp.len]; omega
      set v1 := p.1[j]'hv1
      set v2 := p.1[j + 1]'hv2
      set e := p.2[j]'hj
      have hv1_lt : v1 < st₀.g.nextV := hvp.v_lt v1 (List.getElem_mem hv1)
      have hv2_lt : v2 < st₀.g.nextV := hvp.v_lt v2 (List.getElem_mem hv2)
      have he_lt : e < st₀.g.nextE := hvp.e_lt e (List.getElem_mem hj)
      have hne_v : v1 ≠ v2 := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hvp.nodup).mp h; omega
      have hinc_pair : e ∈ st₀.g.vEdges[v1]'hv1_lt ∧ e ∈ st₀.g.vEdges[v2]'hv2_lt := by
        rcases hvp.adj j hj hv1 hv2 he_lt with h1 | h1
        · exact ⟨(inv₀.valid.inc_iff v1 hv1_lt e he_lt).mpr (by rw [h1]; exact Or.inl rfl),
            (inv₀.valid.inc_iff v2 hv2_lt e he_lt).mpr (by rw [h1]; exact Or.inr rfl)⟩
        · exact ⟨(inv₀.valid.inc_iff v1 hv1_lt e he_lt).mpr (by rw [h1]; exact Or.inr rfl),
            (inv₀.valid.inc_iff v2 hv2_lt e he_lt).mpr (by rw [h1]; exact Or.inl rfl)⟩
      have hinc1 : G.graph.inc ⟨Nat.pair t v1, trivial⟩ ⟨Nat.pair t e, trivial⟩ :=
        (hcInc_iff_stage hΔ T.L W hv1_lt).mpr hinc_pair.1
      have hinc2 : G.graph.inc ⟨Nat.pair t v2, trivial⟩ ⟨Nat.pair t e, trivial⟩ :=
        (hcInc_iff_stage hΔ T.L W hv2_lt).mpr hinc_pair.2
      have hE_mem : ({c ⟨(⟨Nat.pair t v1, trivial⟩, ⟨Nat.pair t e, trivial⟩), hinc1⟩,
          c ⟨(⟨Nat.pair t v2, trivial⟩, ⟨Nat.pair t e, trivial⟩), hinc2⟩} : Multiset Λ) ∈ P.E :=
        ((P.isColoring_iff G.graph c).mp hcP).2 ⟨Nat.pair t e, trivial⟩
          ⟨Nat.pair t v1, trivial⟩ ⟨Nat.pair t v2, trivial⟩ hinc1 hinc2
          (fun h ↦ hne_v (nat_pair_right_injective t (congrArg Subtype.val h)))
      simp only [List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem hv2,
        List.getElem?_eq_getElem hj, Option.getD_some]
      exact ⟨_, _, hM_eval v1 hv1_lt hv1_lt e hinc_pair.1,
        hM_eval v2 hv2_lt hv2_lt e hinc_pair.2, (T.edgeOk_iff _ _).mpr hE_mem⟩
    rw [(hfrozen M hM_ge).1] at hint_true
    exact Bool.noConfusion hint_true
  · obtain ⟨T₀⟩ := exists_lclTransfer (emptyEdgeLCL Δ) ⟨Multiset.replicate Δ 0, rfl⟩ hΔ
    obtain ⟨W₀⟩ := exists_badWitnessTable hΔ T₀ (not_isFull_emptyEdgeLCL hΔ)
    let G := hcLimitGraph hΔ T₀.L W₀
    refine ⟨G, hcLimitGraph_trulyRegular hΔ T₀.L W₀, hcLimitGraph_acyclic hΔ T₀.L W₀, ?_⟩
    rintro ⟨c, hcP, _⟩
    exact hVne ⟨LCL.vertexColors G.graph c ⟨0, trivial⟩,
      ((P.isColoring_iff G.graph c).mp hcP).1 ⟨0, trivial⟩⟩

/-- Necessity of fullness for `HCOMP`: every LCL `P` in `HCOMP` on `Δ`-regular graphs (`Δ ≥ 2`)
is full. -/
theorem isFull_of_inHCOMP {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] {P : LCL Δ Λ}
    (h : InHCOMP P) : IsFull hΔ P := by
  have : Fintype Λ := Fintype.ofFinite Λ
  by_contra hnot
  obtain ⟨G, hreg, hacyc, hno⟩ :=
    exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull hΔ hnot
  obtain ⟨c, hc_comp, hcP⟩ :=
    (inHCOMP_iff P).mp h G (G.isHighlyComputable_of_isTrulyRegular hreg) hacyc
  exact hno ⟨c, hcP, hc_comp⟩

end Papers.arxiv_2208_06689
