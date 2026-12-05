module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.TrainAndTrees
public import Papers.arxiv_2204_04185.LowerBounds

import Mathlib.Tactic.Linarith

/-!
# Linear-Depth Centroid Tree Routing (Theorem 3.4)

Formalizes the unconditional linear-depth centroid POP/PUSH tree routing algorithm (`O(n)` swap
depth on every connected `n`-vertex graph with `3 ≤ a` ancillas per vertex) and Theorem 3.4
(`\swap{}n`) of *Quantum Routing with Teleportation* (`arXiv:2204.04185`).

## Main definitions

* `Papers.arxiv_2204_04185.treeRoute`: centroid POP/PUSH recursive swap routing on any rooted
  spanning tree `T : RootedTree G` using 3 ancilla slots (`s_park`, `s_done`, `s_train`) in depth
  `≤ 16 * |V|`, leaving all other ancilla slots pointwise fixed.

## Main results

* `Papers.arxiv_2204_04185.worstSwapRoutingTime_le_mul_card`: **Theorem 3.4** (`\swap{}n`),
  `worstSwapRoutingTime G a ≤ 16 * Fintype.card V` for connected `G` and `3 ≤ a` (with immediate
  corollaries for `worstTeleRoutingTime` and `worstLOCCRoutingTime`).
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### Centroid POP/PUSH Tree Routing and Theorem 3.4 -/

section TreeRouting

universe u

/-- One centroid-splitting pass: routes every token into its target child subtree of a centroid
`T'` (and routes `π⁻¹ T'.root` to `(T'.root, 0)`) in depth `≤ 8 * |V|`, touching only slots
`{0, s_park.succ, s_done.succ, s_train.succ}`. -/
private noncomputable def centroidSplit {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {a : ℕ} (T' : RootedTree H)
    (hcent : ∀ c ∈ T'.children T'.root, 2 * (T'.descendants c).card ≤ Fintype.card W)
    (s_park s_done s_train : Fin a)
    (hpd : s_park ≠ s_done) (hpt : s_park ≠ s_train) (hdt : s_done ≠ s_train)
    (π : Equiv.Perm W) :
    { Q : SwapProtocol H a //
      Q.depth ≤ 8 * Fintype.card W ∧
      (∀ v, (Q.eval (v, 0)).2 = 0) ∧
      (∀ v, π v = T'.root → Q.eval (v, 0) = (T'.root, 0)) ∧
      (∀ c ∈ T'.children T'.root, ∀ v,
        π v ∈ T'.descendants c → (Q.eval (v, 0)).1 ∈ T'.descendants c) ∧
      (∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s_park.succ → k ≠ s_done.succ →
        k ≠ s_train.succ → Q.eval (v, k) = (v, k)) } := by
  classical
  let r : W := T'.root
  let Ch : Finset W := T'.children r
  have hpart_univ : ∀ v : W, v = r ∨ ∃ c ∈ Ch, v ∈ T'.descendants c := by
    intro v
    have hv : v ∈ T'.descendants r := by rw [T'.descendants_root]; exact Finset.mem_univ v
    rw [T'.descendants_eq_insert_biUnion, Finset.mem_insert, Finset.mem_biUnion] at hv
    exact hv
  have hdisj_ch : ∀ c₁ ∈ Ch, ∀ c₂ ∈ Ch, c₁ ≠ c₂ →
      Disjoint (T'.descendants c₁) (T'.descendants c₂) :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ T'.descendants_disjoint_children hc₁ hc₂ hne
  have hr_not_desc : ∀ c ∈ Ch, r ∉ T'.descendants c :=
    fun c hc ↦ T'.root_not_mem_descendants_child hc
  let comp (v : W) : W :=
    if h : ∃ c ∈ Ch, v ∈ T'.descendants c then h.choose else r
  have hcomp_spec : ∀ {v : W}, v ≠ r → comp v ∈ Ch ∧ v ∈ T'.descendants (comp v) := by
    intro v hv
    have hex : ∃ c ∈ Ch, v ∈ T'.descendants c := (hpart_univ v).resolve_left hv
    simp only [comp, hex, ↓reduceDIte]
    exact hex.choose_spec
  have hcomp_eq : ∀ {c : W}, c ∈ Ch → ∀ {v : W}, v ∈ T'.descendants c → comp v = c := by
    intro c hc v hv
    have hvr : v ≠ r := fun h ↦ hr_not_desc c hc (h ▸ hv)
    have hsp := hcomp_spec hvr
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj_ch _ hsp.1 c hc hne) hsp.2 hv
  have hcomp_parent : ∀ {v : W}, v ≠ r → v ≠ comp v →
      T'.parent v ∈ T'.descendants (comp v) := by
    intro v hvr hvc
    have hsp := hcomp_spec hvr
    have hanc := (T'.mem_descendants_iff (comp v) v).mp hsp.2
    rw [T'.ancestors_of_ne hvr, List.mem_cons] at hanc
    exact (T'.mem_descendants_iff _ _).mpr (hanc.resolve_left (Ne.symm hvc))
  let isHome (v : W) : Prop :=
    (v = r ∧ π v = r) ∨ ∃ c ∈ Ch, v ∈ T'.descendants c ∧ π v ∈ T'.descendants c
  let Foreign : Finset W := Finset.univ.filter fun v ↦ ¬isHome v
  let Fc (c : W) : Finset W := (T'.descendants c).filter fun v ↦ π v ∉ T'.descendants c
  have hFc_card : ∀ c ∈ Ch,
      (Fc c).card = (Foreign.filter fun v ↦ π v ∈ T'.descendants c).card := by
    intro c hc
    let D := T'.descendants c
    let InD := Finset.univ.filter fun v : W ↦ π v ∈ D
    have hInD_card : InD.card = D.card := by
      have hbi : InD.image π = D := by
        ext w
        simp only [Finset.mem_image, InD, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ ⟨π.symm w, by simpa using hw, by simp⟩⟩
      rw [← hbi, Finset.card_image_of_injective _ π.injective]
    have hsplit1 : (D.filter fun v ↦ π v ∈ D).card + (Fc c).card = D.card :=
      Finset.card_filter_add_card_filter_not (s := D) (p := fun v ↦ π v ∈ D)
    have hEq_out : (Foreign.filter fun v ↦ π v ∈ D) = InD.filter (fun v ↦ v ∉ D) := by
      ext v
      simp only [Foreign, InD, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hnot, hπv⟩
        refine ⟨hπv, fun hvD ↦ hnot (Or.inr ⟨c, hc, hvD, hπv⟩)⟩
      · rintro ⟨hπv, hvD⟩
        refine ⟨?_, hπv⟩
        rintro (⟨rfl, hπr⟩ | ⟨c', hc', hv', hπv'⟩)
        · exact hr_not_desc c hc (hπr ▸ hπv)
        · have heq : c' = c := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_ch c' hc' c hc hne) hπv' hπv
          exact hvD (by simpa only [D, ← heq] using hv')
    have hEq_in : (InD.filter fun v ↦ v ∈ D) = D.filter (fun v ↦ π v ∈ D) := by
      ext v; simp [InD, and_comm]
    have hsplit2 := Finset.card_filter_add_card_filter_not (s := InD) (p := fun v ↦ v ∈ D)
    rw [hEq_in, ← hEq_out, hInD_card] at hsplit2
    dsimp only [D] at hsplit1 hsplit2
    omega
  -- Step 1: depth-0 local park of home tokens into `s_park.succ`
  let L_park : SwapProtocol H a :=
    SwapProtocol.ofLocal H (fun v ↦ if isHome v then Equiv.swap 0 s_park.succ else 1)
  -- Step 2: parallel `tokenClusterFull` on every child subtree `T'.restrictSubtree c`
  let packSub (c : W) : SwapProtocol (H.induce (T'.descendants c : Set W)) a :=
    (tokenClusterFull (T'.restrictSubtree c) s_train
      (Finset.univ.filter fun u : (T'.descendants c : Set W) ↦ u.1 ∈ Fc c)).1.toSwapProtocol
  have hpackSub_depth : ∀ c ∈ Ch, (packSub c).depth ≤ Fintype.card W := by
    intro c hc
    have h1 := (tokenClusterFull (T'.restrictSubtree c) s_train
      (Finset.univ.filter fun u : (T'.descendants c : Set W) ↦ u.1 ∈ Fc c)).2.2.1
    rw [FullSwapProtocol.depth_toSwapProtocol]
    have hsup : Finset.univ.sup (T'.restrictSubtree c).depth ≤ (T'.descendants c).card := by
      apply Finset.sup_le
      intro u _
      have hlt := (T'.restrictSubtree c).depth_lt_card u
      have hcard : Fintype.card ↥(T'.descendants c : Set W) = (T'.descendants c).card :=
        Fintype.card_ofFinset (T'.descendants c) (fun _ ↦ Finset.mem_coe.symm)
      omega
    have hc2 := hcent c hc
    omega
  have hdisj_set : ∀ c₁ ∈ Ch, ∀ c₂ ∈ Ch, c₁ ≠ c₂ →
      Disjoint (T'.descendants c₁ : Set W) (T'.descendants c₂ : Set W) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact Finset.disjoint_coe.mpr (hdisj_ch c₁ hc₁ c₂ hc₂ hne)
  let P_pack : SwapProtocol H a :=
    SwapProtocol.parallelDisjoint Ch (fun c ↦ (T'.descendants c : Set W)) hdisj_set
      (Fintype.card W) packSub
  have hP_pack_depth : P_pack.depth = Fintype.card W :=
    SwapProtocol.depth_parallelDisjoint _ _ _ _ _
  have hP_pack_slots : ∀ (v : W) (k : Fin (a + 1)), k ≠ 0 → k ≠ s_train.succ →
      P_pack.eval (v, k) = (v, k) := by
    intro v k hk0 hkt
    by_cases hex : ∃ c ∈ Ch, v ∈ T'.descendants c
    · rcases hex with ⟨c, hc, hvc⟩
      rw [SwapProtocol.eval_parallelDisjoint_mem Ch _ hdisj_set _ packSub hpackSub_depth hc hvc k]
      have hfix := (tokenClusterFull (T'.restrictSubtree c) s_train
        (Finset.univ.filter fun u : (T'.descendants c : Set W) ↦ u.1 ∈ Fc c)).2.2.2.1
        ⟨v, hvc⟩ k hk0 hkt
      simp only [packSub, FullSwapProtocol.eval_toSwapProtocol, hfix]
    · push Not at hex
      exact SwapProtocol.eval_parallelDisjoint_other Ch _ hdisj_set _ packSub hex k
  have hP_pack_root : ∀ k : Fin (a + 1), P_pack.eval (r, k) = (r, k) := fun k ↦
    SwapProtocol.eval_parallelDisjoint_other Ch _ hdisj_set _ packSub hr_not_desc k
  -- Upper-closed image `Uc c ⊆ T'.descendants c` of `Fc c` under `P_pack`
  let Uc (c : W) : Finset W := (Fc c).image fun v ↦ (P_pack.eval (v, 0)).1
  have hUc_spec : ∀ c ∈ Ch,
      (∀ v ∈ Fc c, (P_pack.eval (v, 0)).2 = 0 ∧ (P_pack.eval (v, 0)).1 ∈ T'.descendants c) ∧
      Uc c ⊆ T'.descendants c ∧
      (Uc c).card = (Fc c).card ∧
      (∀ u ∈ Uc c, u ≠ c → T'.parent u ∈ Uc c) := by
    intro c hc
    let Msub := Finset.univ.filter fun u : (T'.descendants c : Set W) ↦ u.1 ∈ Fc c
    let tc := tokenClusterFull (T'.restrictSubtree c) s_train Msub
    have hdata : ∀ v ∈ Fc c,
        (P_pack.eval (v, 0)).2 = 0 ∧ (P_pack.eval (v, 0)).1 ∈ T'.descendants c := by
      intro v hv
      have hvc : v ∈ T'.descendants c := (Finset.mem_filter.mp hv).1
      rw [SwapProtocol.eval_parallelDisjoint_mem Ch _ hdisj_set _ packSub hpackSub_depth hc hvc 0]
      have hvsub : (⟨v, hvc⟩ : (T'.descendants c : Set W)) ∈ Msub :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      simp only [packSub, FullSwapProtocol.eval_toSwapProtocol]
      exact ⟨tc.2.2.2.2.1 ⟨v, hvc⟩ hvsub, (tc.1.eval (⟨v, hvc⟩, 0)).1.2⟩
    have hsub : Uc c ⊆ T'.descendants c := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      exact (hdata v hv).2
    have hcard : (Uc c).card = (Fc c).card := by
      refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
      have hp1 : P_pack.eval (v₁, 0) = ((P_pack.eval (v₁, 0)).1, 0) :=
        Prod.ext rfl (hdata v₁ hv₁).1
      have hp2 : P_pack.eval (v₂, 0) = ((P_pack.eval (v₂, 0)).1, 0) :=
        Prod.ext rfl (hdata v₂ hv₂).1
      have hpeq : P_pack.eval (v₁, 0) = P_pack.eval (v₂, 0) := by rw [hp1, hp2, heq]
      exact congrArg Prod.fst (P_pack.eval.injective hpeq)
    have hup : ∀ u ∈ Uc c, u ≠ c → T'.parent u ∈ Uc c := by
      intro u hu huc
      have huD : u ∈ T'.descendants c := hsub hu
      let M'sub := Msub.image fun x ↦ (tc.1.eval (x, 0)).1
      have huM' : (⟨u, huD⟩ : (T'.descendants c : Set W)) ∈ M'sub := by
        rcases Finset.mem_image.mp hu with ⟨v, hv, huv⟩
        have hvc : v ∈ T'.descendants c := (Finset.mem_filter.mp hv).1
        have hev := SwapProtocol.eval_parallelDisjoint_mem Ch _ hdisj_set _ packSub
          hpackSub_depth hc hvc 0
        rw [hev] at huv
        simp only [packSub, FullSwapProtocol.eval_toSwapProtocol] at huv
        refine Finset.mem_image.mpr ⟨⟨v, hvc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
        exact Subtype.ext huv
      have hne_root : (⟨u, huD⟩ : (T'.descendants c : Set W)) ≠ (T'.restrictSubtree c).root := by
        intro h
        have hv' := congrArg Subtype.val h
        rw [T'.restrictSubtree_root_val c] at hv'
        exact huc hv'
      have hpM' := tc.2.2.2.2.2 ⟨u, huD⟩ huM' hne_root
      rcases Finset.mem_image.mp hpM' with ⟨x, hx, hpx⟩
      have hxv : x.1 ∈ Fc c := (Finset.mem_filter.mp hx).2
      have hpar_val : ((T'.restrictSubtree c).parent ⟨u, huD⟩).1 = T'.parent u :=
        T'.restrictSubtree_parent_val c ⟨u, huD⟩ huc
      refine Finset.mem_image.mpr ⟨x.1, hxv, ?_⟩
      rw [SwapProtocol.eval_parallelDisjoint_mem Ch _ hdisj_set _ packSub hpackSub_depth hc x.2 0]
      simp only [packSub, FullSwapProtocol.eval_toSwapProtocol]
      have hx_eq : (⟨x.1, x.2⟩ : (T'.descendants c : Set W)) = x := rfl
      rw [hx_eq, hpx, hpar_val]
    exact ⟨hdata, hsub, hcard, hup⟩
  let U : Finset W := Ch.biUnion Uc
  have hU_inter : ∀ c ∈ Ch, U ∩ T'.descendants c = Uc c := by
    intro c hc
    ext u
    simp only [U, Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨c', hc', hu'⟩, huD⟩
      have huD' : u ∈ T'.descendants c' := (hUc_spec c' hc').2.1 hu'
      have heq : c' = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_ch c' hc' c hc hne) huD' huD
      exact heq ▸ hu'
    · intro hu
      exact ⟨⟨c, hc, hu⟩, (hUc_spec c hc).2.1 hu⟩
  have hU_ne_r : ∀ u ∈ U, u ≠ r := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨c, hc, huc⟩
    exact fun h ↦ hr_not_desc c hc (h ▸ (hUc_spec c hc).2.1 huc)
  have hU_up : ∀ u ∈ U, u ≠ comp u → T'.parent u ∈ U := by
    intro u hu huc
    rcases Finset.mem_biUnion.mp hu with ⟨c, hc, huc'⟩
    have hcu : comp u = c := hcomp_eq hc ((hUc_spec c hc).2.1 huc')
    rw [hcu] at huc
    exact Finset.mem_biUnion.mpr ⟨c, hc, (hUc_spec c hc).2.2.2 u huc' huc⟩
  have hU_card_lt : U.card < Fintype.card W := by
    have hsub : U ⊆ Finset.univ.erase r := fun u hu ↦
      Finset.mem_erase.mpr ⟨hU_ne_r u hu, Finset.mem_univ u⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  -- Step 3: POP/PUSH loop invariant and induction on potential `Φ = 2 * R.card + isSome hold`
  let LoopInv (Q : SwapProtocol H a) (R D : Finset W) (hold : Option W) : Prop :=
    (∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s_park.succ → k ≠ s_done.succ →
      k ≠ s_train.succ → Q.eval (v, k) = (v, k)) ∧
    (∀ v, isHome v → Q.eval (v, 0) = (v, s_park.succ)) ∧
    R ⊆ U ∧ (∀ u ∈ R, u ≠ comp u → T'.parent u ∈ R) ∧
    D ⊆ U ∧ (∀ u ∈ D, u ≠ comp u → T'.parent u ∈ D) ∧
    (∀ x, hold = some x → x ∈ Foreign ∧ Q.eval (x, 0) = (r, 0)) ∧
    (∀ v ∈ Foreign,
      (hold = some v ∧ Q.eval (v, 0) = (r, 0)) ∨
      (π v = r ∧ Q.eval (v, 0) = (r, s_park.succ)) ∨
      (∃ u ∈ R, Q.eval (v, 0) = (u, 0)) ∨
      (∃ u ∈ D, Q.eval (v, 0) = (u, s_done.succ) ∧ π v ∈ T'.descendants (comp u))) ∧
    (∀ u ∈ R, ∃ v ∈ Foreign, Q.eval (v, 0) = (u, 0)) ∧
    (∀ u ∈ D, ∃ v ∈ Foreign, Q.eval (v, 0) = (u, s_done.succ))
  have hsp0 : s_park.succ ≠ 0 := Fin.succ_ne_zero s_park
  have hsd0 : s_done.succ ≠ 0 := Fin.succ_ne_zero s_done
  have hst0 : s_train.succ ≠ 0 := Fin.succ_ne_zero s_train
  have hpd' : s_park.succ ≠ s_done.succ := fun h ↦ hpd (Fin.succ_injective _ h)
  have hpt' : s_park.succ ≠ s_train.succ := fun h ↦ hpt (Fin.succ_injective _ h)
  have hdt' : s_done.succ ≠ s_train.succ := fun h ↦ hdt (Fin.succ_injective _ h)
  have hloop : ∀ (m : ℕ) (Q : SwapProtocol H a) (R D : Finset W) (hold : Option W),
      LoopInv Q R D hold →
      2 * R.card + (if hold.isSome then 1 else 0) ≤ m →
      { Q' : SwapProtocol H a //
        Q'.depth ≤ Q.depth + 3 * m ∧
        LoopInv Q' ∅ U none } := by
    intro m
    induction m with
    | zero =>
      intro Q R D hold hinv hphi
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
      have hhold0 : hold = none := by
        cases hold with
        | none => rfl
        | some _ => simp at hphi
      subst hR0; subst hhold0
      have hDU : D = U := by
        refine Finset.eq_of_subset_of_card_le hinv.2.2.2.2.1 ?_
        have hch_eq : ∀ c ∈ Ch, (D ∩ T'.descendants c).card = (Uc c).card := by
          intro c hc
          have hsub_c : D ∩ T'.descendants c ⊆ Uc c := by
            rw [← hU_inter c hc]; exact Finset.inter_subset_inter_right hinv.2.2.2.2.1
          refine le_antisymm (Finset.card_le_card hsub_c) ?_
          rw [(hUc_spec c hc).2.2.1, hFc_card c hc]
          let S_c := Foreign.filter fun v ↦ π v ∈ T'.descendants c
          have hmap : ∀ v ∈ S_c, (Q.eval (v, 0)).1 ∈ D ∩ T'.descendants c := by
            intro v hv
            obtain ⟨hvF, hvD⟩ := Finset.mem_filter.mp hv
            rcases hinv.2.2.2.2.2.2.2.1 v hvF with
              ⟨h1, _⟩ | ⟨hπr, _⟩ | ⟨u, hu, _⟩ | ⟨u, hu, hloc, hπu⟩
            · simp at h1
            · exact (hr_not_desc c hc (hπr ▸ hvD)).elim
            · simp at hu
            · rw [hloc]
              have hu_ne : u ≠ r := hU_ne_r u (hinv.2.2.2.2.1 hu)
              have hc_eq : comp u = c := by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hdisj_ch _ (hcomp_spec hu_ne).1 c hc hne) hπu hvD
              exact Finset.mem_inter.mpr ⟨hu, hc_eq ▸ (hcomp_spec hu_ne).2⟩
          have hinj : Set.InjOn (fun v ↦ (Q.eval (v, 0)).1) S_c := by
            intro v₁ hv₁ v₂ hv₂ heq
            obtain ⟨hv₁F, hv₁D⟩ := Finset.mem_filter.mp hv₁
            obtain ⟨hv₂F, hv₂D⟩ := Finset.mem_filter.mp hv₂
            have hsnd : ∀ v ∈ Foreign, π v ∈ T'.descendants c →
                (Q.eval (v, 0)).2 = s_done.succ := by
              intro v hvF hvD
              rcases hinv.2.2.2.2.2.2.2.1 v hvF with
                ⟨h1, _⟩ | ⟨hπr, _⟩ | ⟨_, hu, _⟩ | ⟨_, _, hloc, _⟩
              · simp at h1
              · exact (hr_not_desc c hc (hπr ▸ hvD)).elim
              · simp at hu
              · rw [hloc]
            have hpeq : Q.eval (v₁, 0) = Q.eval (v₂, 0) :=
              Prod.ext heq ((hsnd v₁ hv₁F hv₁D).trans (hsnd v₂ hv₂F hv₂D).symm)
            exact congrArg Prod.fst (Q.eval.injective hpeq)
          exact Finset.card_le_card_of_injOn (fun v ↦ (Q.eval (v, 0)).1) hmap hinj
        have hD_bi : D = Ch.biUnion (fun c ↦ D ∩ T'.descendants c) := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro hu
            have hne := hU_ne_r u (hinv.2.2.2.2.1 hu)
            exact ⟨comp u, (hcomp_spec hne).1, hu, (hcomp_spec hne).2⟩
          · rintro ⟨_, _, hu, _⟩; exact hu
        rw [hD_bi, Finset.card_biUnion, Finset.card_biUnion]
        · exact le_of_eq (Finset.sum_congr rfl fun c hc ↦ (hch_eq c hc).symm)
        · intro c₁ hc₁ c₂ hc₂ hne
          exact (hdisj_ch c₁ hc₁ c₂ hc₂ hne).mono
            Finset.inter_subset_right Finset.inter_subset_right
        · intro c₁ hc₁ c₂ hc₂ hne
          exact (hdisj_ch c₁ hc₁ c₂ hc₂ hne).mono (hUc_spec c₁ hc₁).2.1 (hUc_spec c₂ hc₂).2.1
      subst hDU
      exact ⟨Q, by omega, hinv⟩
    | succ m ih =>
      intro Q R D hold hinv hphi
      cases hhold_eq : hold with
      | some x =>
        have hx_spec := hinv.2.2.2.2.2.2.1 x hhold_eq
        by_cases hπx : π x = r
        · -- Case A: `hold = some x`, `π x = r` -> depth-0 local swap `(r, 0) ↔ (r, s_park.succ)`
          let swapR : SwapProtocol H a :=
            SwapProtocol.ofLocal H (fun v ↦ if v = r then Equiv.swap 0 s_park.succ else 1)
          let Q₁ := Q.append swapR
          have hQ₁_depth : Q₁.depth = Q.depth := by simp [Q₁, swapR]
          have hinv₁ : LoopInv Q₁ R D none := by
            refine ⟨?_, ?_, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
              fun _ h ↦ by simp at h, ?_, ?_, ?_⟩
            · intro v k hk0 hkp hkd hkt
              rw [SwapProtocol.eval_append, Equiv.trans_apply, hinv.1 v k hk0 hkp hkd hkt]
              simp only [swapR, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
              split_ifs
              · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkp]
              · rfl
            · intro v hv
              have hvr : v ≠ r := by
                intro hvr; subst hvr
                have hπr : π r = r := by
                  rcases hv with ⟨_, h⟩ | ⟨c, hc, hrc, _⟩
                  · exact h
                  · exact (hr_not_desc c hc hrc).elim
                have hxr : x = r := π.injective (hπx.trans hπr.symm)
                exact (Finset.mem_filter.mp hx_spec.1).2 (hxr ▸ hv)
              rw [SwapProtocol.eval_append, Equiv.trans_apply, hinv.2.1 v hv]
              simp [swapR, hvr]
            · intro v hvF
              by_cases hvx : v = x
              · subst hvx
                right; left
                rw [SwapProtocol.eval_append, Equiv.trans_apply, hx_spec.2]
                exact ⟨hπx, by simp [swapR]⟩
              · rcases hinv.2.2.2.2.2.2.2.1 v hvF with
                  ⟨h1, _⟩ | ⟨hπv, _⟩ | ⟨u, hu, hloc⟩ | ⟨u, hu, hloc, hπu⟩
                · rw [hhold_eq, Option.some.injEq] at h1; exact (hvx h1.symm).elim
                · exact (hvx (π.injective (hπv.trans hπx.symm))).elim
                · right; right; left
                  refine ⟨u, hu, ?_⟩
                  rw [SwapProtocol.eval_append, Equiv.trans_apply, hloc]
                  simp [swapR, hU_ne_r u (hinv.2.2.1 hu)]
                · right; right; right
                  refine ⟨u, hu, ?_, hπu⟩
                  rw [SwapProtocol.eval_append, Equiv.trans_apply, hloc]
                  simp [swapR, hU_ne_r u (hinv.2.2.2.2.1 hu)]
            · intro u hu
              obtain ⟨v, hvF, hloc⟩ := hinv.2.2.2.2.2.2.2.2.1 u hu
              refine ⟨v, hvF, ?_⟩
              rw [SwapProtocol.eval_append, Equiv.trans_apply, hloc]
              simp [swapR, hU_ne_r u (hinv.2.2.1 hu)]
            · intro u hu
              obtain ⟨v, hvF, hloc⟩ := hinv.2.2.2.2.2.2.2.2.2 u hu
              refine ⟨v, hvF, ?_⟩
              rw [SwapProtocol.eval_append, Equiv.trans_apply, hloc]
              simp [swapR, hU_ne_r u (hinv.2.2.2.2.1 hu)]
          have hphi₁ : 2 * R.card + (if (none : Option W).isSome then 1 else 0) ≤ m := by
            simp only [hhold_eq, Option.isSome_some, ↓reduceIte] at hphi
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
          obtain ⟨Q', hQ'd, hQ'inv⟩ := ih Q₁ R D none hinv₁ hphi₁
          exact ⟨Q', by omega, hQ'inv⟩
        · -- Case B: `hold = some x`, `π x ∈ T'.descendants c`: shift down + push `(r,0)↔(c,s_done)`
          let c : W := comp (π x)
          have hc_ch : c ∈ Ch := (hcomp_spec hπx).1
          have hπx_D : π x ∈ T'.descendants c := (hcomp_spec hπx).2
          -- Prove `(Uc c \ (D ∩ T'.descendants c)).Nonempty`
          have hrem_ne : (Uc c \ (D ∩ T'.descendants c)).Nonempty := by
            have hlt : (D ∩ T'.descendants c).card < (Uc c).card := by
              rw [(hUc_spec c hc_ch).2.2.1, hFc_card c hc_ch]
              let S_c := Foreign.filter fun v ↦ π v ∈ T'.descendants c
              let S_set := S_c.filter fun v ↦
                ∃ u ∈ D ∩ T'.descendants c, Q.eval (v, 0) = (u, s_done.succ)
              have hx_in : x ∈ S_c := Finset.mem_filter.mpr ⟨hx_spec.1, hπx_D⟩
              have hx_not : x ∉ S_set := by
                intro hm
                rcases (Finset.mem_filter.mp hm).2 with ⟨u, _, hloc⟩
                rw [hx_spec.2] at hloc
                exact hsd0 (congrArg Prod.snd hloc).symm
              have hcard_lt : S_set.card < S_c.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset _ _, fun heq ↦ hx_not (heq ▸ hx_in)⟩)
              have hcard_eq : (D ∩ T'.descendants c).card ≤ S_set.card := by
                have hmap : ∀ u ∈ D ∩ T'.descendants c,
                    ∃ v ∈ S_set, Q.eval (v, 0) = (u, s_done.succ) := by
                  intro u hu
                  obtain ⟨huD, huDc⟩ := Finset.mem_inter.mp hu
                  obtain ⟨v, hvF, hloc⟩ := hinv.2.2.2.2.2.2.2.2.2 u huD
                  have hπv : π v ∈ T'.descendants c := by
                    rcases hinv.2.2.2.2.2.2.2.1 v hvF with
                      ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨u', _, h0, hπu⟩
                    · rw [hloc] at h0; exact (hsd0 (congrArg Prod.snd h0)).elim
                    · rw [hloc] at h0; exact (hpd' (congrArg Prod.snd h0).symm).elim
                    · rw [hloc] at h0; exact (hsd0 (congrArg Prod.snd h0)).elim
                    · rw [hloc] at h0
                      have huu' : u = u' := congrArg Prod.fst h0
                      rwa [← huu', hcomp_eq hc_ch huDc] at hπu
                  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvF, hπv⟩,
                    ⟨u, hu, hloc⟩⟩, hloc⟩
                let g : W → W := fun u ↦ (Q.eval.symm (u, s_done.succ)).1
                refine Finset.card_le_card_of_injOn g ?_ ?_
                · intro u hu
                  obtain ⟨v, hvS, hloc⟩ := hmap u hu
                  have hgv : g u = v := by
                    change (Q.eval.symm (u, s_done.succ)).1 = v
                    rw [← hloc, Equiv.symm_apply_apply]
                  rwa [hgv]
                · intro u₁ hu₁ u₂ hu₂ heq
                  obtain ⟨v₁, _, hloc₁⟩ := hmap u₁ hu₁
                  obtain ⟨v₂, _, hloc₂⟩ := hmap u₂ hu₂
                  have h1 : g u₁ = v₁ := by
                    change (Q.eval.symm (u₁, s_done.succ)).1 = v₁
                    rw [← hloc₁, Equiv.symm_apply_apply]
                  have h2 : g u₂ = v₂ := by
                    change (Q.eval.symm (u₂, s_done.succ)).1 = v₂
                    rw [← hloc₂, Equiv.symm_apply_apply]
                  have hv12 : v₁ = v₂ := h1.symm.trans (heq.trans h2)
                  rw [hv12] at hloc₁
                  exact congrArg Prod.fst (hloc₁.symm.trans hloc₂)
              exact lt_of_le_of_lt hcard_eq hcard_lt
            exact Finset.sdiff_nonempty.mpr fun hsub ↦
              not_lt_of_ge (Finset.card_le_card hsub) hlt
          -- Pick `z ∈ Uc c \ (D ∩ T'.descendants c)` of minimum depth in `T'`
          have hmin_ex := (Uc c \ (D ∩ T'.descendants c)).exists_min_image T'.depth hrem_ne
          let z : W := hmin_ex.choose
          have hz_mem : z ∈ Uc c \ (D ∩ T'.descendants c) := hmin_ex.choose_spec.1
          have hz_min : ∀ y ∈ Uc c \ (D ∩ T'.descendants c), T'.depth z ≤ T'.depth y :=
            hmin_ex.choose_spec.2
          have hz_Uc : z ∈ Uc c := (Finset.mem_sdiff.mp hz_mem).1
          have hz_not_Dc : z ∉ D ∩ T'.descendants c := (Finset.mem_sdiff.mp hz_mem).2
          have hz_Dc : z ∈ T'.descendants c := (hUc_spec c hc_ch).2.1 hz_Uc
          have hz_U : z ∈ U := Finset.mem_biUnion.mpr ⟨c, hc_ch, hz_Uc⟩
          have hz_not_D : z ∉ D := fun h ↦ hz_not_Dc (Finset.mem_inter.mpr ⟨h, hz_Dc⟩)
          let hTc := T'.restrictSubtree c
          let anc_z : List (T'.descendants c : Set W) := hTc.ancestors ⟨z, hz_Dc⟩
          let p_down : List W := (anc_z.map Subtype.val).reverse
          have hp_nodup : p_down.Nodup :=
            List.nodup_reverse.mpr ((hTc.ancestors_nodup ⟨z, hz_Dc⟩).map Subtype.val_injective)
          have hp_adj : ∀ (i : ℕ) (hi : i + 1 < p_down.length),
              H.Adj (p_down[i]'(by omega)) p_down[i + 1] := by
            refine list_reverse_adj fun i hi ↦ ?_
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact hTc.ancestors_adj ⟨z, hz_Dc⟩ i hi
          have hp_sub_Dc : ∀ w ∈ p_down, w ∈ T'.descendants c := by
            intro w hw
            rw [List.mem_reverse, List.mem_map] at hw
            rcases hw with ⟨u, _, rfl⟩
            exact u.2
          have hp_sub_Uc : ∀ w ∈ p_down, w ∈ Uc c := by
            intro w hw
            rw [List.mem_reverse, List.mem_map] at hw
            rcases hw with ⟨u, hu, rfl⟩
            let Ssub : Finset (T'.descendants c : Set W) :=
              Finset.univ.filter fun y ↦ y.1 ∈ Uc c
            have hcl : ∀ y ∈ Ssub, y ≠ hTc.root → hTc.parent y ∈ Ssub := by
              intro y hy hyr
              have hyne : y.1 ≠ c :=
                fun h ↦ hyr (Subtype.ext (h.trans (T'.restrictSubtree_root_val c).symm))
              have hpv : (hTc.parent y).1 = T'.parent y.1 :=
                T'.restrictSubtree_parent_val c y hyne
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hpv ▸ (hUc_spec c hc_ch).2.2.2 y.1 (Finset.mem_filter.mp hy).2 hyne⟩
            have hzS : (⟨z, hz_Dc⟩ : (T'.descendants c : Set W)) ∈ Ssub :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_Uc⟩
            exact (Finset.mem_filter.mp (hTc.ancestors_subset_upperClosed hcl hzS u hu)).2
          have hp_mem_D_of_ne : ∀ w ∈ p_down, w ≠ z → w ∈ D := by
            intro w hw hwz
            have hw_Uc := hp_sub_Uc w hw
            have hw_Dc := hp_sub_Dc w hw
            have hlt_d : T'.depth w < T'.depth z := by
              rw [List.mem_reverse, List.mem_map] at hw
              rcases hw with ⟨u, hu, rfl⟩
              have hle := hTc.depth_le_of_mem_ancestors hu
              have hne_u : u ≠ ⟨z, hz_Dc⟩ := fun h ↦ hwz (congrArg Subtype.val h)
              have hne_d : hTc.depth u ≠ hTc.depth ⟨z, hz_Dc⟩ := fun h ↦
                hne_u (hTc.eq_of_mem_ancestors_of_depth_eq hu h)
              rw [T'.restrictSubtree_depth c u, T'.restrictSubtree_depth c ⟨z, hz_Dc⟩] at hle hne_d
              dsimp only at hle hne_d
              have hdu : T'.depth c ≤ T'.depth u.1 :=
                T'.depth_le_of_mem_ancestors ((T'.mem_descendants_iff c u.1).mp u.2)
              have hdz : T'.depth c ≤ T'.depth z :=
                T'.depth_le_of_mem_ancestors ((T'.mem_descendants_iff c z).mp hz_Dc)
              omega
            by_contra hwD
            have hmem' : w ∈ Uc c \ (D ∩ T'.descendants c) :=
              Finset.mem_sdiff.mpr ⟨hw_Uc, fun h ↦ hwD (Finset.mem_inter.mp h).1⟩
            exact not_le_of_gt hlt_d (hz_min w hmem')
          have hp_head : p_down.head? = some c := by
            simp only [p_down, anc_z, hTc, List.head?_reverse, List.getLast?_map,
              RootedTree.ancestors_getLast?, Option.map_some, T'.restrictSubtree_root_val c]
          have hp_last : p_down.getLast? = some z := by
            simp only [p_down, anc_z, hTc, List.getLast?_reverse, List.head?_map,
              RootedTree.ancestors_head?, Option.map_some]
          have hp_ne : p_down ≠ [] := by
            intro h; rw [h] at hp_head; simp at hp_head
          have hp_len : 0 < p_down.length := List.length_pos_of_ne_nil hp_ne
          have hp_first : p_down[0]'hp_len = c := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp_len,
              Option.some.injEq] at hp_head
            exact hp_head
          have hp_end : p_down[p_down.length - 1]'(by omega) = z := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
              Option.some.injEq] at hp_last
            exact hp_last
          have hnd_list : ([p_down] : List (List W)).flatten.Nodup := by simpa using hp_nodup
          have hadj_list : ∀ p ∈ ([p_down] : List (List W)),
              ∀ (i : ℕ) (hi : i + 1 < p.length), H.Adj (p[i]'(by omega)) p[i + 1] := by
            intro p hp; rw [List.mem_singleton] at hp; subst hp; exact hp_adj
          let P_shift : SwapProtocol H a :=
            if z = c then SwapProtocol.id H a
            else trainAdvanceSlot H hdt [p_down] hnd_list hadj_list
          have hP_shift_depth : P_shift.depth ≤ 2 := by
            dsimp only [P_shift]
            split_ifs
            · simp
            · rw [trainAdvanceSlot_depth]
          have hP_shift_other_slot : ∀ (w : W) (k : Fin (a + 1)),
              k ≠ s_done.succ → k ≠ s_train.succ → P_shift.eval (w, k) = (w, k) := by
            intro w k hkd hkt
            dsimp only [P_shift]
            split_ifs
            · simp
            · exact trainAdvanceSlot_eval_other_slot H hdt [p_down] hnd_list hadj_list w hkd hkt
          have hP_shift_D : ∀ u ∈ D,
              (∃ u' ∈ (insert z D).erase c,
                P_shift.eval (u, s_done.succ) = (u', s_done.succ) ∧ comp u' = comp u) := by
            intro u huD
            by_cases hzc : z = c
            · have huc : u ≠ c := fun h ↦ hz_not_D (hzc ▸ h ▸ huD)
              refine ⟨u, Finset.mem_erase.mpr ⟨huc, Finset.mem_insert_of_mem huD⟩, ?_, rfl⟩
              simp [P_shift, hzc]
            · by_cases hup : u ∈ p_down
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hup
                have hi_lt : i + 1 < p_down.length := by
                  by_contra hge
                  have hi_eq : i = p_down.length - 1 := by omega
                  subst hi_eq
                  rw [hp_end] at huD
                  exact hz_not_D huD
                have hev : P_shift.eval (p_down[i]'hi, s_done.succ) =
                    (p_down[i + 1]'hi_lt, s_done.succ) := by
                  simp only [P_shift, hzc, ↓reduceIte]
                  exact trainAdvanceSlot_eval_slot H hdt [p_down] hnd_list hadj_list
                    (List.mem_singleton_self _) hi_lt
                have hne_c : p_down[i + 1]'hi_lt ≠ c := by
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hp_nodup).mp (heq.trans hp_first.symm)
                  omega
                have hmem_ins : p_down[i + 1]'hi_lt ∈ insert z D := by
                  by_cases heqz : p_down[i + 1]'hi_lt = z
                  · exact heqz ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hp_mem_D_of_ne _ (List.getElem_mem _) heqz)
                have hcomp_eq' : comp (p_down[i + 1]'hi_lt) = comp (p_down[i]'hi) := by
                  rw [hcomp_eq hc_ch (hp_sub_Dc _ (List.getElem_mem _)),
                    hcomp_eq hc_ch (hp_sub_Dc _ (List.getElem_mem _))]
                exact ⟨p_down[i + 1]'hi_lt, Finset.mem_erase.mpr ⟨hne_c, hmem_ins⟩, hev, hcomp_eq'⟩
              · have huc : u ≠ c := fun h ↦ hup (h ▸ hp_first ▸ List.getElem_mem hp_len)
                refine ⟨u, Finset.mem_erase.mpr ⟨huc, Finset.mem_insert_of_mem huD⟩, ?_, rfl⟩
                simp only [P_shift, hzc, ↓reduceIte]
                exact trainAdvanceSlot_eval_outside H hdt [p_down] hnd_list hadj_list
                  (by simpa using hup) s_done.succ
          have hP_shift_D_surj : ∀ u' ∈ (insert z D).erase c,
              ∃ u ∈ D, P_shift.eval (u, s_done.succ) = (u', s_done.succ) := by
            intro u' hu'
            obtain ⟨hu'c, hu'ins⟩ := Finset.mem_erase.mp hu'
            by_cases hzc : z = c
            · have hu'D : u' ∈ D := (Finset.mem_insert.mp hu'ins).resolve_left (hzc ▸ hu'c)
              exact ⟨u', hu'D, by simp [P_shift, hzc]⟩
            · by_cases hup : u' ∈ p_down
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hup
                have hi_pos : 0 < i := by
                  by_contra h0
                  have hi0 : i = 0 := by omega
                  subst hi0
                  exact hu'c hp_first
                have hprev_ne : p_down[i - 1]'(by omega) ≠ z := by
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hp_nodup).mp (heq.trans hp_end.symm)
                  omega
                have hprev_D : p_down[i - 1]'(by omega) ∈ D :=
                  hp_mem_D_of_ne _ (List.getElem_mem _) hprev_ne
                refine ⟨p_down[i - 1]'(by omega), hprev_D, ?_⟩
                simp only [P_shift, hzc, ↓reduceIte]
                have hev := trainAdvanceSlot_eval_slot H hdt [p_down] hnd_list hadj_list
                  (List.mem_singleton_self _) (i := i - 1) (by omega)
                have hsub : i - 1 + 1 = i := by omega
                simpa only [hsub] using hev
              · have hu'z : u' ≠ z := fun h ↦
                  hup (h ▸ hp_end ▸ List.getElem_mem (by omega : p_down.length - 1 < p_down.length))
                have hu'D : u' ∈ D := (Finset.mem_insert.mp hu'ins).resolve_left hu'z
                refine ⟨u', hu'D, ?_⟩
                simp only [P_shift, hzc, ↓reduceIte]
                exact trainAdvanceSlot_eval_outside H hdt [p_down] hnd_list hadj_list
                  (by simpa using hup) s_done.succ
          have hadj_rc : H.Adj r c := by
            have hc_sp := (T'.mem_children_iff r c).mp hc_ch
            have ha := T'.adj_parent c hc_sp.1
            rw [hc_sp.2] at ha
            exact ha.symm
          let P_push := pushSlotProto H s_done hadj_rc
          let Q₁ := (Q.append P_shift).append P_push
          have hQ₁_depth : Q₁.depth ≤ Q.depth + 3 := by
            simp only [Q₁, P_push, SwapProtocol.depth_append, depth_pushSlotProto]
            omega
          have hD'_sub : insert z D ⊆ U := Finset.insert_subset hz_U hinv.2.2.2.2.1
          have hD'_up : ∀ u ∈ insert z D, u ≠ comp u → T'.parent u ∈ insert z D := by
            intro u hu huc
            rcases Finset.mem_insert.mp hu with rfl | huD
            · have hzc : z ≠ c := by rwa [hcomp_eq hc_ch hz_Dc] at huc
              have hp_Uc : T'.parent z ∈ Uc c := (hUc_spec c hc_ch).2.2.2 z hz_Uc hzc
              have hp_Dc : T'.parent z ∈ T'.descendants c := (hUc_spec c hc_ch).2.1 hp_Uc
              have hp_D : T'.parent z ∈ D := by
                by_contra hnot
                have hmem' : T'.parent z ∈ Uc c \ (D ∩ T'.descendants c) :=
                  Finset.mem_sdiff.mpr ⟨hp_Uc, fun h ↦ hnot (Finset.mem_inter.mp h).1⟩
                have hle := hz_min (T'.parent z) hmem'
                have hdp := T'.depth_parent z (hU_ne_r z hz_U)
                omega
              exact Finset.mem_insert_of_mem hp_D
            · exact Finset.mem_insert_of_mem (hinv.2.2.2.2.2.1 u huD huc)
          have hinv₁ : LoopInv Q₁ R (insert z D) none := by
            refine ⟨?_, ?_, hinv.2.2.1, hinv.2.2.2.1, hD'_sub, hD'_up,
              fun _ h ↦ by simp at h, ?_, ?_, ?_⟩
            · intro v k hk0 hkp hkd hkt
              rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                Equiv.trans_apply, hinv.1 v k hk0 hkp hkd hkt,
                hP_shift_other_slot v k hkd hkt, eval_pushSlotProto]
              exact Equiv.swap_apply_of_ne_of_ne (by simp [hk0]) (by simp [hkd])
            · intro v hv
              rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                Equiv.trans_apply, hinv.2.1 v hv,
                hP_shift_other_slot v s_park.succ hpd' hpt', eval_pushSlotProto]
              exact Equiv.swap_apply_of_ne_of_ne (by simp [hsp0]) (by simp [hpd'])
            · intro v hvF
              by_cases hvx : v = x
              · subst hvx
                right; right; right
                have hc_mem : c ∈ insert z D := by
                  by_cases hzc : z = c
                  · exact hzc ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem
                      (hp_mem_D_of_ne c (hp_first ▸ List.getElem_mem hp_len) (Ne.symm hzc))
                refine ⟨c, hc_mem, ?_, ?_⟩
                · rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                    Equiv.trans_apply, hx_spec.2,
                    hP_shift_other_slot r 0 hsd0.symm hst0.symm, eval_pushSlotProto,
                    Equiv.swap_apply_left]
                · rw [hcomp_eq hc_ch ((T'.mem_descendants_iff c c).mpr (T'.mem_ancestors_self c))]
                  exact hπx_D
              · rcases hinv.2.2.2.2.2.2.2.1 v hvF with
                  ⟨h1, _⟩ | ⟨hπv, hloc⟩ | ⟨u, hu, hloc⟩ | ⟨u, hu, hloc, hπu⟩
                · rw [hhold_eq, Option.some.injEq] at h1; exact (hvx h1.symm).elim
                · right; left
                  refine ⟨hπv, ?_⟩
                  rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                    Equiv.trans_apply, hloc,
                    hP_shift_other_slot r s_park.succ hpd' hpt', eval_pushSlotProto]
                  exact Equiv.swap_apply_of_ne_of_ne (by simp [hsp0]) (by simp [hpd'])
                · right; right; left
                  refine ⟨u, hu, ?_⟩
                  rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                    Equiv.trans_apply, hloc,
                    hP_shift_other_slot u 0 hsd0.symm hst0.symm, eval_pushSlotProto]
                  exact Equiv.swap_apply_of_ne_of_ne (by simp [hU_ne_r u (hinv.2.2.1 hu)])
                    (by simp [hsd0.symm])
                · right; right; right
                  obtain ⟨u', hu'er, hev, hceq⟩ := hP_shift_D u hu
                  obtain ⟨hu'c, hu'ins⟩ := Finset.mem_erase.mp hu'er
                  refine ⟨u', hu'ins, ?_, hceq.symm ▸ hπu⟩
                  rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                    Equiv.trans_apply, hloc, hev, eval_pushSlotProto]
                  exact Equiv.swap_apply_of_ne_of_ne (by simp [hsd0]) (by simp [hu'c])
            · intro u hu
              obtain ⟨v, hvF, hloc⟩ := hinv.2.2.2.2.2.2.2.2.1 u hu
              refine ⟨v, hvF, ?_⟩
              rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                Equiv.trans_apply, hloc,
                hP_shift_other_slot u 0 hsd0.symm hst0.symm, eval_pushSlotProto]
              exact Equiv.swap_apply_of_ne_of_ne (by simp [hU_ne_r u (hinv.2.2.1 hu)])
                (by simp [hsd0.symm])
            · intro u' hu'
              by_cases hu'c : u' = c
              · subst hu'c
                refine ⟨x, hx_spec.1, ?_⟩
                rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                  Equiv.trans_apply, hx_spec.2,
                  hP_shift_other_slot r 0 hsd0.symm hst0.symm, eval_pushSlotProto,
                  Equiv.swap_apply_left]
              · obtain ⟨u, huD, hev⟩ := hP_shift_D_surj u' (Finset.mem_erase.mpr ⟨hu'c, hu'⟩)
                obtain ⟨v, hvF, hloc⟩ := hinv.2.2.2.2.2.2.2.2.2 u huD
                refine ⟨v, hvF, ?_⟩
                rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                  Equiv.trans_apply, hloc, hev, eval_pushSlotProto]
                exact Equiv.swap_apply_of_ne_of_ne (by simp [hsd0]) (by simp [hu'c])
          have hphi₁ : 2 * R.card + (if (none : Option W).isSome then 1 else 0) ≤ m := by
            simp only [hhold_eq, Option.isSome_some, ↓reduceIte] at hphi
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
          obtain ⟨Q', hQ'd, hQ'inv⟩ := ih Q₁ R (insert z D) none hinv₁ hphi₁
          exact ⟨Q', by omega, hQ'inv⟩
      | none =>
        by_cases hRne : R.Nonempty
        · -- Case C: `hold = none`, `R.Nonempty`: pop `(c, 0)` to `(r, 0)`, train up from leaf `w`
          have hmax_ex := R.exists_max_image T'.depth hRne
          let w : W := hmax_ex.choose
          have hwR : w ∈ R := hmax_ex.choose_spec.1
          have hw_max : ∀ y ∈ R, T'.depth y ≤ T'.depth w := hmax_ex.choose_spec.2
          have hwr : w ≠ r := hU_ne_r w (hinv.2.2.1 hwR)
          let c : W := comp w
          have hc_ch : c ∈ Ch := (hcomp_spec hwr).1
          have hw_Dc : w ∈ T'.descendants c := (hcomp_spec hwr).2
          let hTc := T'.restrictSubtree c
          let anc_w : List (T'.descendants c : Set W) := hTc.ancestors ⟨w, hw_Dc⟩
          let p_up : List W := anc_w.map Subtype.val
          have hp_nodup : p_up.Nodup :=
            (hTc.ancestors_nodup ⟨w, hw_Dc⟩).map Subtype.val_injective
          have hp_adj : ∀ (i : ℕ) (hi : i + 1 < p_up.length),
              H.Adj (p_up[i]'(by omega)) p_up[i + 1] := by
            intro i hi
            simp only [p_up, List.length_map] at hi
            simp only [p_up, List.getElem_map]
            exact hTc.ancestors_adj ⟨w, hw_Dc⟩ i hi
          have hp_sub_R : ∀ u ∈ p_up, u ∈ R := by
            intro u hu
            rw [List.mem_map] at hu
            rcases hu with ⟨y, hy, rfl⟩
            let Ssub : Finset (T'.descendants c : Set W) :=
              Finset.univ.filter fun x ↦ x.1 ∈ R
            have hcl : ∀ x ∈ Ssub, x ≠ hTc.root → hTc.parent x ∈ Ssub := by
              intro x hx hxr
              have hxne : x.1 ≠ c :=
                fun h ↦ hxr (Subtype.ext (h.trans (T'.restrictSubtree_root_val c).symm))
              have hpv : (hTc.parent x).1 = T'.parent x.1 :=
                T'.restrictSubtree_parent_val c x hxne
              have hcx : comp x.1 = c := hcomp_eq hc_ch x.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hpv ▸ hinv.2.2.2.1 x.1 (Finset.mem_filter.mp hx).2 (hcx.symm ▸ hxne)⟩
            have hwS : (⟨w, hw_Dc⟩ : (T'.descendants c : Set W)) ∈ Ssub :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR⟩
            exact (Finset.mem_filter.mp (hTc.ancestors_subset_upperClosed hcl hwS y hy)).2
          have hp_head : p_up.head? = some w := by
            simp only [p_up, anc_w, hTc, List.head?_map, RootedTree.ancestors_head?,
              Option.map_some]
          have hp_last : p_up.getLast? = some c := by
            simp only [p_up, anc_w, hTc, List.getLast?_map, RootedTree.ancestors_getLast?,
              Option.map_some, T'.restrictSubtree_root_val c]
          have hp_ne : p_up ≠ [] := fun h ↦ by rw [h] at hp_head; simp at hp_head
          have hp_len : 0 < p_up.length := List.length_pos_of_ne_nil hp_ne
          have hp_first : p_up[0]'hp_len = w := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp_len,
              Option.some.injEq] at hp_head
            exact hp_head
          have hp_end : p_up[p_up.length - 1]'(by omega) = c := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
              Option.some.injEq] at hp_last
            exact hp_last
          have hcR : c ∈ R := hp_sub_R c (hp_end ▸ List.getElem_mem (by omega))
          have hy_ex := hinv.2.2.2.2.2.2.2.2.1 c hcR
          let y : W := hy_ex.choose
          have hyF : y ∈ Foreign := hy_ex.choose_spec.1
          have hy_loc : Q.eval (y, 0) = (c, 0) := hy_ex.choose_spec.2
          have hr_not_p : r ∉ p_up := fun h ↦ hU_ne_r r (hinv.2.2.1 (hp_sub_R r h)) rfl
          have hadj_rc : H.Adj r c := by
            have hc_sp := (T'.mem_children_iff r c).mp hc_ch
            have ha := T'.adj_parent c hc_sp.1
            rw [hc_sp.2] at ha
            exact ha.symm
          let P_edge := edgeSwapProto H a hadj_rc
          have hnd_list : ([p_up] : List (List W)).flatten.Nodup := by simpa using hp_nodup
          have hadj_list : ∀ p ∈ ([p_up] : List (List W)),
              ∀ (i : ℕ) (hi : i + 1 < p.length), H.Adj (p[i]'(by omega)) p[i + 1] := by
            intro p hp; rw [List.mem_singleton] at hp; subst hp; exact hp_adj
          let P_up : SwapProtocol H a :=
            if w = c then SwapProtocol.id H a
            else (trainAdvanceFull H s_train [p_up] hnd_list hadj_list).toSwapProtocol
          have hP_up_depth : P_up.depth ≤ 2 := by
            dsimp only [P_up]
            split_ifs
            · simp
            · rw [FullSwapProtocol.depth_toSwapProtocol, trainAdvanceFull_interDepth]
          have hP_up_other_slot : ∀ (v : W) (k : Fin (a + 1)),
              k ≠ 0 → k ≠ s_train.succ → P_up.eval (v, k) = (v, k) := by
            intro v k hk0 hkt
            dsimp only [P_up]
            split_ifs
            · simp
            · rw [FullSwapProtocol.eval_toSwapProtocol]
              exact trainAdvanceFull_eval_other_slot H s_train [p_up] hnd_list hadj_list v hk0 hkt
          have hP_up_out : ∀ {v : W}, v ∉ p_up → ∀ k : Fin (a + 1), P_up.eval (v, k) = (v, k) := by
            intro v hv k
            dsimp only [P_up]
            split_ifs
            · simp
            · rw [FullSwapProtocol.eval_toSwapProtocol]
              exact trainAdvanceFull_eval_outside H s_train [p_up] hnd_list hadj_list
                (by simpa using hv) k
          have hP_up_R : ∀ u ∈ R, u ≠ c →
              ∃ u' ∈ R.erase w, P_up.eval (u, 0) = (u', 0) := by
            intro u huR huc
            by_cases hwc : w = c
            · exact ⟨u, Finset.mem_erase.mpr ⟨hwc ▸ huc, huR⟩, by simp [P_up, hwc]⟩
            · by_cases hup : u ∈ p_up
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hup
                have hi_lt : i + 1 < p_up.length := by
                  by_contra hge
                  have hi_eq : i = p_up.length - 1 := by omega
                  subst hi_eq
                  exact huc hp_end
                have hev : P_up.eval (p_up[i]'hi, 0) = (p_up[i + 1]'hi_lt, 0) := by
                  simp only [P_up, hwc, ↓reduceIte, FullSwapProtocol.eval_toSwapProtocol]
                  exact trainAdvanceFull_eval_data H s_train [p_up] hnd_list hadj_list
                    (List.mem_singleton_self _) hi_lt
                have hne_w : p_up[i + 1]'hi_lt ≠ w := by
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hp_nodup).mp (heq.trans hp_first.symm)
                  omega
                exact ⟨p_up[i + 1]'hi_lt,
                  Finset.mem_erase.mpr ⟨hne_w, hp_sub_R _ (List.getElem_mem _)⟩, hev⟩
              · have huw : u ≠ w := fun h ↦ hup (h ▸ hp_first ▸ List.getElem_mem hp_len)
                exact ⟨u, Finset.mem_erase.mpr ⟨huw, huR⟩, hP_up_out hup 0⟩
          have hP_up_R_surj : ∀ u' ∈ R.erase w,
              ∃ u ∈ R, u ≠ c ∧ P_up.eval (u, 0) = (u', 0) := by
            intro u' hu'
            obtain ⟨hu'w, hu'R⟩ := Finset.mem_erase.mp hu'
            by_cases hwc : w = c
            · exact ⟨u', hu'R, hwc ▸ hu'w, by simp [P_up, hwc]⟩
            · by_cases hup : u' ∈ p_up
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hup
                have hi_pos : 0 < i := by
                  by_contra h0
                  have hi0 : i = 0 := by omega
                  subst hi0
                  exact hu'w hp_first
                have hprev_ne : p_up[i - 1]'(by omega) ≠ c := by
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hp_nodup).mp (heq.trans hp_end.symm)
                  omega
                refine ⟨p_up[i - 1]'(by omega), hp_sub_R _ (List.getElem_mem _), hprev_ne, ?_⟩
                simp only [P_up, hwc, ↓reduceIte, FullSwapProtocol.eval_toSwapProtocol]
                have hev := trainAdvanceFull_eval_data H s_train [p_up] hnd_list hadj_list
                  (List.mem_singleton_self _) (i := i - 1) (by omega)
                have hsub : i - 1 + 1 = i := by omega
                simpa only [hsub] using hev
              · have hu'c : u' ≠ c := fun h ↦
                  hup (h ▸ hp_end ▸ List.getElem_mem (by omega : p_up.length - 1 < p_up.length))
                exact ⟨u', hu'R, hu'c, hP_up_out hup 0⟩
          let Q₁ := (Q.append P_edge).append P_up
          have hQ₁_depth : Q₁.depth ≤ Q.depth + 3 := by
            simp only [Q₁, P_edge, SwapProtocol.depth_append, depth_edgeSwapProto]
            omega
          have hR'_up : ∀ u ∈ R.erase w, u ≠ comp u → T'.parent u ∈ R.erase w := by
            intro u hu huc
            obtain ⟨_, huR⟩ := Finset.mem_erase.mp hu
            have hpR := hinv.2.2.2.1 u huR huc
            have hne_w : T'.parent u ≠ w := by
              intro hpw
              have hle := hw_max u huR
              have hdp := T'.depth_parent u (hU_ne_r u (hinv.2.2.1 huR))
              rw [hpw] at hdp
              omega
            exact Finset.mem_erase.mpr ⟨hne_w, hpR⟩
          have hy_Q₁ : Q₁.eval (y, 0) = (r, 0) := by
            rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
              Equiv.trans_apply, hy_loc, eval_edgeSwapProto, Equiv.swap_apply_right,
              hP_up_out hr_not_p 0]
          have hinv₁ : LoopInv Q₁ (R.erase w) D (some y) := by
            refine ⟨?_, ?_, (Finset.erase_subset w R).trans hinv.2.2.1, hR'_up,
              hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
            · intro v k hk0 hkp hkd hkt
              rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                Equiv.trans_apply, hinv.1 v k hk0 hkp hkd hkt, eval_edgeSwapProto,
                Equiv.swap_apply_of_ne_of_ne (by simp [hk0]) (by simp [hk0]),
                hP_up_other_slot v k hk0 hkt]
            · intro v hv
              rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                Equiv.trans_apply, hinv.2.1 v hv, eval_edgeSwapProto,
                Equiv.swap_apply_of_ne_of_ne (by simp [hsp0]) (by simp [hsp0]),
                hP_up_other_slot v s_park.succ hsp0 hpt']
            · intro z hz
              rw [Option.some.injEq] at hz; subst hz
              exact ⟨hyF, hy_Q₁⟩
            · intro v hvF
              by_cases hvy : v = y
              · subst hvy; left; exact ⟨rfl, hy_Q₁⟩
              · rcases hinv.2.2.2.2.2.2.2.1 v hvF with
                  ⟨h1, _⟩ | ⟨hπv, hloc⟩ | ⟨u, hu, hloc⟩ | ⟨u, hu, hloc, hπu⟩
                · rw [hhold_eq] at h1; simp at h1
                · right; left
                  refine ⟨hπv, ?_⟩
                  rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                    Equiv.trans_apply, hloc, eval_edgeSwapProto,
                    Equiv.swap_apply_of_ne_of_ne (by simp [hsp0]) (by simp [hsp0]),
                    hP_up_other_slot r s_park.succ hsp0 hpt']
                · have huc : u ≠ c := fun h ↦
                    hvy (congrArg Prod.fst (Q.eval.injective (hloc.trans (h ▸ hy_loc.symm))))
                  obtain ⟨u', hu', hev⟩ := hP_up_R u hu huc
                  right; right; left
                  refine ⟨u', hu', ?_⟩
                  rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                    Equiv.trans_apply, hloc, eval_edgeSwapProto,
                    Equiv.swap_apply_of_ne_of_ne (by simp [hU_ne_r u (hinv.2.2.1 hu)])
                      (by simp [huc]), hev]
                · right; right; right
                  refine ⟨u, hu, ?_, hπu⟩
                  rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                    Equiv.trans_apply, hloc, eval_edgeSwapProto,
                    Equiv.swap_apply_of_ne_of_ne (by simp [hsd0]) (by simp [hsd0]),
                    hP_up_other_slot u s_done.succ hsd0 hdt']
            · intro u' hu'
              obtain ⟨u, huR, huc, hev⟩ := hP_up_R_surj u' hu'
              obtain ⟨v, hvF, hloc⟩ := hinv.2.2.2.2.2.2.2.2.1 u huR
              refine ⟨v, hvF, ?_⟩
              rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                Equiv.trans_apply, hloc, eval_edgeSwapProto,
                Equiv.swap_apply_of_ne_of_ne (by simp [hU_ne_r u (hinv.2.2.1 huR)])
                  (by simp [huc]), hev]
            · intro u huD
              obtain ⟨v, hvF, hloc⟩ := hinv.2.2.2.2.2.2.2.2.2 u huD
              refine ⟨v, hvF, ?_⟩
              rw [SwapProtocol.eval_append, SwapProtocol.eval_append, Equiv.trans_apply,
                Equiv.trans_apply, hloc, eval_edgeSwapProto,
                Equiv.swap_apply_of_ne_of_ne (by simp [hsd0]) (by simp [hsd0]),
                hP_up_other_slot u s_done.succ hsd0 hdt']
          have hphi₁ : 2 * (R.erase w).card + (if (some y).isSome then 1 else 0) ≤ m := by
            have hcer := Finset.card_erase_of_mem hwR
            have hpos := Finset.card_pos.mpr hRne
            simp only [hhold_eq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hphi
            simp only [Option.isSome_some, ↓reduceIte]
            omega
          obtain ⟨Q', hQ'd, hQ'inv⟩ := ih Q₁ (R.erase w) D (some y) hinv₁ hphi₁
          exact ⟨Q', by omega, hQ'inv⟩
        · -- `hold = none` and `R = ∅`: potential is 0 ≤ m, apply `ih` directly
          have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
          have hphi₁ : 2 * R.card + (if hold.isSome then 1 else 0) ≤ m := by
            rw [hR0, hhold_eq]; simp
          obtain ⟨Q', hQ'd, hQ'inv⟩ := ih Q R D hold hinv hphi₁
          exact ⟨Q', by omega, hQ'inv⟩
  -- Build initial state `Q₀ = L_park.append P_pack`
  let Q₀ : SwapProtocol H a := L_park.append P_pack
  let hold₀ : Option W := if r ∈ Foreign then some r else none
  have hinv₀ : LoopInv Q₀ U ∅ hold₀ := by
    refine ⟨?_, ?_, Finset.Subset.refl _, hU_up, Finset.empty_subset _, fun _ h ↦ by simp at h,
      ?_, ?_, ?_, fun _ h ↦ by simp at h⟩
    · intro v k hk0 hkp hkd hkt
      rw [SwapProtocol.eval_append, Equiv.trans_apply]
      have hL : L_park.eval (v, k) = (v, k) := by
        simp only [L_park, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
        split_ifs
        · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkp]
        · rfl
      rw [hL, hP_pack_slots v k hk0 hkt]
    · intro v hv
      rw [SwapProtocol.eval_append, Equiv.trans_apply]
      have hL : L_park.eval (v, 0) = (v, s_park.succ) := by simp [L_park, hv]
      rw [hL, hP_pack_slots v s_park.succ hsp0 hpt']
    · intro x hx
      dsimp only [hold₀] at hx
      split_ifs at hx with hrF
      · rw [Option.some.injEq] at hx; subst hx
        have hnotH : ¬isHome r := (Finset.mem_filter.mp hrF).2
        refine ⟨hrF, ?_⟩
        rw [SwapProtocol.eval_append, Equiv.trans_apply]
        have hL : L_park.eval (r, 0) = (r, 0) := by simp [L_park, hnotH]
        rw [hL, hP_pack_root 0]
    · intro v hvF
      have hnotH : ¬isHome v := (Finset.mem_filter.mp hvF).2
      have hL : L_park.eval (v, 0) = (v, 0) := by simp [L_park, hnotH]
      by_cases hvr : v = r
      · subst hvr
        left
        refine ⟨by simp [hold₀, hvF], ?_⟩
        rw [SwapProtocol.eval_append, Equiv.trans_apply, hL, hP_pack_root 0]
      · right; right; left
        have hsp := hcomp_spec hvr
        have hvFc : v ∈ Fc (comp v) := Finset.mem_filter.mpr
          ⟨hsp.2, fun hπ ↦ hnotH (Or.inr ⟨comp v, hsp.1, hsp.2, hπ⟩)⟩
        have huUc : (P_pack.eval (v, 0)).1 ∈ Uc (comp v) := Finset.mem_image.mpr ⟨v, hvFc, rfl⟩
        refine ⟨(P_pack.eval (v, 0)).1, Finset.mem_biUnion.mpr ⟨comp v, hsp.1, huUc⟩, ?_⟩
        rw [SwapProtocol.eval_append, Equiv.trans_apply, hL]
        exact Prod.ext rfl ((hUc_spec (comp v) hsp.1).1 v hvFc).1
    · intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨c, hc, huUc⟩
      rcases Finset.mem_image.mp huUc with ⟨v, hvFc, rfl⟩
      have hv_sp := Finset.mem_filter.mp hvFc
      have hvF : v ∈ Foreign := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro (⟨rfl, _⟩ | ⟨c', hc', hv', hπ'⟩)
        · exact hr_not_desc c hc hv_sp.1
        · have heq : c' = c := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_ch c' hc' c hc hne) hv' hv_sp.1
          exact hv_sp.2 (heq ▸ hπ')
      have hnotH : ¬isHome v := (Finset.mem_filter.mp hvF).2
      refine ⟨v, hvF, ?_⟩
      rw [SwapProtocol.eval_append, Equiv.trans_apply]
      have hL : L_park.eval (v, 0) = (v, 0) := by simp [L_park, hnotH]
      rw [hL]
      exact Prod.ext rfl ((hUc_spec c hc).1 v hvFc).1
  have hphi₀ : 2 * U.card + (if hold₀.isSome then 1 else 0) ≤ 2 * Fintype.card W := by
    split_ifs <;> omega
  obtain ⟨Q_mid, hQ_mid_depth, hinv_mid⟩ :=
    hloop (2 * Fintype.card W) Q₀ U ∅ hold₀ hinv₀ hphi₀
  -- Step 4: swap `s_done` to slot `0` on `U`, run `P_pack.reverse`, unpark `s_park` on home ∪ {r}
  let L_done : SwapProtocol H a :=
    SwapProtocol.ofLocal H (fun v ↦ if v ∈ U then Equiv.swap 0 s_done.succ else 1)
  let L_unpark : SwapProtocol H a :=
    SwapProtocol.ofLocal H (fun v ↦ if isHome v ∨ v = r then Equiv.swap 0 s_park.succ else 1)
  let Q_fin := ((Q_mid.append L_done).append P_pack.reverse).append L_unpark
  have hQ_fin_depth : Q_fin.depth ≤ 8 * Fintype.card W := by
    have hQ₀_d : Q₀.depth = Fintype.card W := by simp [Q₀, L_park, hP_pack_depth]
    simp only [Q_fin, SwapProtocol.depth_append, SwapProtocol.depth_reverse,
      L_done, L_unpark, SwapProtocol.depth_ofLocal, hP_pack_depth]
    omega
  have hP_pack_rev_slots : ∀ (v : W) (k : Fin (a + 1)), k ≠ 0 → k ≠ s_train.succ →
      P_pack.reverse.eval (v, k) = (v, k) := by
    intro v k hk0 hkt
    rw [SwapProtocol.eval_reverse]
    exact P_pack.eval.symm_apply_eq.mpr (hP_pack_slots v k hk0 hkt).symm
  have hP_pack_rev_root : ∀ k : Fin (a + 1), P_pack.reverse.eval (r, k) = (r, k) := by
    intro k
    rw [SwapProtocol.eval_reverse]
    exact P_pack.eval.symm_apply_eq.mpr (hP_pack_root k).symm
  have hQ_fin_eval : ∀ v : W,
      (π v = r → Q_fin.eval (v, 0) = (r, 0)) ∧
      (∀ c ∈ Ch, π v ∈ T'.descendants c →
        (Q_fin.eval (v, 0)).2 = 0 ∧ (Q_fin.eval (v, 0)).1 ∈ T'.descendants c) := by
    intro v
    by_cases hvH : isHome v
    · have hloc := hinv_mid.2.1 v hvH
      have hld : L_done.eval (v, s_park.succ) = (v, s_park.succ) := by
        simp only [L_done, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
        split_ifs
        · simp [Equiv.swap_apply_of_ne_of_ne hsp0 hpd']
        · rfl
      have hrev := hP_pack_rev_slots v s_park.succ hsp0 hpt'
      have hunp : L_unpark.eval (v, s_park.succ) = (v, 0) := by
        simp [L_unpark, hvH]
      have hfin : Q_fin.eval (v, 0) = (v, 0) := by
        simp only [Q_fin, SwapProtocol.eval_append, Equiv.trans_apply, hloc, hld, hrev, hunp]
      refine ⟨fun hπr ↦ ?_, fun c hc hπc ↦ ?_⟩
      · rcases hvH with ⟨rfl, _⟩ | ⟨c, hc, _, hπc⟩
        · exact hfin
        · exact (hr_not_desc c hc (hπr ▸ hπc)).elim
      · rcases hvH with ⟨rfl, hπr⟩ | ⟨c', hc', hv', hπc'⟩
        · exact (hr_not_desc c hc (hπr ▸ hπc)).elim
        · have heq : c' = c := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_ch c' hc' c hc hne) hπc' hπc
          rw [hfin]
          exact ⟨rfl, heq ▸ hv'⟩
    · have hvF : v ∈ Foreign := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvH⟩
      rcases hinv_mid.2.2.2.2.2.2.2.1 v hvF with
        ⟨h1, _⟩ | ⟨hπr, hloc⟩ | ⟨_, hu, _⟩ | ⟨u, huU, hloc, hπu⟩
      · simp at h1
      · have hr_not_U : r ∉ U := fun h ↦ hU_ne_r r h rfl
        have hld : L_done.eval (r, s_park.succ) = (r, s_park.succ) := by
          simp [L_done, hr_not_U]
        have hfin : Q_fin.eval (v, 0) = (r, 0) := by
          simp only [Q_fin, SwapProtocol.eval_append, Equiv.trans_apply, hloc, hld,
            hP_pack_rev_root, L_unpark, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply,
            or_true, ↓reduceIte, Equiv.swap_apply_right]
        exact ⟨fun _ ↦ hfin, fun c hc hπc ↦ (hr_not_desc c hc (hπr ▸ hπc)).elim⟩
      · simp at hu
      · have hu_ne : u ≠ r := hU_ne_r u huU
        let c := comp u
        have hc_ch : c ∈ Ch := (hcomp_spec hu_ne).1
        have huUc : u ∈ Uc c := by
          rw [← hU_inter c hc_ch]
          exact Finset.mem_inter.mpr ⟨huU, (hcomp_spec hu_ne).2⟩
        rcases Finset.mem_image.mp huUc with ⟨w, hwFc, hwu⟩
        have hPw : P_pack.eval (w, 0) = (u, 0) :=
          Prod.ext hwu ((hUc_spec c hc_ch).1 w hwFc).1
        have hrev : P_pack.reverse.eval (u, 0) = (w, 0) := by
          rw [SwapProtocol.eval_reverse]
          exact P_pack.eval.symm_apply_eq.mpr hPw.symm
        have hw_not_home : ¬(isHome w ∨ w = r) := by
          have hwsp := Finset.mem_filter.mp hwFc
          rintro ((⟨rfl, _⟩ | ⟨c', hc', hw', hπ'⟩) | rfl)
          · exact hr_not_desc c hc_ch hwsp.1
          · have heq : c' = c := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_ch c' hc' c hc_ch hne) hw' hwsp.1
            exact hwsp.2 (heq ▸ hπ')
          · exact hr_not_desc c hc_ch hwsp.1
        have hfin : Q_fin.eval (v, 0) = (w, 0) := by
          simp only [Q_fin, SwapProtocol.eval_append, Equiv.trans_apply, hloc, L_done,
            SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply, huU, ↓reduceIte,
            Equiv.swap_apply_right, hrev, L_unpark, hw_not_home, Equiv.Perm.one_apply]
        refine ⟨fun hπr ↦ (hr_not_desc c hc_ch (hπr ▸ hπu)).elim, fun c' hc' hπc' ↦ ?_⟩
        have heq : c = c' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj_ch c hc_ch c' hc' hne) hπu hπc'
        rw [hfin]
        exact ⟨rfl, heq ▸ (Finset.mem_filter.mp hwFc).1⟩
  refine ⟨Q_fin, hQ_fin_depth, ?_, fun v hπr ↦ (hQ_fin_eval v).1 hπr,
    fun c hc v hπc ↦ ((hQ_fin_eval v).2 c hc hπc).2, ?_⟩
  · intro v
    rcases hpart_univ (π v) with hπr | ⟨c, hc, hπc⟩
    · rw [(hQ_fin_eval v).1 hπr]
    · exact ((hQ_fin_eval v).2 c hc hπc).1
  · intro v k hk0 hkp hkd hkt
    have hld : L_done.eval (v, k) = (v, k) := by
      simp only [L_done, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
      split_ifs
      · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkd]
      · rfl
    have hunp : L_unpark.eval (v, k) = (v, k) := by
      simp only [L_unpark, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
      split_ifs
      · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkp]
      · rfl
    simp only [Q_fin, SwapProtocol.eval_append, Equiv.trans_apply,
      hinv_mid.1 v k hk0 hkp hkd hkt, hld, hP_pack_rev_slots v k hk0 hkt, hunp]

/-- **Centroid POP/PUSH Tree Routing**: routes any permutation `π` on any finite rooted tree
`T : RootedTree G` in depth `≤ 16 * Fintype.card V` using 3 ancilla slots (`s_park`, `s_done`,
`s_train`), leaving all other ancilla slots pointwise fixed. -/
noncomputable def treeRoute {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}
    (T : RootedTree G) (s_park s_done s_train : Fin a)
    (hpd : s_park ≠ s_done) (hpt : s_park ≠ s_train) (hdt : s_done ≠ s_train)
    (π : Equiv.Perm V) :
    { P : SwapProtocol G a //
      P.depth ≤ 16 * Fintype.card V ∧
      P.Implements π ∧
      ∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s_park.succ → k ≠ s_done.succ →
        k ≠ s_train.succ → P.eval (v, k) = (v, k) } := by
  classical
  have hrec : ∀ (n : ℕ) (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W ≤ n →
      ∀ (T : RootedTree H) (π : Equiv.Perm W),
      { P : SwapProtocol H a //
        P.depth ≤ 16 * Fintype.card W ∧
        P.Implements π ∧
        ∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s_park.succ → k ≠ s_done.succ →
          k ≠ s_train.succ → P.eval (v, k) = (v, k) } := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ _ H hn T π
      by_cases hcard1 : Fintype.card W ≤ 1
      · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard1
        refine ⟨SwapProtocol.id H a, by simp, ?_, fun v k _ _ _ _ ↦ by simp⟩
        rw [SwapProtocol.implements_iff]
        intro v
        simp [Subsingleton.elim (π v) v]
      · have hcent_ex := T.exists_centroid
        let T' := hcent_ex.choose
        have hcent : ∀ c ∈ T'.children T'.root, 2 * (T'.descendants c).card ≤ Fintype.card W :=
          hcent_ex.choose_spec
        let r := T'.root
        let Ch := T'.children r
        let split := centroidSplit T' hcent s_park s_done s_train hpd hpt hdt π
        let Q := split.1
        have hQ_d : Q.depth ≤ 8 * Fintype.card W := split.2.1
        have hQ_data := split.2.2.1
        have hQ_root := split.2.2.2.1
        have hQ_ch := split.2.2.2.2.1
        have hQ_slots := split.2.2.2.2.2
        -- Induced bijection `σ : Equiv.Perm W` on data vertices effected by `Q`
        have hσ_inj : Function.Injective (fun v : W ↦ (Q.eval (v, 0)).1) := by
          intro v₁ v₂ heq
          exact congrArg Prod.fst (Q.eval.injective
            (Prod.ext heq ((hQ_data v₁).trans (hQ_data v₂).symm)))
        let σ : Equiv.Perm W := Equiv.ofBijective (fun v ↦ (Q.eval (v, 0)).1)
          (Finite.injective_iff_bijective.mp hσ_inj)
        have hQ_σ : ∀ v : W, Q.eval (v, 0) = (σ v, 0) := fun v ↦ Prod.ext rfl (hQ_data v)
        -- Remaining permutation `τ := σ.symm.trans π` fixes `r` and maps each `D_c` into `D_c`
        let τ : Equiv.Perm W := σ.symm.trans π
        have hτ_ch : ∀ c ∈ Ch, ∀ w ∈ T'.descendants c, τ w ∈ T'.descendants c := by
          intro c hc w hw
          have hv : σ (σ.symm w) = w := σ.apply_symm_apply w
          rcases (by
              have hmem : π (σ.symm w) ∈ T'.descendants r := by
                rw [T'.descendants_root]; exact Finset.mem_univ _
              rw [T'.descendants_eq_insert_biUnion, Finset.mem_insert,
                Finset.mem_biUnion] at hmem
              exact hmem : π (σ.symm w) = r ∨ ∃ c' ∈ Ch, π (σ.symm w) ∈ T'.descendants c') with
            hπr | ⟨c', hc', hπc'⟩
          · have hqr := hQ_root (σ.symm w) hπr
            rw [hQ_σ, hv] at hqr
            have hwr : w = r := congrArg Prod.fst hqr
            exact (T'.root_not_mem_descendants_child hc (hwr ▸ hw)).elim
          · have hw' : w ∈ T'.descendants c' := by
              have hqc := hQ_ch c' hc' (σ.symm w) hπc'
              rwa [hQ_σ, hv] at hqc
            have heq : c' = c := by
              by_contra hne
              exact Finset.disjoint_left.mp (T'.descendants_disjoint_children hc' hc hne) hw' hw
            exact heq ▸ hπc'
        -- Build recursive child protocols on every `c ∈ Ch`
        let childPerm (c : W) : Equiv.Perm (T'.descendants c : Set W) :=
          if hc : c ∈ Ch then
            Equiv.ofBijective (fun u : (T'.descendants c : Set W) ↦ ⟨τ u.1, hτ_ch c hc u.1 u.2⟩)
              (Finite.injective_iff_bijective.mp fun u₁ u₂ h ↦
                Subtype.ext (τ.injective (congrArg Subtype.val h)))
          else 1
        let childProto (c : W) : SwapProtocol (H.induce (T'.descendants c : Set W)) a :=
          if hc : c ∈ Ch then
            (ih (T'.descendants c).card (by have := hcent c hc; omega)
              (T'.descendants c : Set W) (H.induce (T'.descendants c : Set W))
              (le_of_eq (Fintype.card_ofFinset (T'.descendants c) (fun _ ↦ Finset.mem_coe.symm)))
              (T'.restrictSubtree c) (childPerm c)).1
          else SwapProtocol.id _ a
        have hchild_spec : ∀ c ∈ Ch,
            (childProto c).depth ≤ 8 * Fintype.card W ∧
            (childProto c).Implements (childPerm c) ∧
            ∀ u, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s_park.succ → k ≠ s_done.succ →
              k ≠ s_train.succ → (childProto c).eval (u, k) = (u, k) := by
          intro c hc
          have hcall := (ih (T'.descendants c).card (by have := hcent c hc; omega)
            (T'.descendants c : Set W) (H.induce (T'.descendants c : Set W))
            (le_of_eq (Fintype.card_ofFinset (T'.descendants c) (fun _ ↦ Finset.mem_coe.symm)))
            (T'.restrictSubtree c) (childPerm c)).2
          simp only [childProto, hc, ↓reduceDIte]
          have hcard_c : Fintype.card ↥(T'.descendants c : Set W) = (T'.descendants c).card :=
            Fintype.card_ofFinset (T'.descendants c) (fun _ ↦ Finset.mem_coe.symm)
          have hcall1 : (ih (T'.descendants c).card (by have := hcent c hc; omega)
              (T'.descendants c : Set W) (H.induce (T'.descendants c : Set W))
              (le_of_eq (Fintype.card_ofFinset (T'.descendants c) (fun _ ↦ Finset.mem_coe.symm)))
              (T'.restrictSubtree c) (childPerm c)).1.depth ≤ 16 * (T'.descendants c).card :=
            hcall.1.trans (Nat.mul_le_mul_left 16 (le_of_eq (by convert hcard_c)))
          have hc2 := hcent c hc
          exact ⟨by omega, hcall.2.1, hcall.2.2⟩
        have hdisj_set : ∀ c₁ ∈ Ch, ∀ c₂ ∈ Ch, c₁ ≠ c₂ →
            Disjoint (T'.descendants c₁ : Set W) (T'.descendants c₂ : Set W) :=
          fun c₁ hc₁ c₂ hc₂ hne ↦
            Finset.disjoint_coe.mpr (T'.descendants_disjoint_children hc₁ hc₂ hne)
        let P_rec : SwapProtocol H a :=
          SwapProtocol.parallelDisjoint Ch (fun c ↦ (T'.descendants c : Set W)) hdisj_set
            (8 * Fintype.card W) childProto
        let P_all : SwapProtocol H a := Q.append P_rec
        refine ⟨P_all, ?_, ?_, ?_⟩
        · simp only [P_all, P_rec, SwapProtocol.depth_append, SwapProtocol.depth_parallelDisjoint]
          omega
        · rw [SwapProtocol.implements_iff]
          intro v
          rw [SwapProtocol.eval_append, Equiv.trans_apply]
          by_cases hπr : π v = r
          · rw [hQ_root v hπr, SwapProtocol.eval_parallelDisjoint_other Ch _ hdisj_set _ childProto
              (fun c hc ↦ T'.root_not_mem_descendants_child hc) 0, hπr]
          · have hmem : π v ∈ T'.descendants r := by
              rw [T'.descendants_root]; exact Finset.mem_univ _
            rw [T'.descendants_eq_insert_biUnion, Finset.mem_insert, Finset.mem_biUnion] at hmem
            rcases hmem.resolve_left hπr with ⟨c, hc, hπc⟩
            have hwD : σ v ∈ T'.descendants c := by
              have := hQ_ch c hc v hπc
              rwa [hQ_σ v] at this
            rw [hQ_σ v, SwapProtocol.eval_parallelDisjoint_mem Ch _ hdisj_set _ childProto
              (fun c' hc' ↦ (hchild_spec c' hc').1) hc hwD 0,
              (SwapProtocol.implements_iff _ _).mp (hchild_spec c hc).2.1 ⟨σ v, hwD⟩]
            simp only [childPerm, Ch, hc, ↓reduceDIte, Equiv.ofBijective_apply, τ,
              Equiv.trans_apply, Equiv.symm_apply_apply]
        · intro v k hk0 hkp hkd hkt
          rw [SwapProtocol.eval_append, Equiv.trans_apply, hQ_slots v k hk0 hkp hkd hkt]
          by_cases hex : ∃ c ∈ Ch, v ∈ T'.descendants c
          · rcases hex with ⟨c, hc, hvc⟩
            rw [SwapProtocol.eval_parallelDisjoint_mem Ch _ hdisj_set _ childProto
              (fun c' hc' ↦ (hchild_spec c' hc').1) hc hvc k,
              (hchild_spec c hc).2.2 ⟨v, hvc⟩ k hk0 hkp hkd hkt]
          · push Not at hex
            exact SwapProtocol.eval_parallelDisjoint_other Ch _ hdisj_set _ childProto hex k
  exact hrec (Fintype.card V) V G le_rfl T π

/-- **Theorem 3.4** (`\swap{}n`, per-permutation): on any connected finite graph `G` with `3 ≤ a`
ancillas per vertex, every permutation can be routed in swap depth `≤ 16 * |V|`. -/
theorem swapRoutingTime_le_mul_card {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {a : ℕ} (ha : 3 ≤ a) (π : Equiv.Perm V) :
    swapRoutingTime G a π ≤ 16 * Fintype.card V := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨r⟩ := ‹Nonempty V›
  let T := RootedTree.ofConnected hconn r
  let s0 : Fin a := ⟨0, by omega⟩
  let s1 : Fin a := ⟨1, by omega⟩
  let s2 : Fin a := ⟨2, by omega⟩
  have h01 : s0 ≠ s1 := by simp [s0, s1]
  have h02 : s0 ≠ s2 := by simp [s0, s2]
  have h12 : s1 ≠ s2 := by simp [s1, s2]
  let res := treeRoute T s0 s1 s2 h01 h02 h12 π
  exact (swapRoutingTime_le_of_implements res.1 res.2.2.1).trans res.2.1

/-- **Theorem 3.4** (`\swap{}n`): on any connected finite graph `G` with `3 ≤ a` ancillas per
vertex, `worstSwapRoutingTime G a ≤ 16 * Fintype.card V`. -/
theorem worstSwapRoutingTime_le_mul_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {a : ℕ} (ha : 3 ≤ a) :
    worstSwapRoutingTime G a ≤ 16 * Fintype.card V :=
  worstSwapRoutingTime_le fun π ↦ swapRoutingTime_le_mul_card hconn ha π

/-- Corollary of Theorem 3.4 for teleportation routing. -/
theorem worstTeleRoutingTime_le_mul_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {a : ℕ} (ha : 3 ≤ a) :
    worstTeleRoutingTime G a ≤ 16 * Fintype.card V :=
  (worstTeleRoutingTime_le_worstSwapRoutingTime hconn a).trans
    (worstSwapRoutingTime_le_mul_card hconn ha)

/-- Corollary of Theorem 3.4 for general LOCC routing. -/
theorem worstLOCCRoutingTime_le_mul_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {a : ℕ} (ha : 3 ≤ a) :
    worstLOCCRoutingTime G a ≤ 16 * Fintype.card V :=
  (worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a).trans
    (worstTeleRoutingTime_le_mul_card hconn ha)

end TreeRouting

end Papers.arxiv_2204_04185
