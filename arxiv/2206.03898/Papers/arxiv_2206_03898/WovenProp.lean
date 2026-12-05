module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2206_03898.Defs

/-!
# Woven Graphs and Proposition 3.1

This module formalizes Section 3.2 (`paper.tex:514-619`) of Simona Boyadzhiyska, Dennis Clemens,
Pranshu Gupta, and Jonathan Rollin, *Ramsey equivalence for asymmetric pairs of graphs*
(`arXiv:2206.03898`, DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.03898».isKWoven_of_iso`: `k`-wovenness is preserved under graph
  isomorphism.
- `Papers.«arxiv-2206.03898».starGraph_isKWoven`: every star `K_{1, s}` with `s ≥ 2` is `1`-woven.
- `Papers.«arxiv-2206.03898».prop_woven`: Proposition 3.1 (`\label{prop:woven}`): if `G` is
  `k`-woven, `a ≥ 1`, `b ≥ 2`, and `t ≥ 4k + 2(r(G, K_{b-1}) + (a-1)(b-1)) + (a-1)`, then
  `(G, K_t)` and `(G, K_t · a K_b)` are Ramsey equivalent.

## Source correspondence

- `paper.tex:515-518`: `isKWoven_of_iso`.
- `paper.tex:519-521`: `starGraph_isKWoven`.
- `paper.tex:525-619` (`\label{prop:woven}`, `\label{clm:intersections}`, `\label{clm:leftover}`):
  `prop_woven`.

-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. Isomorphism Invariance and 1-Wovenness of Stars -/

section StarsWoven

/-- `k`-wovenness is invariant under graph isomorphism. -/
lemma isKWoven_of_iso {W W' : Type*} {G : SimpleGraph W} {G' : SimpleGraph W'} {k : ℕ}
    (e : G ≃g G') (hG : IsKWoven G k) : IsKWoven G' k := by
  rw [isKWoven_def]
  intro V _ F u v huv hall
  have hallG : ∀ g : G.Copy F, ∃ x y : W, G.Adj x y ∧ s(g x, g y) = s(u, v) := fun g ↦
    let ⟨x', y', hx'y', heq⟩ := hall (g.comp e.symm.toCopy)
    ⟨e.symm x', e.symm y', e.symm.map_adj_iff.mpr hx'y', heq⟩
  obtain ⟨Y, hYsub, hYinc, hYu, hYv, hYcov⟩ := hG.elim F u v huv hallG
  refine ⟨Y, hYsub, hYinc, hYu, hYv, fun f ↦ ?_⟩
  obtain ⟨x, y, hxy, hmem⟩ := hYcov (f.comp e.toCopy)
  exact ⟨e x, e y, e.map_adj_iff.mpr hxy, hmem⟩

/-- Every star `K_{1, s}` with `s ≥ 2` is `1`-woven (`paper.tex:519-521`). -/
theorem starGraph_isKWoven {s : ℕ} (hs : 2 ≤ s) :
    IsKWoven (starGraph (0 : Fin (s + 1))) 1 := by
  classical
  rw [isKWoven_def]
  intro V _ F u v huv hall
  have := Fintype.ofFinite V
  have hdeg_le : ∀ z w : V, s(z, w) = s(u, v) → F.degree z ≤ s := by
    intro z w hzw_pair
    by_contra! hgt
    have hzw : z ≠ w := by
      intro h; subst h
      have hum : u ∈ s(z, z) := hzw_pair ▸ Sym2.mem_mk_left _ _
      have hvm : v ∈ s(z, z) := hzw_pair ▸ Sym2.mem_mk_right _ _
      exact huv.ne ((by simpa using hum : u = z).trans (by simpa using hvm : v = z).symm)
    have hcard : s ≤ ((F.neighborFinset z).erase w).card := by
      rw [← F.card_neighborFinset_eq_degree] at hgt
      have := Finset.pred_card_le_card_erase (s := F.neighborFinset z) (a := w)
      omega
    have hle : Fintype.card (Fin s) ≤ Fintype.card ((F.neighborFinset z).erase w) := by
      rw [Fintype.card_fin, Fintype.card_coe]; exact hcard
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hle
    let fFun : Fin (s + 1) → V := Fin.cases z (fun i ↦ (ι i).1)
    have hf_inj : Function.Injective fFun := by
      intro x y hxy
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
      · rfl
      · exact (F.ne_of_adj ((F.mem_neighborFinset z _).mp
          (Finset.mem_of_mem_erase (ι j).2)) hxy).elim
      · exact (F.ne_of_adj ((F.mem_neighborFinset z _).mp
          (Finset.mem_of_mem_erase (ι i).2)) hxy.symm).elim
      · exact congrArg Fin.succ (ι.injective (Subtype.ext hxy))
    have hf_adj : ∀ {x y : Fin (s + 1)},
        (starGraph (0 : Fin (s + 1))).Adj x y → F.Adj (fFun x) (fFun y) := by
      intro x y hxy
      rw [starGraph_adj] at hxy
      rcases hxy.2 with rfl | rfl
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hxy.1.symm
        exact (F.mem_neighborFinset z _).mp (Finset.mem_of_mem_erase (ι j).2)
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hxy.1
        exact ((F.mem_neighborFinset z _).mp (Finset.mem_of_mem_erase (ι i).2)).symm
    let fCopy : (starGraph (0 : Fin (s + 1))).Copy F := ⟨⟨fFun, hf_adj⟩, hf_inj⟩
    obtain ⟨x, y, _, heq⟩ := hall fCopy
    have hw_not : w ∉ Set.range fFun := by
      rintro ⟨x', hx'⟩
      rcases Fin.eq_zero_or_eq_succ x' with rfl | ⟨i, rfl⟩
      · exact hzw hx'
      · exact (Finset.mem_erase.mp (ι i).2).1 hx'
    have hmem_w : w ∈ s(fFun x, fFun y) := by
      change w ∈ s(fCopy x, fCopy y); rw [heq, ← hzw_pair]; exact Sym2.mem_mk_right z w
    rcases Sym2.mem_iff.mp hmem_w with hw' | hw'
    · exact hw_not ⟨x, hw'.symm⟩
    · exact hw_not ⟨y, hw'.symm⟩
  let pick : V → V → Set (Sym2 V) := fun z w ↦
    if h : ∃ z', z' ≠ w ∧ F.Adj z z' then {s(z, h.choose)} else ∅
  have hpick_prop : ∀ {z w : V}, F.Adj z w → s(z, w) = s(u, v) →
      pick z w ⊆ F.edgeSet \ {s(u, v)} ∧ (∀ e ∈ pick z w, z ∈ e ∧ w ∉ e) ∧
        (pick z w).ncard ≤ 1 := by
    intro z w hzw hpair
    refine ⟨?_, ?_, ?_⟩
    · intro e he; dsimp only [pick] at he; split_ifs at he with h
      · rw [Set.mem_singleton_iff] at he; subst he
        refine ⟨F.mem_edgeSet.mpr h.choose_spec.2, fun heq ↦ ?_⟩
        have hmem : h.choose ∈ s(z, w) := hpair ▸ heq ▸ Sym2.mem_mk_right z h.choose
        rcases Sym2.mem_iff.mp hmem with h1 | h1
        · exact (F.ne_of_adj h.choose_spec.2).symm h1
        · exact h.choose_spec.1 h1
      · exact he.elim
    · intro e he; dsimp only [pick] at he; split_ifs at he with h
      · rw [Set.mem_singleton_iff.mp he]
        refine ⟨Sym2.mem_mk_left z h.choose, fun hmem ↦ ?_⟩
        rcases Sym2.mem_iff.mp hmem with h1 | h1
        · exact hzw.ne.symm h1
        · exact h.choose_spec.1 h1.symm
      · exact he.elim
    · dsimp only [pick]; split_ifs <;> simp
  have hpuv := hpick_prop huv rfl
  have hpvu := hpick_prop huv.symm Sym2.eq_swap
  refine ⟨pick u v ∪ pick v u, Set.union_subset hpuv.1 hpvu.1, ?_, ?_, ?_, ?_⟩
  · rintro e (he | he)
    · exact Or.inl (hpuv.2.1 e he).1
    · exact Or.inr (hpvu.2.1 e he).1
  · refine (Set.ncard_le_ncard (by
      rintro e ⟨he | he, hue⟩
      · exact he
      · exact ((hpvu.2.1 e he).2 hue).elim) (Set.toFinite _)).trans hpuv.2.2
  · refine (Set.ncard_le_ncard (by
      rintro e ⟨he | he, hve⟩
      · exact ((hpuv.2.1 e he).2 hve).elim
      · exact he) (Set.toFinite _)).trans hpvu.2.2
  · intro f
    obtain ⟨x, y, hxy, heq⟩ := hall f
    rw [starGraph_adj] at hxy
    have h0_mem : f 0 ∈ s(u, v) := by
      rw [← heq]
      rcases hxy.2 with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    let nbImg : Finset V := Finset.univ.image (fun i : Fin s ↦ f i.succ)
    have hnbImg_sub : nbImg ⊆ F.neighborFinset (f 0) := by
      intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact (F.mem_neighborFinset _ _).mpr
        (f.toHom.map_adj (starGraph_center_adj (Fin.succ_ne_zero i).symm))
    have hnbImg_card : nbImg.card = s := by
      have hinj : Function.Injective (fun i : Fin s ↦ f i.succ) :=
        fun i j h ↦ Fin.succ_injective s (f.injective h)
      dsimp only [nbImg]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hstep : ∀ z w : V, s(z, w) = s(u, v) → f 0 = z →
        ∃ a b : Fin (s + 1), (starGraph (0 : Fin (s + 1))).Adj a b ∧ s(f a, f b) ∈ pick z w := by
      intro z w hpair hfz
      have hdeg_z : F.degree z = s := by
        have hle := hdeg_le z w hpair
        have hge : s ≤ F.degree z := by
          calc s = nbImg.card := hnbImg_card.symm
            _ ≤ (F.neighborFinset (f 0)).card := Finset.card_le_card hnbImg_sub
            _ = F.degree z := by rw [hfz, F.card_neighborFinset_eq_degree]
        omega
      have heq_nb : nbImg = F.neighborFinset z := by
        apply Finset.eq_of_subset_of_card_le (hfz ▸ hnbImg_sub)
        rw [F.card_neighborFinset_eq_degree, hdeg_z, hnbImg_card]
      have hpos : 0 < ((F.neighborFinset z).erase w).card := by
        have := Finset.pred_card_le_card_erase (s := F.neighborFinset z) (a := w)
        rw [F.card_neighborFinset_eq_degree, hdeg_z] at this; omega
      obtain ⟨z', hz'⟩ := Finset.card_pos.mp hpos
      have hex : ∃ z', z' ≠ w ∧ F.Adj z z' := ⟨z', (Finset.mem_erase.mp hz').1,
        (F.mem_neighborFinset z z').mp (Finset.mem_of_mem_erase hz')⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by
        rw [heq_nb, F.mem_neighborFinset]; exact hex.choose_spec.2 : hex.choose ∈ nbImg)
      refine ⟨0, i.succ, starGraph_center_adj (Fin.succ_ne_zero i).symm, ?_⟩
      dsimp only [pick]; split_ifs; rw [Set.mem_singleton_iff, hfz, hi]
    rcases Sym2.mem_iff.mp h0_mem with hfu | hfv
    · obtain ⟨a, b, hab, hmem⟩ := hstep u v rfl hfu; exact ⟨a, b, hab, Or.inl hmem⟩
    · obtain ⟨a, b, hab, hmem⟩ := hstep v u Sym2.eq_swap hfv; exact ⟨a, b, hab, Or.inr hmem⟩

end StarsWoven

/-! ### 2. Ramsey Equivalence for k-Woven Graphs (`prop:woven`) -/

section PropWoven

private lemma edgeRamseyNumber₂_pos {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    [Nonempty W₀] [Nonempty W₁] (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    1 ≤ edgeRamseyNumber₂ G H := by
  by_contra! hlt
  have hram := isEdgeRamsey₂_top_edgeRamseyNumber₂ G H
  rw [(by omega : edgeRamseyNumber₂ G H = 0)] at hram
  rcases isEdgeRamsey₂_iff.mp hram (fun ⟨e, _⟩ ↦ Fin.elim0 (Quot.out e).1) with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · exact Fin.elim0 (f (Classical.arbitrary W₀))
  · exact Fin.elim0 (g (Classical.arbitrary W₁))

private noncomputable def uSet {V : Type*}
    (F B₁ : SimpleGraph V) (r a b : ℕ) (K : Finset V) : Finset V := by
  classical
  exact K.filter fun u ↦ ∃ S : Finset V,
    (∀ w ∈ S, B₁.Adj u w ∧ w ∉ K) ∧ F.IsClique (S : Set V) ∧ r + (a - 1) * (b - 1) ≤ S.card

private lemma mem_uSet {V : Type*} {F B₁ : SimpleGraph V} {r a b : ℕ}
    {K : Finset V} {u : V} :
    u ∈ uSet F B₁ r a b K ↔ u ∈ K ∧ ∃ S : Finset V,
      (∀ w ∈ S, B₁.Adj u w ∧ w ∉ K) ∧ F.IsClique (S : Set V) ∧
      r + (a - 1) * (b - 1) ≤ S.card := by
  classical
  simp [uSet]

private lemma uSet_subset {V : Type*} {F B₁ : SimpleGraph V} {r a b : ℕ}
    {K : Finset V} : uSet F B₁ r a b K ⊆ K :=
  fun _ hu ↦ (mem_uSet.mp hu).1

private lemma inter_subset_uSet {V : Type*} [DecidableEq V]
    {F B₁ : SimpleGraph V} {r a b t : ℕ}
    (hBF : B₁ ≤ F) (hr : r + (a - 1) * (b - 1) ≤ t - (a - 1))
    {K K' : Finset V} (hK : B₁.IsNClique t K) (hK' : B₁.IsNClique t K')
    (hinter : (K ∩ K').card < a) :
    K ∩ K' ⊆ uSet F B₁ r a b K ∩ uSet F B₁ r a b K' := by
  have half : ∀ {A B : Finset V}, B₁.IsNClique t A → B₁.IsNClique t B →
      (A ∩ B).card < a → A ∩ B ⊆ uSet F B₁ r a b A := fun {A B} _ hB hAB u hu ↦ by
    rw [Finset.mem_inter] at hu
    refine mem_uSet.mpr ⟨hu.1, B \ A, ?_, ?_, ?_⟩
    · intro w hw; rw [Finset.mem_sdiff] at hw
      exact ⟨hB.isClique hu.2 hw.1 (fun heq ↦ hw.2 (heq ▸ hu.1)), hw.2⟩
    · exact fun x hx y hy hxy ↦
        hBF (hB.isClique (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy)
    · have h1 := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm, hB.card_eq] at h1; omega
  exact fun u hu ↦ Finset.mem_inter.mpr
    ⟨half hK hK' hinter hu,
     half hK' hK (Finset.inter_comm K K' ▸ hinter) (Finset.inter_comm K K' ▸ hu)⟩

private lemma iterative_blue_cliques {W V : Type*} [Finite W]
    {F : SimpleGraph V} {G : SimpleGraph W} {φ₁ : F.EdgeLabeling (Fin 2)}
    {a b t : ℕ} (hat : a ≤ t)
    (hnoG : ¬ (G ⊑ φ₁.labelGraph 0))
    {K : Finset V} (hK : (φ₁.labelGraph 1).IsNClique t K)
    {A : Finset V} (hA_sub : A ⊆ uSet F (φ₁.labelGraph 1)
      (edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin (b - 1)))) a b K)
    (hA_card : A.card = a) :
    cliqueAttachedCliques t a b ⊑ φ₁.labelGraph 1 := by
  classical
  let B₁ := φ₁.labelGraph 1
  let r := edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin (b - 1)))
  let u : Fin a → V := fun i ↦ ((Finset.equivFinOfCardEq hA_card).symm i).1
  have hu_inj : Function.Injective u := fun _ _ h ↦
    (Finset.equivFinOfCardEq hA_card).symm.injective (Subtype.ext h)
  have hu_mem : ∀ i, u i ∈ uSet F B₁ r a b K := fun i ↦
    hA_sub ((Finset.equivFinOfCardEq hA_card).symm i).2
  have hind : ∀ m : ℕ, (hm : m ≤ a) → ∃ C : Fin m → Finset V,
      (∀ i : Fin m, ∀ w ∈ C i, B₁.Adj (u ⟨i.1, lt_of_lt_of_le i.2 hm⟩) w ∧ w ∉ K) ∧
      (∀ i : Fin m, B₁.IsNClique (b - 1) (C i)) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j)) := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨C, hC_nb, hC_cl, hC_disj⟩ := ih (Nat.le_of_succ_le hm)
      let used : Finset V := Finset.univ.biUnion C
      have hused_card : used.card ≤ m * (b - 1) := by
        calc used.card ≤ ∑ i : Fin m, (C i).card := Finset.card_biUnion_le
          _ = ∑ _i : Fin m, (b - 1) := Finset.sum_congr rfl fun i _ ↦ (hC_cl i).card_eq
          _ = m * (b - 1) := by simp
      have hm_lt : m < a := hm
      obtain ⟨_, S, hS_sub, hS_cl, hS_card⟩ := mem_uSet.mp (hu_mem ⟨m, hm_lt⟩)
      let S' := S \ used
      have hS'_card : r ≤ S'.card := by
        have h1 := Finset.card_le_card_sdiff_add_card (s := S) (t := used)
        change S.card ≤ S'.card + used.card at h1
        have h2 : m * (b - 1) ≤ (a - 1) * (b - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
        (by rw [Fintype.card_fin, Fintype.card_coe]; exact hS'_card :
          Fintype.card (Fin r) ≤ Fintype.card S')
      let g₀ : (⊤ : SimpleGraph (Fin r)).Copy F :=
        ⟨⟨fun x ↦ (ι x).1, fun {x y} hxy ↦ hS_cl (Finset.mem_sdiff.mp (ι x).2).1
          (Finset.mem_sdiff.mp (ι y).2).1 (fun heq ↦ hxy (ι.injective (Subtype.ext heq)))⟩,
          fun x y h ↦ ι.injective (Subtype.ext h)⟩
      let φ₀ := φ₁.pullback g₀.toHom
      rcases isEdgeRamsey₂_iff.mp
          (isEdgeRamsey₂_top_edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin (b - 1)))) φ₀ with
        hG0 | hKb1
      · exact (hnoG (hG0.trans (g₀.isContained_labelGraph_pullback φ₁ 0))).elim
      · obtain ⟨h⟩ := hKb1
        let cMap : Fin (b - 1) → V := fun x ↦ g₀ (h x)
        let Cnew : Finset V := Finset.univ.image cMap
        have hCnew_sub : Cnew ⊆ S' := fun v hv ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact (ι (h x)).2
        have hCnew_cl : B₁.IsNClique (b - 1) Cnew := by
          refine ⟨fun v hv w hw hvw ↦ ?_, ?_⟩
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
            have hxy : x ≠ y := fun heq ↦ hvw (by rw [heq])
            obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj _ _).mp (h.toHom.map_adj hxy)
            exact (EdgeLabeling.labelGraph_adj _ _).mpr
              ⟨g₀.toHom.map_adj (h.injective.ne hxy), hcol⟩
          · have hcMap_inj : Function.Injective cMap :=
              fun _ _ hxy ↦ h.injective (g₀.injective hxy)
            change (Finset.univ.image cMap).card = b - 1
            rw [Finset.card_image_of_injective _ hcMap_inj, Finset.card_univ, Fintype.card_fin]
        let C' : Fin (m + 1) → Finset V := fun i ↦ if hi : i.1 < m then C ⟨i.1, hi⟩ else Cnew
        refine ⟨C', fun i w hw ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · dsimp only [C'] at hw; split_ifs at hw with hi
          · exact hC_nb ⟨i.1, hi⟩ w hw
          · have hi2 := i.2
            have hieq : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin a) = ⟨m, hm_lt⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hieq]; exact hS_sub w (Finset.mem_sdiff.mp (hCnew_sub hw)).1
        · dsimp only [C']; split_ifs with hi
          · exact hC_cl ⟨i.1, hi⟩
          · exact hCnew_cl
        · dsimp only [C']; split_ifs with hi hj hj
          · exact hC_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩
              (fun heq ↦ hij (Fin.ext (by simpa using congrArg Fin.val heq)))
          · exact Finset.disjoint_right.mpr fun v hv hvi ↦
              (Finset.mem_sdiff.mp (hCnew_sub hv)).2
                (Finset.mem_biUnion.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hvi⟩)
          · exact Finset.disjoint_left.mpr fun v hv hvj ↦
              (Finset.mem_sdiff.mp (hCnew_sub hv)).2
                (Finset.mem_biUnion.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hvj⟩)
          · have hi2 := i.2; have hj2 := j.2; exact (hij (Fin.ext (by omega))).elim
  obtain ⟨C, hC_nb, hC_cl, hC_disj⟩ := hind a le_rfl
  let Krest : Finset V := K \ A
  have hKrest_card : Krest.card = t - a := by
    have := Finset.card_sdiff_add_card_eq_card (hA_sub.trans uSet_subset)
    change Krest.card + A.card = K.card at this
    rw [hK.card_eq, hA_card] at this; have := hat; omega
  let eqRest : Fin (t - a) ≃ Krest := (Finset.equivFinOfCardEq hKrest_card).symm
  let eqC : ∀ k : Fin a, Fin (b - 1) ≃ C k := fun k ↦
    (Finset.equivFinOfCardEq (hC_cl k).card_eq).symm
  let f : Fin t ⊕ (Fin a × Fin (b - 1)) → V
    | .inl i => if hi : i.1 < a then u ⟨i.1, hi⟩ else (eqRest ⟨i.1 - a, by omega⟩).1
    | .inr (k, x) => (eqC k x).1
  have hf_inl_mem : ∀ i : Fin t, f (.inl i) ∈ K := fun i ↦ by
    dsimp only [f]; split_ifs with hi
    · exact uSet_subset (hu_mem ⟨i.1, hi⟩)
    · exact (Finset.mem_sdiff.mp (eqRest ⟨i.1 - a, by omega⟩).2).1
  have hf_inr_mem : ∀ (k : Fin a) (x : Fin (b - 1)), f (.inr (k, x)) ∈ C k :=
    fun k x ↦ (eqC k x).2
  have hf_inj : Function.Injective f := by
    rintro (i | ⟨k₁, x₁⟩) (j | ⟨k₂, x₂⟩) heq
    · dsimp only [f] at heq; split_ifs at heq with hi hj hj
      · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (hu_inj heq)))
      · have hm : u ⟨i.1, hi⟩ ∈ A := ((Finset.equivFinOfCardEq hA_card).symm ⟨i.1, hi⟩).2
        exact ((Finset.mem_sdiff.mp (eqRest ⟨j.1 - a, by omega⟩).2).2 (heq ▸ hm)).elim
      · have hm : u ⟨j.1, hj⟩ ∈ A := ((Finset.equivFinOfCardEq hA_card).symm ⟨j.1, hj⟩).2
        exact ((Finset.mem_sdiff.mp (eqRest ⟨i.1 - a, by omega⟩).2).2 (heq.symm ▸ hm)).elim
      · have hval : i.1 - a = j.1 - a := congrArg Fin.val (eqRest.injective (Subtype.ext heq))
        exact congrArg Sum.inl (Fin.ext (by omega))
    · exact ((hC_nb k₂ _ (hf_inr_mem k₂ x₂)).2 (heq ▸ hf_inl_mem i)).elim
    · exact ((hC_nb k₁ _ (hf_inr_mem k₁ x₁)).2 (heq.symm ▸ hf_inl_mem j)).elim
    · have hk : k₁ = k₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hC_disj k₁ k₂ hne)
          (hf_inr_mem k₁ x₁) (heq ▸ hf_inr_mem k₂ x₂)
      subst hk; rw [(eqC k₁).injective (Subtype.ext heq)]
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  rintro (i | ⟨k₁, x₁⟩) (j | ⟨k₂, x₂⟩) hadj
  · simp only [cliqueAttachedCliques_adj_inl_inl] at hadj
    exact hK.isClique (hf_inl_mem i) (hf_inl_mem j) (fun h ↦ hadj (Sum.inl_injective (hf_inj h)))
  · simp only [cliqueAttachedCliques_adj_inl_inr] at hadj
    have hi : i.1 < a := by omega
    have hfi : f (.inl i) = u k₂ := by simp [f, hi, (Fin.ext hadj : (⟨i.1, hi⟩ : Fin a) = k₂)]
    rw [hfi]; exact (hC_nb k₂ _ (hf_inr_mem k₂ x₂)).1
  · simp only [cliqueAttachedCliques_adj_inr_inl] at hadj
    have hj : j.1 < a := by omega
    have hfj : f (.inl j) = u k₁ := by
      simp [f, hj, (Fin.ext hadj.symm : (⟨j.1, hj⟩ : Fin a) = k₁)]
    rw [hfj]; exact (hC_nb k₁ _ (hf_inr_mem k₁ x₁)).1.symm
  · simp only [cliqueAttachedCliques_adj_inr_inr] at hadj
    rcases hadj with ⟨rfl, hne⟩
    exact (hC_cl k₁).isClique (hf_inr_mem k₁ x₁) (hf_inr_mem k₁ x₂)
      (fun h ↦ hne ((eqC k₁).injective (Subtype.ext h)))

private lemma card_uSet_lt {W V : Type*} [Finite W]
    {F : SimpleGraph V} {G : SimpleGraph W} {φ₁ : F.EdgeLabeling (Fin 2)}
    {a b t : ℕ} (hat : a ≤ t)
    (hnoG : ¬ (G ⊑ φ₁.labelGraph 0))
    (hnoK : ¬ (cliqueAttachedCliques t a b ⊑ φ₁.labelGraph 1))
    {K : Finset V} (hK : (φ₁.labelGraph 1).IsNClique t K) :
    (uSet F (φ₁.labelGraph 1)
      (edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin (b - 1)))) a b K).card ≤ a - 1 := by
  classical
  by_contra! hgt
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (by omega :
    a ≤ (uSet F (φ₁.labelGraph 1)
      (edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin (b - 1)))) a b K).card)
  exact hnoK (iterative_blue_cliques hat hnoG hK hA_sub hA_card)

private lemma matching_edges_on_disjoint {V : Type*} [DecidableEq V]
    {B₁ : SimpleGraph V} {t : ℕ} (ℬ : Finset (Finset V)) (L : Finset V → Finset V)
    (hL_sub : ∀ K ∈ ℬ, L K ⊆ K) (hB₁ : ∀ K ∈ ℬ, B₁.IsNClique t K)
    (hL_card : ∀ K ∈ ℬ, 2 ≤ (L K).card)
    (hL_disj : (ℬ : Set (Finset V)).PairwiseDisjoint L) :
    ∃ (m : ℕ) (u v : Fin m → V) (Kof : Fin m → Finset V),
      (∀ i, u i ≠ v i) ∧ (∀ i, B₁.Adj (u i) (v i)) ∧
      (∀ i, Kof i ∈ ℬ ∧ u i ∈ L (Kof i) ∧ v i ∈ L (Kof i)) ∧
      (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j) ∧
      (∀ K ∈ ℬ, ∃ i, u i ∈ L K ∧ v i ∈ L K) ∧
      (∀ K ∈ ℬ, ∀ K' : Finset V, ((L K).card + 1) / 2 < (K' ∩ L K).card →
        ∃ i, u i ∈ K' ∩ L K ∧ v i ∈ K' ∩ L K) := by
  classical
  let Idx := Σ K : ℬ, Fin ((L K.1).card / 2)
  let m := Fintype.card Idx
  let eIdx : Fin m ≃ Idx := (Fintype.equivFin Idx).symm
  let eqL : ∀ K : ℬ, Fin (L K.1).card ≃ L K.1 := fun K ↦ (Finset.equivFinOfCardEq rfl).symm
  let u : Fin m → V := fun i ↦ (eqL (eIdx i).1 ⟨2 * (eIdx i).2.1, by omega⟩).1
  let v : Fin m → V := fun i ↦ (eqL (eIdx i).1 ⟨2 * (eIdx i).2.1 + 1, by omega⟩).1
  let Kof : Fin m → Finset V := fun i ↦ (eIdx i).1.1
  have hu_mem : ∀ i, u i ∈ L (Kof i) := fun i ↦ (eqL (eIdx i).1 _).2
  have hv_mem : ∀ i, v i ∈ L (Kof i) := fun i ↦ (eqL (eIdx i).1 _).2
  have hu_at : ∀ (k : Fin m) (p : Idx), eIdx k = p →
      u k = (eqL p.1 ⟨2 * p.2.1, by omega⟩).1 := fun k p hp ↦ by dsimp only [u]; cases hp; rfl
  have hv_at : ∀ (k : Fin m) (p : Idx), eIdx k = p →
      v k = (eqL p.1 ⟨2 * p.2.1 + 1, by omega⟩).1 := fun k p hp ↦ by dsimp only [v]; cases hp; rfl
  have huv_ne : ∀ i, u i ≠ v i := fun i heq ↦ by
    have hval := congrArg Fin.val ((eqL (eIdx i).1).injective (Subtype.ext heq))
    dsimp only at hval; omega
  refine ⟨m, u, v, Kof, huv_ne, ?_, fun i ↦ ⟨(eIdx i).1.2, hu_mem i, hv_mem i⟩, ?_, ?_, ?_⟩
  · exact fun i ↦ (hB₁ (Kof i) (eIdx i).1.2).isClique
      (hL_sub (Kof i) (eIdx i).1.2 (hu_mem i)) (hL_sub (Kof i) (eIdx i).1.2 (hv_mem i)) (huv_ne i)
  · intro i j hij
    have hpij : eIdx i ≠ eIdx j := eIdx.injective.ne hij
    rcases hi_eq : eIdx i with ⟨Ki, ai⟩; rcases hj_eq : eIdx j with ⟨Kj, aj⟩
    by_cases hK : Ki = Kj
    · subst hK
      have hne_val : ai.1 ≠ aj.1 := fun heq ↦ hpij (by rw [hi_eq, hj_eq, Fin.ext heq])
      have hne_pair : ∀ x y : Fin (L Ki.1).card, x.1 ≠ y.1 →
          (eqL Ki x).1 ≠ (eqL Ki y).1 := fun x y hxy heq ↦
        hxy (congrArg Fin.val ((eqL Ki).injective (Subtype.ext heq)))
      have hu_eq := hu_at i ⟨Ki, ai⟩ hi_eq; have hv_eq := hv_at i ⟨Ki, ai⟩ hi_eq
      have hu_eq' := hu_at j ⟨Ki, aj⟩ hj_eq; have hv_eq' := hv_at j ⟨Ki, aj⟩ hj_eq
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hu_eq, hu_eq']; rw [hu_eq, hv_eq'];
        rw [hv_eq, hu_eq']; rw [hv_eq, hv_eq']] <;> exact hne_pair _ _ (by dsimp; omega)
    · have hKne : Kof i ≠ Kof j := by
        simpa [Kof, hi_eq, hj_eq] using fun h ↦ hK (Subtype.ext h)
      have hdisj := hL_disj (eIdx i).1.2 (eIdx j).1.2 hKne
      exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj (hu_mem i) (h ▸ hu_mem j),
        fun h ↦ Finset.disjoint_left.mp hdisj (hu_mem i) (h ▸ hv_mem j),
        fun h ↦ Finset.disjoint_left.mp hdisj (hv_mem i) (h ▸ hu_mem j),
        fun h ↦ Finset.disjoint_left.mp hdisj (hv_mem i) (h ▸ hv_mem j)⟩
  · intro K hK
    have hpos : 0 < (L K).card / 2 := by have := hL_card K hK; omega
    let i := eIdx.symm ⟨⟨K, hK⟩, ⟨0, hpos⟩⟩
    have hKof : Kof i = K := by simp [Kof, i]
    exact ⟨i, hKof ▸ hu_mem i, hKof ▸ hv_mem i⟩
  · intro K hK K' hlt
    have hcard_lt : Fintype.card (Fin (((L K).card + 1) / 2)) < Fintype.card ↥(K' ∩ L K) := by
      simpa [Fintype.card_coe] using hlt
    let idxOf : ↥(K' ∩ L K) → Fin (L K).card := fun z ↦
      (eqL ⟨K, hK⟩).symm ⟨z.1, (Finset.mem_inter.mp z.2).2⟩
    let halfMap : ↥(K' ∩ L K) → Fin (((L K).card + 1) / 2) := fun z ↦
      ⟨(idxOf z).1 / 2, by have := (idxOf z).2; omega⟩
    obtain ⟨z₁, z₂, hz_ne, heq_half⟩ := Fintype.exists_ne_map_eq_of_card_lt halfMap hcard_lt
    let idx₁ := idxOf z₁; let idx₂ := idxOf z₂
    have hidx_ne : idx₁ ≠ idx₂ := fun h ↦ hz_ne (Subtype.ext
      (congrArg (Subtype.val : ↥(L K) → V) ((eqL ⟨K, hK⟩).symm.injective h)))
    have hdiv_eq : idx₁.1 / 2 = idx₂.1 / 2 := congrArg Fin.val heq_half
    have h1 := idx₁.2; have h2 := idx₂.2; have hne12 : idx₁.1 ≠ idx₂.1 := Fin.val_ne_of_ne hidx_ne
    let j : ℕ := idx₁.1 / 2
    have hj_lt : j < (L K).card / 2 := by omega
    let p₀ : Idx := ⟨⟨K, hK⟩, ⟨j, hj_lt⟩⟩
    let i := eIdx.symm p₀
    have hu_eq := hu_at i p₀ (eIdx.apply_symm_apply p₀)
    have hv_eq := hv_at i p₀ (eIdx.apply_symm_apply p₀)
    have hz1_eq : (eqL ⟨K, hK⟩ idx₁).1 = z₁.1 := by simp [idx₁, idxOf]
    have hz2_eq : (eqL ⟨K, hK⟩ idx₂).1 = z₂.1 := by simp [idx₂, idxOf]
    rcases (by omega : (idx₁.1 = 2 * j ∧ idx₂.1 = 2 * j + 1) ∨
        (idx₁.1 = 2 * j + 1 ∧ idx₂.1 = 2 * j)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨i, by rw [hu_eq, ← (Fin.ext ha : idx₁ = ⟨2 * j, by omega⟩), hz1_eq]; exact z₁.2,
        by rw [hv_eq, ← (Fin.ext hb : idx₂ = ⟨2 * j + 1, by omega⟩), hz2_eq]; exact z₂.2⟩
    · exact ⟨i, by rw [hu_eq, ← (Fin.ext hb : idx₂ = ⟨2 * j, by omega⟩), hz2_eq]; exact z₂.2,
        by rw [hv_eq, ← (Fin.ext ha : idx₁ = ⟨2 * j + 1, by omega⟩), hz1_eq]; exact z₁.2⟩

private lemma exists_woven_covering {W V : Type*} [Finite V]
    {F : SimpleGraph V} {G : SimpleGraph W} {k m : ℕ}
    (hk : IsKWoven G k) {φ₁ : F.EdgeLabeling (Fin 2)}
    (hnoG : ¬ (G ⊑ φ₁.labelGraph 0))
    {u v : Fin m → V}
    (hdisj : ∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j)
    (R₂ : SimpleGraph V)
    (hR₂_adj : ∀ {x y : V}, R₂.Adj x y ↔
      (φ₁.labelGraph 0).Adj x y ∨ ∃ i : Fin m, s(x, y) = s(u i, v i)) :
    ∃ Y : Fin m → Set (Sym2 V),
      (∀ i, Y i ⊆ (φ₁.labelGraph 0).edgeSet) ∧
      (∀ i, ∀ e ∈ Y i, u i ∈ e ∨ v i ∈ e) ∧
      (∀ i, {e ∈ Y i | u i ∈ e}.ncard ≤ k) ∧
      (∀ i, {e ∈ Y i | v i ∈ e}.ncard ≤ k) ∧
      (∀ f : G.Copy R₂, ∃ (i : Fin m) (a b : W), G.Adj a b ∧ s(f a, f b) ∈ Y i) := by
  classical
  let R₁ := φ₁.labelGraph 0
  let Mset : Set (Sym2 V) := {e | ∃ i : Fin m, e = s(u i, v i)}
  have hM_uniq : ∀ {i : Fin m} {e : Sym2 V},
      e ∈ Mset → (u i ∈ e ∨ v i ∈ e) → e = s(u i, v i) := by
    rintro i e ⟨j, rfl⟩ hmem; by_cases hij : j = i
    · rw [hij]
    · have hd := hdisj j i hij
      rcases hmem with hu | hv
      · rcases Sym2.mem_iff.mp hu with h | h
        · exact (hd.1 h.symm).elim
        · exact (hd.2.2.1 h.symm).elim
      · rcases Sym2.mem_iff.mp hv with h | h
        · exact (hd.2.1 h.symm).elim
        · exact (hd.2.2.2 h.symm).elim
  have hhasM : ∀ f : G.Copy R₂,
      ∃ i : Fin m, ∃ a b : W, G.Adj a b ∧ s(f a, f b) = s(u i, v i) := by
    intro f; by_contra! hnoM
    exact hnoG ⟨⟨⟨f, fun {a b} hab ↦ (hR₂_adj.mp (f.toHom.map_adj hab)).elim id
      fun ⟨i, hi⟩ ↦ (hnoM i a b hab hi).elim⟩, f.injective⟩⟩
  have hind : ∀ n : ℕ, (hn : n ≤ m) → ∃ Y : Fin n → Set (Sym2 V),
      (∀ i : Fin n, Y i ⊆ R₁.edgeSet) ∧
      (∀ i : Fin n, ∀ e ∈ Y i, u ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ∈ e ∨
        v ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ∈ e) ∧
      (∀ i : Fin n, {e ∈ Y i | u ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ∈ e}.ncard ≤ k) ∧
      (∀ i : Fin n, {e ∈ Y i | v ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ∈ e}.ncard ≤ k) ∧
      (∀ i : Fin n, ∀ f : G.Copy R₂,
        (∃ a b : W, G.Adj a b ∧
          s(f a, f b) = s(u ⟨i.1, lt_of_lt_of_le i.2 hn⟩, v ⟨i.1, lt_of_lt_of_le i.2 hn⟩)) →
        (∀ j : Fin n, j.1 < i.1 → ∀ a b : W, G.Adj a b → s(f a, f b) ∉ Y j) →
        (∀ j : Fin m, i.1 < j.1 → ∀ a b : W, G.Adj a b → s(f a, f b) ≠ s(u j, v j)) →
        ∃ a b : W, G.Adj a b ∧ s(f a, f b) ∈ Y i) := by
    intro n; induction n with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro hn
      obtain ⟨Y, hY_R₁, hY_inc, hY_u, hY_v, hY_cov⟩ := ih (Nat.le_of_succ_le hn)
      let i₀ : Fin m := ⟨n, hn⟩
      let Good : G.Copy R₂ → Prop := fun f ↦
        (∃ a b : W, G.Adj a b ∧ s(f a, f b) = s(u i₀, v i₀)) ∧
        (∀ j : Fin n, ∀ a b : W, G.Adj a b → s(f a, f b) ∉ Y j) ∧
        (∀ j : Fin m, n < j.1 → ∀ a b : W, G.Adj a b → s(f a, f b) ≠ s(u j, v j))
      have hexYn : ∃ Yn : Set (Sym2 V),
          Yn ⊆ R₁.edgeSet ∧ (∀ e ∈ Yn, u i₀ ∈ e ∨ v i₀ ∈ e) ∧
          {e ∈ Yn | u i₀ ∈ e}.ncard ≤ k ∧ {e ∈ Yn | v i₀ ∈ e}.ncard ≤ k ∧
          (∀ f : G.Copy R₂, Good f → ∃ a b : W, G.Adj a b ∧ s(f a, f b) ∈ Yn) := by
        by_cases hgood : ∃ f : G.Copy R₂, Good f
        · let Fn : SimpleGraph V :=
            { Adj := fun x y ↦ ∃ f : G.Copy R₂, Good f ∧
                ∃ a b : W, G.Adj a b ∧ s(f a, f b) = s(x, y)
              symm := ⟨fun {x y} ⟨f, hf, a, b, hab, heq⟩ ↦
                ⟨f, hf, a, b, hab, heq.trans Sym2.eq_swap⟩⟩
              loopless := ⟨fun x ⟨f, _, a, b, hab, heq⟩ ↦
                G.ne_of_adj hab (f.injective
                  ((by simpa using (heq ▸ Sym2.mem_mk_left _ _ :
                      f a ∈ s(x, x)) : f a = x).trans
                    (by simpa using (heq ▸ Sym2.mem_mk_right _ _ :
                      f b ∈ s(x, x)) : f b = x).symm))⟩ }
          have hFn_uv : Fn.Adj (u i₀) (v i₀) :=
            let ⟨f, hf⟩ := hgood; let ⟨a, b, hab, heq⟩ := hf.1; ⟨f, hf, a, b, hab, heq⟩
          have hFn_le : Fn ≤ R₂ := by
            rintro x y ⟨f, _, a, b, hab, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1 ▸ h2 ▸ f.toHom.map_adj hab
            · exact h1 ▸ h2 ▸ (f.toHom.map_adj hab).symm
          have hFn_all : ∀ g : G.Copy Fn,
              ∃ x y : W, G.Adj x y ∧ s(g x, g y) = s(u i₀, v i₀) := by
            intro g; by_contra! hnot
            let g' : G.Copy R₂ := (Copy.ofLE Fn R₂ hFn_le).comp g
            have hg_Y : ∀ j : Fin n, ∀ a b : W, G.Adj a b → s(g' a, g' b) ∉ Y j := by
              intro j a b hab hmem
              obtain ⟨f, hf, x, y, hxy, heq⟩ := g.toHom.map_adj hab
              exact hf.2.1 j x y hxy (heq ▸ hmem)
            have hg_gt : ∀ j : Fin m, n < j.1 → ∀ a b : W, G.Adj a b →
                s(g' a, g' b) ≠ s(u j, v j) := by
              intro j hj a b hab heq'
              obtain ⟨f, hf, x, y, hxy, heq⟩ := g.toHom.map_adj hab
              exact hf.2.2 j hj x y hxy (heq.trans heq')
            let Sidx : Finset (Fin m) := Finset.univ.filter fun j ↦
              ∃ a b : W, G.Adj a b ∧ s(g' a, g' b) = s(u j, v j)
            have hS_ne : Sidx.Nonempty :=
              let ⟨j, a, b, hab, heq⟩ := hhasM g'
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hab, heq⟩⟩
            let j₀ := Sidx.max' hS_ne
            have hj₀_mem := Sidx.max'_mem hS_ne
            have hj₀_lt : j₀.1 < n := by
              have hne : j₀ ≠ i₀ := fun heq ↦
                let ⟨a, b, hab, hgab⟩ := (Finset.mem_filter.mp hj₀_mem).2
                hnot a b hab (heq ▸ hgab)
              have hle : j₀.1 ≤ n := by
                by_contra! hgt
                obtain ⟨a, b, hab, hgab⟩ := (Finset.mem_filter.mp hj₀_mem).2
                exact hg_gt j₀ hgt a b hab hgab
              have hval_ne : j₀.1 ≠ n := fun h ↦ hne (Fin.ext h)
              omega
            obtain ⟨a, b, hab, hmem⟩ := hY_cov ⟨j₀.1, hj₀_lt⟩ g'
              (Finset.mem_filter.mp hj₀_mem).2 (fun l _ a b hab ↦ hg_Y l a b hab)
              (fun l hl a b hab heq ↦ Nat.not_lt.mpr
                (Finset.le_max' Sidx l
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hab, heq⟩))
                hl)
            exact hg_Y ⟨j₀.1, hj₀_lt⟩ a b hab hmem
          obtain ⟨Yn, hsub, hinc, hu_c, hv_c, hcov⟩ := hk.elim Fn (u i₀) (v i₀) hFn_uv hFn_all
          refine ⟨Yn, fun e he ↦ ?_, hinc, hu_c, hv_c, fun f hf ↦ ?_⟩
          · obtain ⟨he_Fn, he_ne⟩ := hsub he
            have he_R₂ : e ∈ R₂.edgeSet := SimpleGraph.edgeSet_mono hFn_le he_Fn
            induction e using Sym2.inductionOn with | hf x y =>
            rcases hR₂_adj.mp he_R₂ with h1 | hm
            · exact h1
            · exact (he_ne (hM_uniq hm (hinc s(x, y) he))).elim
          · exact hcov ⟨⟨f, fun {a b} hab ↦ ⟨f, hf, a, b, hab, rfl⟩⟩, f.injective⟩
        · exact ⟨∅, Set.empty_subset _, fun _ h ↦ h.elim, by simp, by simp,
            fun f hf ↦ (hgood ⟨f, hf⟩).elim⟩
      let Yn := hexYn.choose; have hYn_spec := hexYn.choose_spec
      let Y' : Fin (n + 1) → Set (Sym2 V) := fun i ↦ if hi : i.1 < n then Y ⟨i.1, hi⟩ else Yn
      have hY'_lt : ∀ j : Fin n, Y' ⟨j.1, by omega⟩ = Y j := fun j ↦ by
        dsimp only [Y']; split_ifs with h
        · rfl
        · exact absurd j.2 h
      refine ⟨Y', fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [Y']; split_ifs with hi
        · exact hY_R₁ ⟨i.1, hi⟩
        · exact hYn_spec.1
      · dsimp only [Y']; split_ifs with hi
        · exact hY_inc ⟨i.1, hi⟩
        · have hieq : (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin m) = i₀ :=
            Fin.ext (by have hi_lt := i.isLt; change i.1 = n; omega)
          rw [hieq]; exact hYn_spec.2.1
      · dsimp only [Y']; split_ifs with hi
        · exact hY_u ⟨i.1, hi⟩
        · have hieq : (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin m) = i₀ :=
            Fin.ext (by have hi_lt := i.isLt; change i.1 = n; omega)
          rw [hieq]; exact hYn_spec.2.2.1
      · dsimp only [Y']; split_ifs with hi
        · exact hY_v ⟨i.1, hi⟩
        · have hieq : (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin m) = i₀ :=
            Fin.ext (by have hi_lt := i.isLt; change i.1 = n; omega)
          rw [hieq]; exact hYn_spec.2.2.2.1
      · intro f hhas havoidY havoidM
        dsimp only [Y']; split_ifs with hi
        · exact hY_cov ⟨i.1, hi⟩ f hhas
            (fun j hj a b hab ↦ (hY'_lt j) ▸ havoidY ⟨j.1, by omega⟩ hj a b hab) havoidM
        · have hieq : (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin m) = i₀ :=
            Fin.ext (by have hi_lt := i.isLt; change i.1 = n; omega)
          rw [hieq] at hhas
          refine hYn_spec.2.2.2.2 f ⟨hhas, fun j a b hab ↦ ?_, fun j hj ↦ ?_⟩
          · exact (hY'_lt j) ▸ havoidY ⟨j.1, by omega⟩ (by change j.1 < i.1; omega) a b hab
          · exact havoidM j (by have hi_lt := i.isLt; omega)
  obtain ⟨Y, hY_R₁, hY_inc, hY_u, hY_v, hY_cov⟩ := hind m le_rfl
  refine ⟨Y, hY_R₁, hY_inc, hY_u, hY_v, fun f ↦ ?_⟩
  by_contra! hnone
  let Sidx : Finset (Fin m) := Finset.univ.filter fun i ↦
    ∃ a b : W, G.Adj a b ∧ s(f a, f b) = s(u i, v i)
  have hS_ne : Sidx.Nonempty :=
    let ⟨i, a, b, hab, heq⟩ := hhasM f
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hab, heq⟩⟩
  let i₀ := Sidx.max' hS_ne
  obtain ⟨a, b, hab, hmem⟩ := hY_cov i₀ f (Finset.mem_filter.mp (Sidx.max'_mem hS_ne)).2
    (fun j _ x y hxy ↦ hnone j x y hxy)
    (fun j hj x y hxy heq ↦ Nat.not_lt.mpr
      (Finset.le_max' Sidx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, heq⟩)) hj)
  exact hnone i₀ a b hab hmem

/-- **Proposition 3.1** (`\label{prop:woven}`, `paper.tex:525-619`): If `G` is `k`-woven,
`a ≥ 1`, `b ≥ 2`, and `t ≥ 4k + 2(r(G, K_{b-1}) + (a - 1)(b - 1)) + (a - 1)`, then
`(G, K_t)` and `(G, K_t · a K_b)` are Ramsey equivalent. -/
theorem prop_woven {W : Type*} [Finite W] {G : SimpleGraph W} {k a b t : ℕ}
    (hk : IsKWoven G k) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (ht : 4 * k + 2 * (edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin (b - 1))) +
      (a - 1) * (b - 1)) + (a - 1) ≤ t) :
    AreRamseyEquiv G (⊤ : SimpleGraph (Fin t)) G (cliqueAttachedCliques t a b) := by
  classical
  rw [areRamseyEquiv_iff]
  intro V _ F
  constructor
  · intro hR; by_contra hnot
    rw [isEdgeRamsey₂_iff] at hnot
    obtain ⟨φ₁, hφ₁⟩ := not_forall.mp hnot
    obtain ⟨hnoG, hnoK⟩ := not_or.mp hφ₁
    have hW_ne : Nonempty W := by
      by_contra hW_empty; rw [not_nonempty_iff] at hW_empty
      exact hnoG ⟨⟨⟨isEmptyElim, fun {x} ↦ hW_empty.elim x⟩, fun {x} ↦ hW_empty.elim x⟩⟩
    have hfinb : Nonempty (Fin (b - 1)) := ⟨⟨0, by omega⟩⟩
    let r := edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin (b - 1)))
    have hr_pos : 1 ≤ r := edgeRamseyNumber₂_pos G (⊤ : SimpleGraph (Fin (b - 1)))
    have hat : a ≤ t := by omega
    have h_ta : r + (a - 1) * (b - 1) ≤ t - (a - 1) := by omega
    have := Fintype.ofFinite V
    let R₁ := φ₁.labelGraph 0; let B₁ := φ₁.labelGraph 1
    let U : Finset V → Finset V := uSet F B₁ r a b
    let L : Finset V → Finset V := fun K ↦ K \ U K
    let familyPred : Finset (Finset V) → Prop := fun ℬ ↦
      (∀ K ∈ ℬ, B₁.IsNClique t K) ∧ (ℬ : Set (Finset V)).Pairwise fun K K' ↦ (K ∩ K').card < a
    let allFam := (Finset.univ : Finset (Finset (Finset V))).filter familyPred
    obtain ⟨ℬ, hℬ_mem, hℬ_max⟩ := Finset.exists_max_image allFam Finset.card
      ⟨∅, by simp [allFam, familyPred]⟩
    obtain ⟨hℬ_cl, hℬ_inter⟩ := (Finset.mem_filter.mp hℬ_mem).2
    have hℬ_maximal : ∀ K' : Finset V, B₁.IsNClique t K' → K' ∉ ℬ →
        ∃ K ∈ ℬ, a ≤ (K ∩ K').card := by
      intro K' hK' hnot_mem; by_contra! hsmall
      have hmem' : insert K' ℬ ∈ allFam := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro K hK; rcases Finset.mem_insert.mp hK with rfl | hK
          · exact hK'
          · exact hℬ_cl K hK
        · intro K₁ hK₁ K₂ hK₂ hne
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hK₁ hK₂
          rcases hK₁ with rfl | hK₁ <;> rcases hK₂ with rfl | hK₂
          · exact (hne rfl).elim
          · rw [Finset.inter_comm]; exact hsmall K₂ hK₂
          · exact hsmall K₁ hK₁
          · exact hℬ_inter hK₁ hK₂ hne
      have hcard_le := hℬ_max (insert K' ℬ) hmem'
      rw [Finset.card_insert_of_notMem hnot_mem] at hcard_le; omega
    have hU_card : ∀ K ∈ ℬ, (U K).card ≤ a - 1 := fun K hK ↦
      card_uSet_lt hat hnoG hnoK (hℬ_cl K hK)
    have hL_card : ∀ K ∈ ℬ, 2 ≤ (L K).card := by
      intro K hK
      have h1 := Finset.card_sdiff_add_card_eq_card (uSet_subset (F := F) (B₁ := B₁)
        (r := r) (a := a) (b := b) (K := K))
      have h2 := hU_card K hK; have h3 := (hℬ_cl K hK).card_eq
      change (L K).card + (U K).card = K.card at h1; omega
    have hL_disj : (ℬ : Set (Finset V)).PairwiseDisjoint L := by
      intro K₁ hK₁ K₂ hK₂ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [Finset.mem_sdiff] at hx₁ hx₂
      have hinter_sub := inter_subset_uSet (φ₁.labelGraph_le (k := 1)) h_ta
        (hℬ_cl K₁ hK₁) (hℬ_cl K₂ hK₂) (hℬ_inter hK₁ hK₂ hne)
      exact hx₁.2 (Finset.mem_inter.mp (hinter_sub (Finset.mem_inter.mpr ⟨hx₁.1, hx₂.1⟩))).1
    obtain ⟨m, u, v, Kof, huv_ne, huv_B₁, hKof, hdisj, hcoverℬ, hpig⟩ :=
      matching_edges_on_disjoint ℬ L (fun _ _ ↦ Finset.sdiff_subset) hℬ_cl hL_card hL_disj
    let Mset : Set (Sym2 V) := {e | ∃ i : Fin m, e = s(u i, v i)}
    let φ₂ : F.EdgeLabeling (Fin 2) := fun e ↦ if e.1 ∈ Mset then 0 else φ₁ e
    let R₂ := φ₂.labelGraph 0
    have hR₂_adj : ∀ {x y : V}, R₂.Adj x y ↔
        R₁.Adj x y ∨ ∃ i : Fin m, s(x, y) = s(u i, v i) := by
      intro x y; rw [EdgeLabeling.labelGraph_adj]; constructor
      · rintro ⟨hF, hc⟩; dsimp only [φ₂] at hc; split_ifs at hc with hm
        · exact Or.inr hm
        · exact Or.inl ((EdgeLabeling.labelGraph_adj x y).mpr ⟨hF, hc⟩)
      · rintro (h1 | hm)
        · rw [EdgeLabeling.labelGraph_adj] at h1
          refine ⟨h1.1, ?_⟩; dsimp only [φ₂]; split_ifs <;> [rfl; exact h1.2]
        · obtain ⟨i, hi⟩ := hm
          have hadj : F.Adj (u i) (v i) := (φ₁.labelGraph_le (k := 1)) (huv_B₁ i)
          have hF : F.Adj x y := by
            rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact hadj; exact hadj.symm]
          refine ⟨hF, ?_⟩; dsimp only [φ₂]; split_ifs with h
          · rfl
          · exact (h ⟨i, hi⟩).elim
    obtain ⟨Y, hY_R₁, hY_inc, hY_u, hY_v, hY_cov⟩ :=
      exists_woven_covering hk hnoG hdisj R₂ hR₂_adj
    let Yall : Set (Sym2 V) := ⋃ i : Fin m, Y i
    let φ₃ : F.EdgeLabeling (Fin 2) := fun e ↦
      if e.1 ∈ Mset then 0 else if e.1 ∈ Yall then 1 else φ₁ e
    let R₃ := φ₃.labelGraph 0; let B₃ := φ₃.labelGraph 1
    have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
    have hnoG₃ : ¬ (G ⊑ R₃) := by
      rintro ⟨g⟩
      have hR₃_le_R₂ : R₃ ≤ R₂ := by
        intro x y hxy; rw [EdgeLabeling.labelGraph_adj] at hxy ⊢
        obtain ⟨hF, hc⟩ := hxy; refine ⟨hF, ?_⟩
        dsimp only [φ₃, φ₂] at hc ⊢
        split_ifs at hc ⊢ <;> first | rfl | exact (one_ne_zero hc).elim | exact hc
      obtain ⟨i, a₀, b₀, hab₀, hmem⟩ := hY_cov ((Copy.ofLE R₃ R₂ hR₃_le_R₂).comp g)
      obtain ⟨_, hc₃⟩ := (EdgeLabeling.labelGraph_adj _ _).mp (g.toHom.map_adj hab₀)
      have hnotM : s(g a₀, g b₀) ∉ Mset := by
        rintro ⟨j, hj⟩
        have h1 : s(g a₀, g b₀) ∈ R₁.edgeSet := hY_R₁ i hmem
        rw [hj, R₁.mem_edgeSet] at h1
        have h2 := huv_B₁ j
        rw [EdgeLabeling.labelGraph_adj] at h1 h2
        exact zero_ne_one (h1.2.symm.trans h2.2)
      have hmemY : s(g a₀, g b₀) ∈ Yall := Set.mem_iUnion.mpr ⟨i, hmem⟩
      dsimp only [φ₃] at hc₃; split_ifs at hc₃ with hm hy
      · exact (hnotM hm).elim
      · exact one_ne_zero hc₃
      · exact (hy hmemY).elim
    have hnoKt₃ : ¬ ((⊤ : SimpleGraph (Fin t)) ⊑ B₃) := by
      rintro ⟨f⟩
      let K' : Finset V := Finset.univ.image f
      have hK'_card : K'.card = t := by
        have hinj : Function.Injective (fun i : Fin t ↦ f i) := f.injective
        dsimp only [K']
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hK'_B₃ : B₃.IsNClique t K' := by
        refine ⟨fun x hx y hy hxy ↦ ?_, hK'_card⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact f.toHom.map_adj (fun h ↦ hxy (by rw [h]))
      have hK'_F : F.IsNClique t K' := hK'_B₃.mono (φ₃.labelGraph_le (k := 1))
      have hnot_R₃ : ∀ x ∈ K', ∀ y ∈ K', ¬ R₃.Adj x y := fun x hx y hy hR ↦ by
        rcases eq_or_ne x y with rfl | hne
        · exact R₃.loopless.irrefl x hR
        · have hB := hK'_B₃.isClique hx hy hne
          rw [EdgeLabeling.labelGraph_adj] at hR hB
          exact zero_ne_one (hR.2.symm.trans hB.2)
      have hR₁_not_M : ∀ {x y : V} (hF : F.Adj x y),
          φ₁ ⟨s(x, y), hF⟩ = 0 → s(x, y) ∉ Mset := by
        rintro x y hF hc ⟨j, hj⟩
        have hB := huv_B₁ j; rw [EdgeLabeling.labelGraph_adj] at hB
        have heq_e : (⟨s(x, y), hF⟩ : F.edgeSet) = ⟨s(u j, v j), hB.1⟩ := Subtype.ext hj
        rw [heq_e] at hc; exact zero_ne_one (hc.symm.trans hB.2)
      have hM_red : ∀ i, u i ∈ K' → v i ∈ K' → False := fun i hui hvi ↦ by
        refine hnot_R₃ (u i) hui (v i) hvi ?_
        rw [EdgeLabeling.labelGraph_adj]
        have hm : s(u i, v i) ∈ Mset := ⟨i, rfl⟩
        refine ⟨(φ₁.labelGraph_le (k := 1)) (huv_B₁ i), ?_⟩
        dsimp only [φ₃]; split_ifs; rfl
      by_cases hK'in : K' ∈ ℬ
      · obtain ⟨i, hui, hvi⟩ := hcoverℬ K' hK'in
        exact hM_red i (Finset.mem_sdiff.mp hui).1 (Finset.mem_sdiff.mp hvi).1
      · by_cases hsubU : ∀ K ∈ ℬ, K ∩ K' ⊆ U K
        · have hnotB₁ : ¬ B₁.IsNClique t K' := fun hB₁ ↦ by
            obtain ⟨K, hK, hbig⟩ := hℬ_maximal K' hB₁ hK'in
            have hle : (K ∩ K').card ≤ (U K).card := Finset.card_le_card (hsubU K hK)
            have := hU_card K hK; omega
          have hex_R₁ : ∃ x ∈ K', ∃ y ∈ K', R₁.Adj x y := by
            by_contra! hno
            refine hnotB₁ ⟨fun x hx y hy hxy ↦ ?_, hK'_card⟩
            have hF := hK'_F.isClique hx hy hxy
            rw [EdgeLabeling.labelGraph_adj]; refine ⟨hF, ?_⟩
            rcases hfin2 (φ₁ ⟨s(x, y), hF⟩) with hc | hc
            · exact (hno x hx y hy ((EdgeLabeling.labelGraph_adj x y).mpr ⟨hF, hc⟩)).elim
            · exact hc
          obtain ⟨x, hx, y, hy, hR₁xy⟩ := hex_R₁
          refine hnot_R₃ x hx y hy ?_
          rw [EdgeLabeling.labelGraph_adj] at hR₁xy ⊢
          obtain ⟨hF, hc⟩ := hR₁xy
          have hnotY : s(x, y) ∉ Yall := fun hmem ↦ by
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
            have hLmem : ∀ z, z ∈ L (Kof i) → z ∈ K' → False := fun z hzL hzK' ↦
              (Finset.mem_sdiff.mp hzL).2 (hsubU (Kof i) (hKof i).1
                (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hzL).1, hzK'⟩))
            rcases hY_inc i s(x, y) hi with hu | hv
            · rcases Sym2.mem_iff.mp hu with rfl | rfl
              · exact hLmem (u i) (hKof i).2.1 hx
              · exact hLmem (u i) (hKof i).2.1 hy
            · rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact hLmem (v i) (hKof i).2.2 hx
              · exact hLmem (v i) (hKof i).2.2 hy
          have hnotM : s(x, y) ∉ Mset := hR₁_not_M hF hc
          refine ⟨hF, ?_⟩; dsimp only [φ₃]; split_ifs; exact hc
        · by_cases hbigInt : ∃ K ∈ ℬ, ((L K).card + 1) / 2 + (U K).card < (K ∩ K').card
          · obtain ⟨K, hK, hlt_big⟩ := hbigInt
            have hle_split : (K ∩ K').card ≤ (K' ∩ L K).card + (U K).card := by
              have hsub : K ∩ K' ⊆ (K' ∩ L K) ∪ U K := fun x hx ↦ by
                rw [Finset.mem_inter] at hx
                by_cases hxU : x ∈ U K
                · exact Finset.mem_union_right _ hxU
                · exact Finset.mem_union_left _
                    (Finset.mem_inter.mpr ⟨hx.2, Finset.mem_sdiff.mpr ⟨hx.1, hxU⟩⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            obtain ⟨i, hui, hvi⟩ := hpig K hK K' (by omega)
            exact hM_red i (Finset.mem_inter.mp hui).1 (Finset.mem_inter.mp hvi).1
          · push Not at hsubU hbigInt
            let Vint : Finset V := ℬ.biUnion fun K ↦ K' ∩ L K
            have hVint_ne : Vint.Nonempty := by
              obtain ⟨K, hK, hnot⟩ := hsubU
              obtain ⟨x, hx, hnx⟩ := Finset.not_subset.mp hnot
              rw [Finset.mem_inter] at hx
              exact ⟨x, Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_inter.mpr
                ⟨hx.2, Finset.mem_sdiff.mpr ⟨hx.1, hnx⟩⟩⟩⟩
            let ER : Finset (Sym2 V) := R₁.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K'
            have hER_deg : ∀ v₀ ∈ Vint, 2 * k + 1 ≤ (ER.filter fun e ↦ v₀ ∈ e).card := by
              intro v₀ hv₀
              obtain ⟨K, hK, hv₀_mem⟩ := Finset.mem_biUnion.mp hv₀
              obtain ⟨hv₀K', hv₀L⟩ := Finset.mem_inter.mp hv₀_mem
              obtain ⟨hv₀K, hv₀nU⟩ := Finset.mem_sdiff.mp hv₀L
              let Sblue := (K' \ K).filter fun w ↦ B₁.Adj v₀ w
              have hSblue_lt : Sblue.card < r + (a - 1) * (b - 1) := by
                by_contra! hge
                refine hv₀nU (mem_uSet.mpr ⟨hv₀K, Sblue, fun w hw ↦ ?_, fun x hx y hy hxy ↦ ?_,
                  hge⟩)
                · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
                  exact ⟨hw2, (Finset.mem_sdiff.mp hw1).2⟩
                · exact hK'_F.isClique (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
                    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1 hxy
              have hK'sdiff_card : 2 * k + (r + (a - 1) * (b - 1)) ≤ (K' \ K).card := by
                have hle := hbigInt K hK
                have hLK : (L K).card + (U K).card = t := by
                  have := Finset.card_sdiff_add_card_eq_card (uSet_subset (F := F) (B₁ := B₁)
                    (r := r) (a := a) (b := b) (K := K))
                  rw [(hℬ_cl K hK).card_eq] at this; exact this
                have h1 : (K' \ K).card + (K ∩ K').card = t := by
                  rw [Finset.inter_comm]; have := Finset.card_sdiff_add_card_inter K' K; omega
                have hUle := hU_card K hK; omega
              let Sred := (K' \ K).filter fun w ↦ ¬ B₁.Adj v₀ w
              have hSred_card : 2 * k + 1 ≤ Sred.card := by
                have hsub : K' \ K ⊆ Sred ∪ Sblue := fun w hw ↦ by
                  by_cases hwb : B₁.Adj v₀ w
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwb⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwb⟩)
                have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
              let gMap : Sred → {e // e ∈ ER.filter fun e ↦ v₀ ∈ e} := fun ⟨w, hw⟩ ↦ by
                obtain ⟨hw_sdiff, hnotB⟩ := Finset.mem_filter.mp hw
                obtain ⟨hwK', hw_nK⟩ := Finset.mem_sdiff.mp hw_sdiff
                have hF : F.Adj v₀ w := hK'_F.isClique hv₀K' hwK' (fun h ↦ hw_nK (h ▸ hv₀K))
                have hR₁ : R₁.Adj v₀ w := by
                  rw [EdgeLabeling.labelGraph_adj] at hnotB ⊢; refine ⟨hF, ?_⟩
                  rcases hfin2 (φ₁ ⟨s(v₀, w), hF⟩) with hc | hc
                  · exact hc
                  · exact (hnotB ⟨hF, hc⟩).elim
                refine ⟨s(v₀, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨R₁.mem_edgeFinset.mpr hR₁, fun x hx ↦ ?_⟩, Sym2.mem_mk_left _ _⟩⟩
                rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact hv₀K'; exact hwK']
              have hg_inj : Function.Injective gMap := by
                rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
                rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, rfl⟩ | ⟨h1, _⟩
                · rfl
                · exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂).1).2
                    (h1 ▸ hv₀K)).elim
              calc 2 * k + 1 ≤ Sred.card := hSred_card
                _ = Fintype.card Sred := (Fintype.card_coe Sred).symm
                _ ≤ Fintype.card {e // e ∈ ER.filter fun e ↦ v₀ ∈ e} :=
                    Fintype.card_le_of_injective gMap hg_inj
                _ = (ER.filter fun e ↦ v₀ ∈ e).card := Fintype.card_coe _
            have hsum_le : (2 * k + 1) * Vint.card ≤ 2 * ER.card := by
              have h1 : (2 * k + 1) * Vint.card ≤
                  ∑ v₀ ∈ Vint, (ER.filter fun e ↦ v₀ ∈ e).card := by
                calc (2 * k + 1) * Vint.card = ∑ _v₀ ∈ Vint, (2 * k + 1) := by simp [Nat.mul_comm]
                  _ ≤ ∑ v₀ ∈ Vint, (ER.filter fun e ↦ v₀ ∈ e).card := Finset.sum_le_sum hER_deg
              have h2 : ∑ v₀ ∈ Vint, (ER.filter fun e ↦ v₀ ∈ e).card =
                  ∑ e ∈ ER, (Vint.filter fun v₀ ↦ v₀ ∈ e).card := by
                simp only [Finset.card_filter]; rw [Finset.sum_comm]
              have h3 : ∀ e ∈ ER, (Vint.filter fun v₀ ↦ v₀ ∈ e).card ≤ 2 := fun e _ ↦ by
                induction e using Sym2.inductionOn with | hf x y =>
                have hsub : Vint.filter (fun v₀ ↦ v₀ ∈ s(x, y)) ⊆
                    ({x, y} : Finset V) := fun z hz ↦ by
                  rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hz).2 with rfl | rfl <;> simp
                exact (Finset.card_le_card hsub).trans Finset.card_le_two
              have h4 : ∑ e ∈ ER, (Vint.filter fun v₀ ↦ v₀ ∈ e).card ≤ 2 * ER.card := by
                calc ∑ e ∈ ER, (Vint.filter fun v₀ ↦ v₀ ∈ e).card
                    ≤ ∑ _e ∈ ER, 2 := Finset.sum_le_sum h3
                  _ = 2 * ER.card := by simp [Nat.mul_comm]
              omega
            have hVint_pos : 1 ≤ Vint.card := Finset.card_pos.mpr hVint_ne
            have hER_big : k * Vint.card < ER.card := by
              have : 2 * (k * Vint.card) + Vint.card = (2 * k + 1) * Vint.card := by ring
              omega
            let Yat : V → Finset (Sym2 V) := fun x ↦
              if hx : ∃ i : Fin m, x = u i ∨ x = v i then
                ER.filter fun e ↦ e ∈ Y hx.choose ∧ x ∈ e
              else ∅
            have hYat_card : ∀ x, (Yat x).card ≤ k := fun x ↦ by
              dsimp only [Yat]; split_ifs with hx
              · have hsub : (↑(ER.filter fun e ↦ e ∈ Y hx.choose ∧ x ∈ e) : Set (Sym2 V)) ⊆
                    {e ∈ Y hx.choose | x ∈ e} := fun e he ↦ by
                  rw [Finset.mem_coe, Finset.mem_filter] at he; exact he.2
                have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
                rw [Set.ncard_coe_finset] at hnc
                rcases hx.choose_spec with hxeq | hxeq
                · have hle := hY_u hx.choose; rw [← hxeq] at hle; exact hnc.trans hle
                · have hle := hY_v hx.choose; rw [← hxeq] at hle; exact hnc.trans hle
              · simp
            have hER_Y_sub : ER.filter (fun e ↦ e ∈ Yall) ⊆ Vint.biUnion Yat := by
              intro e he
              obtain ⟨heER, heY⟩ := Finset.mem_filter.mp he
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp heY
              have hxK' : ∀ x ∈ e, x ∈ K' := (Finset.mem_filter.mp heER).2
              have huniq_i : ∀ x (hx : ∃ j : Fin m, x = u j ∨ x = v j),
                  (x = u i ∨ x = v i) → hx.choose = i := by
                intro x hx hxi; by_contra hne; have hd := hdisj hx.choose i hne
                rcases hx.choose_spec with h1 | h1 <;> rcases hxi with h2 | h2
                · exact hd.1 (h1.symm.trans h2)
                · exact hd.2.1 (h1.symm.trans h2)
                · exact hd.2.2.1 (h1.symm.trans h2)
                · exact hd.2.2.2 (h1.symm.trans h2)
              have hput : ∀ x, x ∈ e → (x = u i ∨ x = v i) → x ∈ L (Kof i) →
                  e ∈ Vint.biUnion Yat := fun x hxe hxo hxL ↦ by
                refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr
                  ⟨Kof i, (hKof i).1, Finset.mem_inter.mpr ⟨hxK' x hxe, hxL⟩⟩, ?_⟩
                dsimp only [Yat]; split_ifs with hx
                · rw [Finset.mem_filter, huniq_i x hx hxo]; exact ⟨heER, hi, hxe⟩
                · exact (hx ⟨i, hxo⟩).elim
              rcases hY_inc i e hi with hu | hv
              · exact hput (u i) hu (Or.inl rfl) (hKof i).2.1
              · exact hput (v i) hv (Or.inr rfl) (hKof i).2.2
            have hY_small : (ER.filter fun e ↦ e ∈ Yall).card ≤ k * Vint.card := by
              calc (ER.filter fun e ↦ e ∈ Yall).card
                  ≤ (Vint.biUnion Yat).card := Finset.card_le_card hER_Y_sub
                _ ≤ ∑ x ∈ Vint, (Yat x).card := Finset.card_biUnion_le
                _ ≤ ∑ _x ∈ Vint, k := Finset.sum_le_sum fun x _ ↦ hYat_card x
                _ = k * Vint.card := by simp [Nat.mul_comm]
            have hsurv : (ER \ ER.filter fun e ↦ e ∈ Yall).Nonempty := by
              refine Finset.card_pos.mp ?_
              have := Finset.card_sdiff_add_card_eq_card
                (Finset.filter_subset (fun e ↦ e ∈ Yall) ER)
              omega
            obtain ⟨e, he⟩ := hsurv
            obtain ⟨heER, he_nfilt⟩ := Finset.mem_sdiff.mp he
            have heR₁ : e ∈ R₁.edgeSet := R₁.mem_edgeFinset.mp (Finset.mem_filter.mp heER).1
            have he_nY : e ∉ Yall := fun hmem ↦ he_nfilt (Finset.mem_filter.mpr ⟨heER, hmem⟩)
            have he_K' : ∀ z ∈ e, z ∈ K' := (Finset.mem_filter.mp heER).2
            induction e using Sym2.inductionOn with | hf x y =>
            have hR₁xy : R₁.Adj x y := heR₁
            refine hnot_R₃ x (he_K' x (Sym2.mem_mk_left _ _))
              y (he_K' y (Sym2.mem_mk_right _ _)) ?_
            rw [EdgeLabeling.labelGraph_adj] at hR₁xy ⊢
            obtain ⟨hF, hc⟩ := hR₁xy
            have he_nM : s(x, y) ∉ Mset := hR₁_not_M hF hc
            refine ⟨hF, ?_⟩; dsimp only [φ₃]; split_ifs; exact hc
    exact (isEdgeRamsey₂_iff.mp hR φ₃).elim hnoG₃ hnoKt₃
  · exact fun hR ↦ hR.mono_target (IsContained.refl _)
      (top_isContained_cliqueAttachedCliques t a b)

end PropWoven

end Papers.arxiv_2206_03898
