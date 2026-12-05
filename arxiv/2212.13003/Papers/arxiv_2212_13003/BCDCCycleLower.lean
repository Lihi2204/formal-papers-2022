module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Ba, Heping Zhang, "The structure
   connectivity of Data Center Networks", arXiv:2212.13003, https://arxiv.org/abs/2212.13003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13003.BCDCNeighborhood
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph


/-!
# Cycle-Structure Connectivity Lower Bound for the BCDC Graph $B_n$

This module formalizes Section 4 (Lemma 4.13) of Ba--Zhang (`arXiv:2212.13003v1`), proving the
lower bound on the $C_k$-structure connectivity $\kappa(B_n; C_k)$ of the $n$-dimensional BCDC
graph $B_n$ (`bcdcGraph n`) for $n \ge 5$ and $3 \le k \le 2n$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Lemma 4.13 (lower bound):
  `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_cycle_ge`.

## Source correspondence

* `arxiv.tex:637-662` (Section 4):
  * Lemma 4.13 (`arxiv.tex:637-662`): `structureConnectivity_bcdcGraph_cycle_ge`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2212_13003


private def finStep {k : ℕ} (hk : 0 < k) (a : Fin k) (t : ℕ) : Fin k :=
  ⟨(a.1 + t) % k, Nat.mod_lt _ hk⟩

private def finBack {k : ℕ} (hk : 0 < k) (a : Fin k) (t : ℕ) : Fin k :=
  ⟨(a.1 + (k - t % k)) % k, Nat.mod_lt _ hk⟩

private theorem cycleGraph_adj_of_succ {k : ℕ} (hk : 3 ≤ k) (x y : Fin k)
    (h : y.1 = (x.1 + 1) % k) : (cycleGraph k).Adj x y := by
  rw [cycleGraph_adj']
  right
  rw [Fin.val_sub, h]
  by_cases hx : x.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hx, show k - x.1 + (x.1 + 1) = k + 1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hxeq : x.1 = k - 1 := by omega
    rw [hxeq, show k - 1 + 1 = k by omega, Nat.mod_self, add_zero,
      show k - (k - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]

private theorem cycleGraph_induce_reachable_step {k : ℕ} (hk : 3 ≤ k) {D : Set (Fin k)}
    (a : Fin k) :
    ∀ t : ℕ, (∀ i ≤ t, finStep (by omega) a i ∉ D) →
      ∀ (ha : a ∉ D) (hb : finStep (by omega) a t ∉ D),
        ((cycleGraph k).induce Dᶜ).Reachable ⟨a, ha⟩ ⟨finStep (by omega) a t, hb⟩
  | 0, _, ha, hb => by
      have heq : (⟨a, ha⟩ : ↑Dᶜ) = ⟨finStep (by omega) a 0, hb⟩ :=
        Subtype.ext (Fin.ext (by simp [finStep, Nat.mod_eq_of_lt a.2]))
      rw [heq]
  | t + 1, h, ha, hb => by
      have ht : finStep (by omega) a t ∉ D := h t (Nat.le_succ t)
      have hprev := cycleGraph_induce_reachable_step hk a t
        (fun i hi ↦ h i (Nat.le_succ_of_le hi)) ha ht
      have hadj : ((cycleGraph k).induce Dᶜ).Adj
          ⟨finStep (by omega) a t, ht⟩ ⟨finStep (by omega) a (t + 1), hb⟩ := by
        change (cycleGraph k).Adj (finStep (by omega) a t) (finStep (by omega) a (t + 1))
        apply cycleGraph_adj_of_succ hk
        dsimp only [finStep]
        rw [Nat.mod_add_mod, add_assoc]
      exact hprev.trans hadj.reachable

private theorem cycleGraph_induce_reachable_back {k : ℕ} (hk : 3 ≤ k) {D : Set (Fin k)}
    (a : Fin k) :
    ∀ t : ℕ, t < k → (∀ i ≤ t, finBack (by omega) a i ∉ D) →
      ∀ (ha : a ∉ D) (hb : finBack (by omega) a t ∉ D),
        ((cycleGraph k).induce Dᶜ).Reachable ⟨a, ha⟩ ⟨finBack (by omega) a t, hb⟩
  | 0, _, _, ha, hb => by
      have heq : (⟨a, ha⟩ : ↑Dᶜ) = ⟨finBack (by omega) a 0, hb⟩ :=
        Subtype.ext (Fin.ext (by simp [finBack, Nat.mod_eq_of_lt a.2]))
      rw [heq]
  | t + 1, hlt, h, ha, hb => by
      have ht : finBack (by omega) a t ∉ D := h t (Nat.le_succ t)
      have hprev := cycleGraph_induce_reachable_back hk a t (by omega)
        (fun i hi ↦ h i (Nat.le_succ_of_le hi)) ha ht
      have hadj : ((cycleGraph k).induce Dᶜ).Adj
          ⟨finBack (by omega) a (t + 1), hb⟩ ⟨finBack (by omega) a t, ht⟩ := by
        change (cycleGraph k).Adj (finBack (by omega) a (t + 1)) (finBack (by omega) a t)
        apply cycleGraph_adj_of_succ hk
        dsimp only [finBack]
        rw [Nat.mod_eq_of_lt (show t + 1 < k by omega),
          Nat.mod_eq_of_lt (show t < k by omega), Nat.mod_add_mod]
        congr 1; omega
      exact hprev.trans hadj.symm.reachable

private theorem cycleGraph_delete_le_one_preconnected {k : ℕ} (hk : 3 ≤ k)
    {D : Set (Fin k)} (hD : D.encard ≤ 1) :
    ((cycleGraph k).induce Dᶜ).Preconnected := by
  intro a b
  by_cases hab : a = b
  · rw [hab]
  · let t : ℕ := (b.1.1 + k - a.1.1) % k
    have ht_lt : t < k := Nat.mod_lt _ (by omega)
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      dsimp only [t] at ht0
      have hsub : b.1.1 = a.1.1 := by
        rcases lt_or_ge b.1.1 a.1.1 with hlt | hge
        · have : b.1.1 + k - a.1.1 < k := by omega
          have : b.1.1 + k - a.1.1 = 0 := by rwa [← Nat.mod_eq_of_lt this]
          omega
        · have : (b.1.1 - a.1.1) % k = 0 := by
            have heq : b.1.1 + k - a.1.1 = (b.1.1 - a.1.1) + k := by omega
            rwa [heq, Nat.add_mod_right] at ht0
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
      exact hab (Subtype.ext (Fin.ext hsub.symm))
    let t' : ℕ := k - t
    have ht'_lt : t' < k := by omega
    have hstep_b : finStep (by omega) a.1 t = b.1 := by
      apply Fin.ext
      dsimp only [finStep, t]
      rw [Nat.add_mod_mod]
      have heq : a.1.1 + (b.1.1 + k - a.1.1) = b.1.1 + k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt b.1.2]
    have hback_b : finBack (by omega) a.1 t' = b.1 := by
      apply Fin.ext
      dsimp only [finBack]
      rw [Nat.mod_eq_of_lt ht'_lt, show k - t' = t by omega]
      exact congrArg Fin.val hstep_b
    by_cases hf : ∀ i ≤ t, finStep (by omega) a.1 i ∉ D
    · have hreach := cycleGraph_induce_reachable_step hk a.1 t hf a.2 (hstep_b.symm ▸ b.2)
      have hbeq : (⟨finStep (by omega) a.1 t, hstep_b.symm ▸ b.2⟩ : ↑Dᶜ) = b := Subtype.ext hstep_b
      exact hbeq ▸ hreach
    · by_cases hb : ∀ j ≤ t', finBack (by omega) a.1 j ∉ D
      · have hreach := cycleGraph_induce_reachable_back hk a.1 t' ht'_lt hb a.2 (hback_b.symm ▸ b.2)
        have hbeq : (⟨finBack (by omega) a.1 t', hback_b.symm ▸ b.2⟩ : ↑Dᶜ) = b :=
          Subtype.ext hback_b
        exact hbeq ▸ hreach
      · exfalso
        push Not at hf hb
        obtain ⟨i, hit, hiD⟩ := hf
        obtain ⟨j, hjt, hjD⟩ := hb
        have hi0 : 0 < i := by
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · have h0 : finStep (by omega) a.1 0 = a.1 :=
              Fin.ext (by simp [finStep, Nat.mod_eq_of_lt a.1.2])
            exact (a.2 (h0 ▸ hiD)).elim
          · exact hpos
        have hit_lt : i < t := by
          rcases eq_or_lt_of_le hit with rfl | hlt
          · exact (b.2 (hstep_b ▸ hiD)).elim
          · exact hlt
        have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · have h0 : finBack (by omega) a.1 0 = a.1 :=
              Fin.ext (by simp [finBack, Nat.mod_eq_of_lt a.1.2])
            exact (a.2 (h0 ▸ hjD)).elim
          · exact hpos
        have hjt_lt : j < t' := by
          rcases eq_or_lt_of_le hjt with rfl | hlt
          · exact (b.2 (hback_b ▸ hjD)).elim
          · exact hlt
        have heq : finStep (by omega) a.1 i = finBack (by omega) a.1 j :=
          Set.encard_le_one_iff.1 hD _ _ hiD hjD
        have hval := congrArg Fin.val heq
        dsimp only [finStep, finBack] at hval
        rw [Nat.mod_eq_of_lt (show j < k by omega)] at hval
        have hmod : (a.1.1 + i) % k = (a.1.1 + (k - j)) % k := hval
        have hmod2 : (a.1.1 + (i + j)) % k = (a.1.1 + k) % k := by
          calc (a.1.1 + (i + j)) % k = ((a.1.1 + i) + j) % k := by rw [add_assoc]
            _ = ((a.1.1 + i) % k + j) % k := (Nat.mod_add_mod _ _ _).symm
            _ = ((a.1.1 + (k - j)) % k + j) % k := by rw [hmod]
            _ = ((a.1.1 + (k - j)) + j) % k := Nat.mod_add_mod _ _ _
            _ = (a.1.1 + k) % k := by congr 1; omega
        rw [Nat.add_mod_right] at hmod2
        have hij_lt : i + j < k := by omega
        have : i + j = 0 := by
          by_cases hlt' : a.1.1 + (i + j) < k
          · rw [Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt a.1.2] at hmod2; omega
          · have h1 : a.1.1 + (i + j) = (a.1.1 + (i + j) - k) + k := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt a.1.2] at hmod2
            omega
        omega

private theorem encard_inter_le_sub_two_of_cycle_inter_both {n k : ℕ} (hk : 3 ≤ k)
    {u : BCDCVertex n} {L R : Finset (BCDCVertex n)}
    (hdisj : Disjoint L R)
    (hunion : L ∪ R = (bcdcGraph n).neighborFinset u)
    (hLR : ∀ e₁ ∈ L, ∀ e₂ ∈ R, ¬ (bcdcGraph n).Adj e₁ e₂)
    {T : (bcdcGraph n).Subgraph} (e : T.coe ≃g cycleGraph k)
    (hTL : (T.verts ∩ (L : Set (BCDCVertex n))).Nonempty)
    (hTR : (T.verts ∩ (R : Set (BCDCVertex n))).Nonempty) :
    (T.verts ∩ (bcdcGraph n).neighborSet u).encard ≤ ((k - 2 : ℕ) : ℕ∞) := by
  have hmemN : ∀ x : BCDCVertex n, x ∈ (bcdcGraph n).neighborSet u ↔ x ∈ L ∨ x ∈ R := fun x ↦ by
    rw [mem_neighborSet, ← mem_neighborFinset, ← hunion, Finset.mem_union]
  have hsdiff : (2 : ℕ∞) ≤ (T.verts \ (bcdcGraph n).neighborSet u).encard := by
    by_contra! hlt
    have hle1 : (T.verts \ (bcdcGraph n).neighborSet u).encard ≤ 1 := by simpa using hlt
    let D : Set (Fin k) := e '' {x : T.verts | x.1 ∉ (bcdcGraph n).neighborSet u}
    have hD : D.encard ≤ 1 := by
      have hinj : Function.Injective (Subtype.val : T.verts → BCDCVertex n) := Subtype.val_injective
      have himg : Subtype.val '' {x : T.verts | x.1 ∉ (bcdcGraph n).neighborSet u} =
          T.verts \ (bcdcGraph n).neighborSet u := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
          exists_eq_right, Set.mem_sdiff]
        exact ⟨fun ⟨hvT, hvN⟩ ↦ ⟨hvT, hvN⟩, fun ⟨hvT, hvN⟩ ↦ ⟨hvT, hvN⟩⟩
      calc D.encard ≤ ({x : T.verts | x.1 ∉ (bcdcGraph n).neighborSet u}).encard :=
            Set.encard_image_le _ _
        _ = (Subtype.val '' {x : T.verts | x.1 ∉ (bcdcGraph n).neighborSet u}).encard :=
            (hinj.encard_image _).symm
        _ = (T.verts \ (bcdcGraph n).neighborSet u).encard := by rw [himg]
        _ ≤ 1 := hle1
    obtain ⟨x, hxT, hxL⟩ := hTL
    obtain ⟨y, hyT, hyR⟩ := hTR
    have hxD : e ⟨x, hxT⟩ ∉ D := by
      rintro ⟨z, hz, hze⟩
      have hzx : z = ⟨x, hxT⟩ := e.injective hze
      exact hz (hzx ▸ (hmemN x).2 (Or.inl hxL))
    have hyD : e ⟨y, hyT⟩ ∉ D := by
      rintro ⟨z, hz, hze⟩
      have hzy : z = ⟨y, hyT⟩ := e.injective hze
      exact hz (hzy ▸ (hmemN y).2 (Or.inr hyR))
    obtain ⟨p⟩ := cycleGraph_delete_le_one_preconnected hk hD ⟨e ⟨x, hxT⟩, hxD⟩ ⟨e ⟨y, hyT⟩, hyD⟩
    have hpres : ∀ {a b : ↑Dᶜ},
        ((cycleGraph k).induce Dᶜ).Walk a b → (e.symm a.1).1 ∈ L → (e.symm b.1).1 ∈ L := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons c d _ hcd _ ih =>
        intro hcL
        have hdN : (e.symm d.1).1 ∈ (bcdcGraph n).neighborSet u := by
          by_contra hdnot
          exact d.2 ⟨e.symm d.1, hdnot, e.apply_symm_apply d.1⟩
        have hadjT : T.coe.Adj (e.symm c.1) (e.symm d.1) := (e.symm.map_rel_iff).2 hcd
        have hadjB : (bcdcGraph n).Adj (e.symm c.1).1 (e.symm d.1).1 := T.adj_sub hadjT
        have hdL : (e.symm d.1).1 ∈ L :=
          ((hmemN _).1 hdN).resolve_right fun hdR ↦ hLR _ hcL _ hdR hadjB
        exact ih hdL
    have hyL : y ∈ L := by
      have := hpres p (by simpa using hxL)
      simpa using this
    exact Finset.disjoint_left.1 hdisj hyL hyR
  have hTcard : T.verts.encard = (k : ℕ∞) := by
    simpa [ENat.card_eq_coe_fintype_card] using encard_verts_eq_of_iso e
  have hpart : (T.verts ∩ (bcdcGraph n).neighborSet u).encard +
      (T.verts \ (bcdcGraph n).neighborSet u).encard = (k : ℕ∞) := by
    rw [← Set.encard_union_eq (Set.disjoint_sdiff_inter.symm), Set.inter_union_sdiff, hTcard]
  have hadd : (T.verts ∩ (bcdcGraph n).neighborSet u).encard + 2 ≤
      ((k - 2 : ℕ) : ℕ∞) + 2 := by
    calc (T.verts ∩ (bcdcGraph n).neighborSet u).encard + 2
        ≤ (T.verts ∩ (bcdcGraph n).neighborSet u).encard +
            (T.verts \ (bcdcGraph n).neighborSet u).encard := add_le_add le_rfl hsdiff
      _ = (k : ℕ∞) := hpart
      _ = ((k - 2 : ℕ) : ℕ∞) + 2 := by norm_cast; omega
  exact (ENat.add_le_add_iff_right (by simp)).1 hadd

private theorem exists_two_adj_of_iso_cycleGraph {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {T : G.Subgraph} (e : T.coe ≃g cycleGraph k) (x : T.verts) :
    ∃ y₁ y₂ : T.verts, y₁ ≠ y₂ ∧ T.coe.Adj x y₁ ∧ T.coe.Adj x y₂ := by
  let a : Fin k := e x
  let a₁ : Fin k := finStep (by omega) a 1
  let a₂ : Fin k := finBack (by omega) a 1
  have ha₁_adj : (cycleGraph k).Adj a a₁ :=
    cycleGraph_adj_of_succ hk a a₁ rfl
  have ha₂_adj : (cycleGraph k).Adj a₂ a := by
    apply cycleGraph_adj_of_succ hk
    dsimp only [a₂, finBack]
    rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_add_mod,
      show a.1 + (k - 1) + 1 = a.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
  have hne : a₁ ≠ a₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [a₁, a₂, finStep, finBack] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
    have h2 : (a.1 + 2) % k = (a.1 + k) % k := by
      calc (a.1 + 2) % k = ((a.1 + 1) + 1) % k := rfl
        _ = ((a.1 + 1) % k + 1) % k := (Nat.mod_add_mod _ _ _).symm
        _ = ((a.1 + (k - 1)) % k + 1) % k := by rw [hv]
        _ = ((a.1 + (k - 1)) + 1) % k := Nat.mod_add_mod _ _ _
        _ = (a.1 + k) % k := by congr 1; omega
    rw [Nat.add_mod_right] at h2
    by_cases hlt : a.1 + 2 < k
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt a.2] at h2; omega
    · have h1 : a.1 + 2 = (a.1 + 2 - k) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt a.2] at h2
      omega
  refine ⟨e.symm a₁, e.symm a₂, fun h ↦ hne (e.symm.injective h), ?_, ?_⟩
  · rw [← e.map_rel_iff, e.apply_symm_apply]; exact ha₁_adj
  · rw [← e.map_rel_iff, e.apply_symm_apply]; exact ha₂_adj.symm

private theorem bcdc_outside_at_most_one_nbr_in_left {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) {x y₁ y₂ : BCDCVertex n}
    (hx_notN : x ∉ (bcdcGraph n).neighborSet ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩)
    (hx_ne : x ≠ ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩)
    (hy₁ : y₁ ∈ bcdcNbrFinset_left hadj) (hy₂ : y₂ ∈ bcdcNbrFinset_left hadj)
    (hxy₁ : (bcdcGraph n).Adj x y₁) (hxy₂ : (bcdcGraph n).Adj x y₂) : y₁ = y₂ := by
  have hv_notx : v ∉ (x : Sym2 (Fin n → Bool)) := by
    intro hvx
    exact hx_notN (bcdcGraph_adj_iff.2 ⟨hx_ne.symm, v, Sym2.mem_mk_left _ _, hvx⟩)
  have hshared : ∀ {y : BCDCVertex n}, y ∈ bcdcNbrFinset_left hadj → (bcdcGraph n).Adj x y →
      ∃ z : Fin n → Bool, z ≠ v ∧ z ∈ (x : Sym2 (Fin n → Bool)) ∧
        (y : Sym2 (Fin n → Bool)) = s(v, z) ∧ (crossedCubeGraph n).Adj v z := by
    intro y hy hxy
    obtain ⟨_, z, hzx, hzy⟩ := bcdcGraph_adj_iff.1 hxy
    have hzv : z ≠ v := fun h ↦ hv_notx (h ▸ hzx)
    have hvy : v ∈ (y : Sym2 (Fin n → Bool)) := ((mem_bcdcNbrFinset_left hadj _).1 hy).1
    rcases y with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
    have hab : (crossedCubeGraph n).Adj a b := (crossedCubeGraph n).mem_edgeSet.1 he
    rcases Sym2.mem_iff.1 hvy with hva | hvb
    · rcases Sym2.mem_iff.1 hzy with hza | hzb
      · exact (hzv (hza.trans hva.symm)).elim
      · exact ⟨z, hzv, hzx, by dsimp; rw [hva, hzb], by rw [hva, hzb]; exact hab⟩
    · rcases Sym2.mem_iff.1 hzy with hza | hzb
      · exact ⟨z, hzv, hzx, by dsimp; rw [hvb, hza, Sym2.eq_swap], by rw [hvb, hza]; exact hab.symm⟩
      · exact (hzv (hzb.trans hvb.symm)).elim
  obtain ⟨z₁, _, hz₁x, hy₁eq, hvz₁⟩ := hshared hy₁ hxy₁
  obtain ⟨z₂, _, hz₂x, hy₂eq, hvz₂⟩ := hshared hy₂ hxy₂
  have hz_eq : z₁ = z₂ := by
    by_contra hne
    rcases x with ⟨ex, hex⟩; induction ex using Sym2.ind with | _ a b =>
    have hab : (crossedCubeGraph n).Adj a b := (crossedCubeGraph n).mem_edgeSet.1 hex
    have hz12 : (crossedCubeGraph n).Adj z₁ z₂ := by
      rcases Sym2.mem_iff.1 hz₁x with h1a | h1b <;> rcases Sym2.mem_iff.1 hz₂x with h2a | h2b
      · exact (hne (h1a.trans h2a.symm)).elim
      · rw [h1a, h2b]; exact hab
      · rw [h1b, h2a]; exact hab.symm
      · exact (hne (h1b.trans h2b.symm)).elim
    exact not_adj_of_adj_of_adj_crossedCubeGraph hvz₁.symm hvz₂ hz12
  exact Subtype.ext (hy₁eq.trans (hz_eq ▸ hy₂eq.symm))

private theorem encard_inter_le_sub_two_of_cycle_eq_n_side {n : ℕ} (hn : 5 ≤ n)
    {v w : Fin n → Bool} (hadj : (crossedCubeGraph n).Adj v w)
    {T : (bcdcGraph n).Subgraph} (e : T.coe ≃g cycleGraph n)
    (huT : (⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩ : BCDCVertex n) ∉ T.verts)
    (hsubL : T.verts ∩ (bcdcGraph n).neighborSet
      ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩ ⊆
      (bcdcNbrFinset_left hadj : Set (BCDCVertex n))) :
    (T.verts ∩ (bcdcGraph n).neighborSet
      ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩).encard ≤ ((n - 2 : ℕ) : ℕ∞) := by
  let u₀ : BCDCVertex n := ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩
  have hTcard : T.verts.encard = (n : ℕ∞) := by
    simpa [ENat.card_eq_coe_fintype_card] using encard_verts_eq_of_iso e
  have hnotSub : ¬ T.verts ⊆ (bcdcGraph n).neighborSet u₀ := by
    intro hsub
    have hle : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := calc
      (n : ℕ∞) = T.verts.encard := hTcard.symm
      _ = (T.verts ∩ (bcdcGraph n).neighborSet u₀).encard := by rw [Set.inter_eq_left.2 hsub]
      _ ≤ (bcdcNbrFinset_left hadj : Set (BCDCVertex n)).encard := Set.encard_le_encard hsubL
      _ = ((n - 1 : ℕ) : ℕ∞) := by
            rw [Set.encard_coe_eq_coe_finsetCard, bcdcNbrFinset_left_card]
    have : n ≤ n - 1 := by exact_mod_cast hle
    omega
  obtain ⟨x, hxT, hxN⟩ := Set.not_subset.1 hnotSub
  obtain ⟨y₁, y₂, hyne, hadj1, hadj2⟩ := exists_two_adj_of_iso_cycleGraph (by omega) e ⟨x, hxT⟩
  have huT' : u₀ ∉ T.verts := huT
  have hxne : x ≠ u₀ := fun h ↦ huT' (h ▸ hxT)
  have hex2 : ∃ y : T.verts, y.1 ≠ x ∧ y.1 ∉ (bcdcGraph n).neighborSet u₀ := by
    by_cases h1 : y₁.1 ∈ (bcdcGraph n).neighborSet u₀
    · by_cases h2 : y₂.1 ∈ (bcdcGraph n).neighborSet u₀
      · exfalso
        exact hyne (Subtype.ext (bcdc_outside_at_most_one_nbr_in_left hadj hxN hxne
          (hsubL ⟨y₁.2, h1⟩) (hsubL ⟨y₂.2, h2⟩) (T.adj_sub hadj1) (T.adj_sub hadj2)))
      · exact ⟨y₂, fun h ↦ hadj2.ne (Subtype.ext h.symm), h2⟩
    · exact ⟨y₁, fun h ↦ hadj1.ne (Subtype.ext h.symm), h1⟩
  obtain ⟨y, hyx, hyN⟩ := hex2
  have hsdiff : (2 : ℕ∞) ≤ (T.verts \ (bcdcGraph n).neighborSet u₀).encard := by
    have hsub : ({x, y.1} : Set (BCDCVertex n)) ⊆ T.verts \ (bcdcGraph n).neighborSet u₀ := by
      intro z hz; rcases hz with rfl | rfl
      · exact ⟨hxT, hxN⟩
      · exact ⟨y.2, hyN⟩
    calc (2 : ℕ∞) = ({x, y.1} : Set (BCDCVertex n)).encard := (Set.encard_pair hyx.symm).symm
      _ ≤ (T.verts \ (bcdcGraph n).neighborSet u₀).encard := Set.encard_le_encard hsub
  have hpart : (T.verts ∩ (bcdcGraph n).neighborSet u₀).encard +
      (T.verts \ (bcdcGraph n).neighborSet u₀).encard = (n : ℕ∞) := by
    rw [← Set.encard_union_eq (Set.disjoint_sdiff_inter.symm), Set.inter_union_sdiff, hTcard]
  have hadd : (T.verts ∩ (bcdcGraph n).neighborSet u₀).encard + 2 ≤
      ((n - 2 : ℕ) : ℕ∞) + 2 := by
    calc (T.verts ∩ (bcdcGraph n).neighborSet u₀).encard + 2
        ≤ (T.verts ∩ (bcdcGraph n).neighborSet u₀).encard +
            (T.verts \ (bcdcGraph n).neighborSet u₀).encard := add_le_add le_rfl hsdiff
      _ = (n : ℕ∞) := hpart
      _ = ((n - 2 : ℕ) : ℕ∞) + 2 := by norm_cast; omega
  exact (ENat.add_le_add_iff_right (by simp)).1 hadd

private theorem encard_inter_le_sub_two_of_cycle_eq_n {n : ℕ} (hn : 5 ≤ n)
    {u : BCDCVertex n} {T : (bcdcGraph n).Subgraph}
    (e : T.coe ≃g cycleGraph n) (huT : u ∉ T.verts) :
    (T.verts ∩ (bcdcGraph n).neighborSet u).encard ≤ ((n - 2 : ℕ) : ℕ∞) := by
  rcases u with ⟨eu, heu⟩; induction eu using Sym2.ind with | _ v w =>
  have hadj : (crossedCubeGraph n).Adj v w := (crossedCubeGraph n).mem_edgeSet.1 heu
  let u₀ : BCDCVertex n := ⟨s(v, w), heu⟩
  let L := bcdcNbrFinset_left hadj
  let R := bcdcNbrFinset_right hadj
  have hdisj := disjoint_bcdcNbrFinset_left_right hadj
  have hunion : L ∪ R = (bcdcGraph n).neighborFinset u₀ := bcdcNbrFinset_left_union_right hadj
  have hLR : ∀ e₁ ∈ L, ∀ e₂ ∈ R, ¬ (bcdcGraph n).Adj e₁ e₂ :=
    fun _ h₁ _ h₂ ↦ bcdcNbrFinset_left_right_not_adj hadj h₁ h₂
  by_cases hTL : (T.verts ∩ (L : Set (BCDCVertex n))).Nonempty
  · by_cases hTR : (T.verts ∩ (R : Set (BCDCVertex n))).Nonempty
    · exact encard_inter_le_sub_two_of_cycle_inter_both (by omega) hdisj hunion hLR e hTL hTR
    · refine encard_inter_le_sub_two_of_cycle_eq_n_side hn hadj e huT fun z ⟨hzT, hzN⟩ ↦ ?_
      have hzU : z ∈ L ∪ R := by rw [hunion, mem_neighborFinset]; exact hzN
      exact (Finset.mem_union.1 hzU).resolve_right fun hR ↦ hTR ⟨z, hzT, hR⟩
  · have hswap : u₀ = ⟨s(w, v), (crossedCubeGraph n).mem_edgeSet.2 hadj.symm⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [show (⟨s(v, w), heu⟩ : BCDCVertex n) =
      ⟨s(w, v), (crossedCubeGraph n).mem_edgeSet.2 hadj.symm⟩ from hswap]
    refine encard_inter_le_sub_two_of_cycle_eq_n_side hn hadj.symm e (hswap ▸ huT)
      fun z ⟨hzT, hzN⟩ ↦ ?_
    have hzN' : z ∈ (bcdcGraph n).neighborSet u₀ := hswap.symm ▸ hzN
    have hzU : z ∈ L ∪ R := by rw [hunion, mem_neighborFinset]; exact hzN'
    have hR : z ∈ R := (Finset.mem_union.1 hzU).resolve_left fun hL ↦ hTL ⟨z, hzT, hL⟩
    exact bcdcNbrFinset_right_eq_left_symm hadj ▸ hR

private theorem encard_neighborSet_bcdcGraph {n : ℕ} (hn : 2 ≤ n) (u : BCDCVertex n) :
    ((bcdcGraph n).neighborSet u).encard = ((2 * n - 2 : ℕ) : ℕ∞) := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, _, _, _⟩ := exists_neighborSet_split_bcdcGraph hn u
  have hset : (bcdcGraph n).neighborSet u = ((L ∪ R : Finset (BCDCVertex n)) : Set _) := by
    ext x; rw [hunion, Finset.mem_coe, mem_neighborFinset, mem_neighborSet]
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint hdisj, hL, hR]
  congr 1; omega

private theorem encard_verts_eq_cycle {n k : ℕ} {T : (bcdcGraph n).Subgraph}
    (e : T.coe ≃g cycleGraph k) : T.verts.encard = (k : ℕ∞) := by
  simpa [ENat.card_eq_coe_fintype_card] using encard_verts_eq_of_iso e

private theorem le_structureConnectivity_of_mul_lt_vertexConnectivity {n k B : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hB : ∀ c : ℕ, c < B → k * c < 2 * n - 2) :
    (B : ℕ∞) ≤ (bcdcGraph n).structureConnectivity (cycleGraph k) := by
  have hconn : (cycleGraph k).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact connected_cycleGraph_add_one
  refine (le_substructureConnectivity_of_vertexConnectivity (m := (k : ℕ∞))
    (fun _ _ hsub ↦ encard_verts_le_of_isContained_cycleGraph hsub) fun c hc ↦ ?_).trans
    (substructureConnectivity_le_structureConnectivity hconn)
  rw [vertexConnectivity_bcdcGraph hn]
  cases c with
  | top => exact (not_top_lt hc).elim
  | coe m =>
    have hm : m < B := by exact_mod_cast hc
    exact_mod_cast hB m hm

/-- Lower bound on the $C_k$-structure connectivity of $B_n$ for `5 ≤ n` and `3 ≤ k ≤ 2 * n`. -/
theorem structureConnectivity_bcdcGraph_cycle_ge {n k : ℕ}
    (hn : 5 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 2 * n) :
    (if (3 ≤ k ∧ k ≤ n - 1 ∧ 1 ≤ (n - 1) % k ∧ (n - 1) % k ≤ k / 2 - 1) ∨ k = 2 * n
      then ((2 * ((n - 1 + k - 1) / k) - 1 : ℕ) : ℕ∞)
      else if k = n then 3
      else ((2 * ((n - 1 + k - 1) / k) : ℕ) : ℕ∞)) ≤
      (bcdcGraph n).structureConnectivity (cycleGraph k) := by
  let q := (n - 1) / k
  let r := (n - 1) % k
  have hdiv : n - 1 = k * q + r := (Nat.div_add_mod (n - 1) k).symm
  have hr_lt : r < k := Nat.mod_lt (n - 1) (by omega)
  have hceil_zero : r = 0 → (n - 1 + k - 1) / k = q := fun hr0 ↦ by
    have h1 : n - 1 + k - 1 = k * q + (k - 1) := by omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hceil_pos : 1 ≤ r → (n - 1 + k - 1) / k = q + 1 := fun hr1 ↦ by
    have h1 : n - 1 + k - 1 = k * (q + 1) + (r - 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  split_ifs with h1 h2
  · refine le_structureConnectivity_of_mul_lt_vertexConnectivity (by omega) (by omega)
      fun c hc ↦ ?_
    rcases h1 with ⟨_, hkn, hr1, hrhalf⟩ | rfl
    · have hceil := hceil_pos hr1
      rw [hceil] at hc
      have hcle : c ≤ 2 * q := by omega
      have hkc : k * c ≤ k * (2 * q) := Nat.mul_le_mul_left k hcle
      have hkq : k * (2 * q) = 2 * (k * q) := by ring
      omega
    · have hceil : (n - 1 + 2 * n - 1) / (2 * n) = 1 := by
        rw [show n - 1 + 2 * n - 1 = 2 * n * 1 + (n - 2) by omega,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      rw [hceil] at hc
      have hc0 : c = 0 := by omega
      subst hc0; omega
  · rw [le_structureConnectivity_iff]
    intro F hF
    have hFn : (bcdcGraph n).IsStructureCut (cycleGraph n) F := h2 ▸ hF
    obtain ⟨hFcut, hFiso⟩ := (isStructureCut_iff _ _ _).1 hFn
    by_contra! hlt
    have hFle : F.encard ≤ 2 :=
      Order.le_of_lt_add_one (show F.encard < (2 : ℕ∞) + 1 from hlt)
    have hVlt : (subgraphSetVerts F).encard < (bcdcGraph n).extraVertexConnectivity 1 := by
      rw [extraVertexConnectivity_bcdcGraph_one (by omega)]
      have h1 : (subgraphSetVerts F).encard ≤ (n : ℕ∞) * F.encard :=
        encard_subgraphSetVerts_le_mul fun T hTF ↦ by
          obtain ⟨e⟩ := hFiso T hTF
          exact (encard_verts_eq_cycle e).le
      have h2' : (n : ℕ∞) * F.encard ≤ (n : ℕ∞) * 2 := mul_le_mul_right hFle n
      have h3 : ((n * 2 : ℕ) : ℕ∞) < ((3 * n - 4 : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : n * 2 < 3 * n - 4)
      exact (h1.trans h2').trans_lt (by simpa [Nat.cast_mul] using h3)
    obtain ⟨u, huNot, huN⟩ :=
      exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity hFcut hVlt
    have hNle : ((bcdcGraph n).neighborSet u).encard ≤ ((n - 2 : ℕ) : ℕ∞) * F.encard :=
      encard_le_mul_encard_of_subset_subgraphSetVerts huN fun T hTF ↦ by
        obtain ⟨e⟩ := hFiso T hTF
        have huT : u ∉ T.verts := fun hu ↦ huNot (mem_subgraphSetVerts.2 ⟨T, hTF, hu⟩)
        exact encard_inter_le_sub_two_of_cycle_eq_n hn e huT
    rw [encard_neighborSet_bcdcGraph (by omega) u] at hNle
    have hcontra : ((2 * n - 2 : ℕ) : ℕ∞) ≤ ((n - 2 : ℕ) : ℕ∞) * 2 :=
      hNle.trans (mul_le_mul_right hFle _)
    have hnat : 2 * n - 2 ≤ (n - 2) * 2 := by exact_mod_cast hcontra
    omega
  · by_cases hkn : k ≤ n - 1
    · by_cases hr0 : r = 0
      · refine le_structureConnectivity_of_mul_lt_vertexConnectivity (by omega) (by omega)
          fun c hc ↦ ?_
        rw [hceil_zero hr0] at hc
        have hcle : c + 1 ≤ 2 * q := by omega
        have hkc : k * (c + 1) ≤ k * (2 * q) := Nat.mul_le_mul_left k hcle
        have h1' : k * (c + 1) = k * c + k := by ring
        have h2' : k * (2 * q) = 2 * (k * q) := by ring
        omega
      · have hr1 : 1 ≤ r := by omega
        have hrhalf : k / 2 ≤ r := by
          by_contra hlt_r
          exact h1 (Or.inl ⟨hk1, hkn, hr1, by omega⟩)
        rw [hceil_pos hr1, le_structureConnectivity_iff]
        intro F hF
        obtain ⟨hFcut, hFiso⟩ := (isStructureCut_iff _ _ _).1 hF
        by_contra! hlt
        have hFle : F.encard ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
          have h1' : F.encard < ((2 * q + 1 : ℕ) : ℕ∞) + 1 := by
            have : (2 * (q + 1) : ℕ) = (2 * q + 1) + 1 := by omega
            rw [this] at hlt
            simpa using hlt
          exact Order.le_of_lt_add_one h1'
        have hVlt : (subgraphSetVerts F).encard < (bcdcGraph n).extraVertexConnectivity 1 := by
          rw [extraVertexConnectivity_bcdcGraph_one (by omega)]
          have h1' : (subgraphSetVerts F).encard ≤ (k : ℕ∞) * F.encard :=
            encard_subgraphSetVerts_le_mul fun T hTF ↦ by
              obtain ⟨e⟩ := hFiso T hTF
              exact (encard_verts_eq_cycle e).le
          have h2' : (k : ℕ∞) * F.encard ≤ (k : ℕ∞) * ((2 * q + 1 : ℕ) : ℕ∞) :=
            mul_le_mul_right hFle k
          have hk_mul : k * (2 * q + 1) = 2 * (k * q) + k := by ring
          have h3' : ((k * (2 * q + 1) : ℕ) : ℕ∞) < ((3 * n - 4 : ℕ) : ℕ∞) := by
            exact_mod_cast (show k * (2 * q + 1) < 3 * n - 4 by omega)
          exact (h1'.trans h2').trans_lt (by simpa [Nat.cast_mul] using h3')
        obtain ⟨u, _, huN⟩ :=
          exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity hFcut hVlt
        obtain ⟨L, R, hLcard, hRcard, hdisj, hunion, _, _, hLR⟩ :=
          exists_neighborSet_split_bcdcGraph (by omega) u
        by_cases hboth : ∃ T₀ ∈ F,
            (T₀.verts ∩ (L : Set (BCDCVertex n))).Nonempty ∧
            (T₀.verts ∩ (R : Set (BCDCVertex n))).Nonempty
        · obtain ⟨T₀, hT₀F, hT₀L, hT₀R⟩ := hboth
          obtain ⟨e₀⟩ := hFiso T₀ hT₀F
          have hT₀cap : (T₀.verts ∩ (bcdcGraph n).neighborSet u).encard ≤ ((k - 2 : ℕ) : ℕ∞) :=
            encard_inter_le_sub_two_of_cycle_inter_both hk1 hdisj hunion hLR e₀ hT₀L hT₀R
          have hFrest : (F \ {T₀}).encard ≤ ((2 * q : ℕ) : ℕ∞) := by
            have hadd : (F \ {T₀}).encard + 1 = F.encard := by
              rw [← Set.encard_singleton T₀, ← Set.encard_union_eq (Set.disjoint_sdiff_left),
                Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 hT₀F)]
            have hle' : (F \ {T₀}).encard + 1 ≤ ((2 * q : ℕ) : ℕ∞) + 1 := by
              rw [hadd]; exact_mod_cast hFle
            exact (ENat.add_le_add_iff_right (by simp)).1 hle'
          have hNsub : (bcdcGraph n).neighborSet u ⊆
              (T₀.verts ∩ (bcdcGraph n).neighborSet u) ∪ subgraphSetVerts (F \ {T₀}) := by
            intro x hxN
            obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
            by_cases hTeq : T = T₀
            · exact Or.inl ⟨hTeq ▸ hxT, hxN⟩
            · exact Or.inr (mem_subgraphSetVerts.2 ⟨T, ⟨hTF, hTeq⟩, hxT⟩)
          have hrestV : (subgraphSetVerts (F \ {T₀})).encard ≤ (k : ℕ∞) * ((2 * q : ℕ) : ℕ∞) := by
            have h1' : (subgraphSetVerts (F \ {T₀})).encard ≤ (k : ℕ∞) * (F \ {T₀}).encard :=
              encard_subgraphSetVerts_le_mul fun T hT ↦ by
                obtain ⟨e⟩ := hFiso T hT.1
                exact (encard_verts_eq_cycle e).le
            exact h1'.trans (mul_le_mul_right hFrest k)
          have hNle : ((2 * n - 2 : ℕ) : ℕ∞) ≤
              ((k - 2 : ℕ) : ℕ∞) + (k : ℕ∞) * ((2 * q : ℕ) : ℕ∞) := by
            rw [← encard_neighborSet_bcdcGraph (by omega) u]
            exact (Set.encard_le_encard hNsub).trans
              ((Set.encard_union_le _ _).trans (add_le_add hT₀cap hrestV))
          have hnat : 2 * n - 2 ≤ (k - 2) + k * (2 * q) := by exact_mod_cast hNle
          have hk2q : k * (2 * q) = 2 * (k * q) := by ring
          omega
        · push Not at hboth
          let FL : Set (bcdcGraph n).Subgraph :=
            {T ∈ F | (T.verts ∩ (L : Set (BCDCVertex n))).Nonempty}
          let FR : Set (bcdcGraph n).Subgraph :=
            {T ∈ F | (T.verts ∩ (R : Set (BCDCVertex n))).Nonempty}
          have hdisjF : Disjoint FL FR :=
            Set.disjoint_left.2 fun T hTL hTR ↦
              Set.not_nonempty_iff_eq_empty.2 (hboth T hTL.1 hTL.2) hTR.2
          have hcovL : (L : Set (BCDCVertex n)) ⊆ subgraphSetVerts FL := by
            intro x hxL
            have hxN : x ∈ (bcdcGraph n).neighborSet u := by
              rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]
              exact Finset.mem_union_left _ hxL
            obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
            exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, ⟨x, hxT, hxL⟩⟩, hxT⟩
          have hcovR : (R : Set (BCDCVertex n)) ⊆ subgraphSetVerts FR := by
            intro x hxR
            have hxN : x ∈ (bcdcGraph n).neighborSet u := by
              rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]
              exact Finset.mem_union_right _ hxR
            obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
            exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, ⟨x, hxT, hxR⟩⟩, hxT⟩
          have hLmul : ((n - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) * FL.encard := by
            rw [← hLcard, ← Set.encard_coe_eq_coe_finsetCard]
            exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovL fun T hT ↦ by
              obtain ⟨e⟩ := hFiso T hT.1
              exact (Set.encard_le_encard Set.inter_subset_left).trans (encard_verts_eq_cycle e).le
          have hRmul : ((n - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) * FR.encard := by
            rw [← hRcard, ← Set.encard_coe_eq_coe_finsetCard]
            exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovR fun T hT ↦ by
              obtain ⟨e⟩ := hFiso T hT.1
              exact (Set.encard_le_encard Set.inter_subset_left).trans (encard_verts_eq_cycle e).le
          have hFL : ((q + 1 : ℕ) : ℕ∞) ≤ FL.encard := by
            have := natCast_ceil_div_le_of_mul_ge (a := n - 1) (m := k) (by omega) hLmul
            rwa [hceil_pos hr1] at this
          have hFR : ((q + 1 : ℕ) : ℕ∞) ≤ FR.encard := by
            have := natCast_ceil_div_le_of_mul_ge (a := n - 1) (m := k) (by omega) hRmul
            rwa [hceil_pos hr1] at this
          have hsumF : ((2 * (q + 1) : ℕ) : ℕ∞) ≤ F.encard := calc
            ((2 * (q + 1) : ℕ) : ℕ∞) = ((q + 1 : ℕ) : ℕ∞) + ((q + 1 : ℕ) : ℕ∞) := by
                  rw [two_mul, Nat.cast_add]
            _ ≤ FL.encard + FR.encard := add_le_add hFL hFR
            _ = (FL ∪ FR).encard := (Set.encard_union_eq hdisjF).symm
            _ ≤ F.encard := Set.encard_le_encard (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
          exact hlt.not_ge hsumF
    · have hkne : k ≠ 2 * n := fun h ↦ h1 (Or.inr h)
      have hceil1 : (n - 1 + k - 1) / k = 1 := by
        rw [show n - 1 + k - 1 = k * 1 + (n - 2) by omega,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      rw [hceil1, le_structureConnectivity_iff]
      intro F hF
      obtain ⟨hFcut, hFiso⟩ := (isStructureCut_iff _ _ _).1 hF
      by_contra! hlt
      have hFle : F.encard ≤ 1 := by simpa using hlt
      have hVlt : (subgraphSetVerts F).encard < (bcdcGraph n).extraVertexConnectivity 1 := by
        rw [extraVertexConnectivity_bcdcGraph_one (by omega)]
        have h1' : (subgraphSetVerts F).encard ≤ (k : ℕ∞) * F.encard :=
          encard_subgraphSetVerts_le_mul fun T hTF ↦ by
            obtain ⟨e⟩ := hFiso T hTF
            exact (encard_verts_eq_cycle e).le
        have h2' : (k : ℕ∞) * F.encard ≤ (k : ℕ∞) * 1 := mul_le_mul_right hFle k
        have h3' : (k : ℕ∞) < ((3 * n - 4 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : k < 3 * n - 4)
        exact (h1'.trans h2').trans_lt (by simpa using h3')
      obtain ⟨u, _, huN⟩ :=
        exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity hFcut hVlt
      obtain ⟨L, R, hLcard, hRcard, hdisj, hunion, _, _, hLR⟩ :=
        exists_neighborSet_split_bcdcGraph (by omega) u
      obtain ⟨xL, hxL⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
      obtain ⟨xR, hxR⟩ := Finset.card_pos.1 (by omega : 0 < R.card)
      have hxLN : xL ∈ (bcdcGraph n).neighborSet u := by
        rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]; exact Finset.mem_union_left _ hxL
      obtain ⟨T₀, hT₀F, _⟩ := mem_subgraphSetVerts.1 (huN hxLN)
      have hFeq : F = {T₀} := Set.eq_singleton_iff_unique_mem.2
        ⟨hT₀F, fun T hTF ↦ Set.encard_le_one_iff.1 hFle T T₀ hTF hT₀F⟩
      rw [hFeq, subgraphSetVerts_singleton] at huN
      obtain ⟨e₀⟩ := hFiso T₀ hT₀F
      have hxRN : xR ∈ (bcdcGraph n).neighborSet u := by
        rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]; exact Finset.mem_union_right _ hxR
      have hcap := encard_inter_le_sub_two_of_cycle_inter_both hk1 hdisj hunion hLR e₀
        ⟨xL, huN hxLN, hxL⟩ ⟨xR, huN hxRN, hxR⟩
      rw [Set.inter_eq_right.2 huN, encard_neighborSet_bcdcGraph (by omega) u] at hcap
      have hnat : 2 * n - 2 ≤ k - 2 := by exact_mod_cast hcap
      omega


end Papers.arxiv_2212_13003
