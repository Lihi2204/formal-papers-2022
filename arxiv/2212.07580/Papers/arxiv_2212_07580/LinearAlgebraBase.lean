module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Linear-Algebraic Base for Rainbow Matchings in Hypergraphs

This module formalizes the linear-algebraic pillar for upper bounds on rainbow matchings in
hypergraphs, together with the Vandermonde general-position construction and exterior-power
matching criteria used to deduce both the general `r`-uniform bound and the `r`-partite upper
bound.

## Main declarations

* `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero`: for any vector space `V` over a
  field `F`, `t ≥ 2`, a `t`-multilinear map `φ : V^t → F`, and `N` tuples with
  `(t - 1) * rank V < N` on each of which `φ` is nonzero, there exist `t` distinct tuple
  indices and elements chosen from the corresponding tuples on which `φ` is nonzero.
* `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero_of_finite`: the finite-dimensional
  specialization expressed using `Module.finrank F V`.
* `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero_sharp`: tightness and non-vacuity
  witness showing that `N = (t - 1) * d` does not suffice for `V = Fin d → F`.
* `Papers.arxiv_2212_07580.vandermondeVec` and
  `Papers.arxiv_2212_07580.linearIndependent_vandermondeVec`: Vandermonde vectors over a
  field of characteristic zero are in general position.
* `Papers.arxiv_2212_07580.prodExteriorPower` and
  `Papers.arxiv_2212_07580.wedgeTopMultilinear`: the `t`-fold exterior product into degree
  `t * r` and its pairing with a top-degree basis determinant.
* `Papers.arxiv_2212_07580.edgeVec` and
  `Papers.arxiv_2212_07580.wedgeTopMultilinear_edgeVec_ne_zero_iff`: exterior-power encoding
  of `r`-uniform edges so that the top-degree wedge is nonzero if and only if the edges are
  pairwise disjoint.
* `Papers.arxiv_2212_07580.partiteSubspace`,
  `Papers.arxiv_2212_07580.finrank_partiteSubspace_le`,
  `Papers.arxiv_2212_07580.partiteEdgeVec`,
  `Papers.arxiv_2212_07580.partiteWedgeMultilinear`, and
  `Papers.arxiv_2212_07580.partiteWedgeMultilinear_partiteEdgeVec_ne_zero_iff`: the
  `t^r`-dimensional `r`-partite exterior subspace and its disjointness criterion.

## Source correspondence

* `thm-linear-algebra` (`lines 587–589`):
  `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero` and
  `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero_of_finite`.
* Sharpness remark (`line 593`):
  `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero_sharp`.
* Exterior-power deductions of `thm-correia-sudakov-tomon` and the upper bound of
  `thm-fixed-t-f`:
  `Papers.arxiv_2212_07580.wedgeTopMultilinear_edgeVec_ne_zero_iff`,
  `Papers.arxiv_2212_07580.finrank_partiteSubspace_le`, and
  `Papers.arxiv_2212_07580.partiteWedgeMultilinear_partiteEdgeVec_ne_zero_iff`.
-/

public section

namespace Papers.arxiv_2212_07580

private lemma exists_submodule_le_finrank_pred
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {d : ℕ} (hd : Module.finrank F V = d + 1) {S : Submodule F V} (hS : S ≠ ⊤) :
    ∃ V' : Submodule F V, S ≤ V' ∧ Module.finrank F V' = d := by
  have hquot_nontriv : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
  have hquot_pos : 0 < Module.finrank F (V ⧸ S) := Module.finrank_pos
  let bQ := Module.finBasis F (V ⧸ S)
  let idx0 : Fin (Module.finrank F (V ⧸ S)) := ⟨0, hquot_pos⟩
  let g : (V ⧸ S) →ₗ[F] F := bQ.coord idx0
  let ψ : V →ₗ[F] F := g.comp S.mkQ
  refine ⟨LinearMap.ker ψ, fun v hv ↦ ?_, ?_⟩
  · simp [ψ, (Submodule.Quotient.mk_eq_zero S).mpr hv]
  · have hψ_ne : ψ ≠ 0 := by
      intro hzero
      have h1 : g (bQ idx0) = 1 := by simp [g]
      obtain ⟨v, hv⟩ := S.mkQ_surjective (bQ idx0)
      have : ψ v = 0 := congrArg (fun f ↦ f v) hzero
      simp only [ψ, LinearMap.comp_apply, hv, h1] at this
      exact one_ne_zero this
    have hψ_range : LinearMap.range ψ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      obtain ⟨v, hv⟩ : ∃ v, ψ v ≠ 0 := by
        by_contra h
        push Not at h
        exact hψ_ne (LinearMap.ext h)
      refine ⟨(c / ψ v) • v, ?_⟩
      simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_range, finrank_top, Module.finrank_self, hd] at hrn
    omega

private theorem exists_distinct_apply_ne_zero_of_finrank
    {F : Type*} [Field F] {t : ℕ} (ht : 2 ≤ t) (d : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V],
      Module.finrank F V = d →
      ∀ {N : ℕ} (φ : MultilinearMap (RingHom.id F) (fun _ : Fin t ↦ V) F) (x : Fin N → Fin t → V),
      (t - 1) * d < N → (∀ j : Fin N, φ (x j) ≠ 0) →
      ∃ (j : Fin t → Fin N) (y : Fin t → V),
        Function.Injective j ∧ (∀ i : Fin t, y i ∈ Set.range (x (j i))) ∧ φ y ≠ 0 := by
  classical
  induction d with
  | zero =>
    intro V _ _ _ hd N φ x hN hx
    have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    let j0 : Fin N := ⟨0, hpos⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    have h0 : x j0 = 0 := Subsingleton.elim (x j0) 0
    have hzero : φ (x j0) = 0 := by
      rw [h0]
      exact φ.map_coord_zero ⟨0, by omega⟩ rfl
    exact False.elim (hx j0 hzero)
  | succ d ih =>
    intro V _ _ _ hd N φ x hN hx
    have hN_ne : N ≠ 0 := by
      have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
      omega
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
    let last : Fin (N' + 1) := Fin.last N'
    let P : (Fin t → Fin (N' + 1)) → Prop := fun j ↦
      (∃ k, j k = last) ∧
      (∀ a b, j a = j b → j a ≠ last → a = b) ∧
      (∃ y : Fin t → V, (∀ k, y k ∈ Set.range (x (j k))) ∧ φ y ≠ 0)
    let countLast : (Fin t → Fin (N' + 1)) → ℕ := fun j ↦
      (Finset.univ.filter (fun k ↦ j k = last)).card
    let valid : Finset (Fin t → Fin (N' + 1)) := Finset.univ.filter P
    have hconst_mem : (fun _ : Fin t ↦ last) ∈ valid := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨⟨0, by omega⟩, rfl⟩, fun a b _ hne ↦ False.elim (hne rfl),
        ⟨x last, fun k ↦ ⟨k, rfl⟩, hx last⟩⟩
    obtain ⟨j, hj_mem, hj_min⟩ := valid.exists_min_image countLast ⟨_, hconst_mem⟩
    obtain ⟨hj_has_last, hj_inj_other, y, hy_range, hy_ne⟩ := (Finset.mem_filter.mp hj_mem).2
    by_cases hle : countLast j ≤ 1
    · refine ⟨j, y, fun a b hab ↦ ?_, hy_range, hy_ne⟩
      by_cases ha : j a = last
      · have hb : j b = last := hab.symm.trans ha
        by_contra hne
        have hsub : ({a, b} : Finset (Fin t)) ⊆ Finset.univ.filter (fun k ↦ j k = last) := by
          intro k hk
          rw [Finset.mem_insert, Finset.mem_singleton] at hk
          rw [Finset.mem_filter]
          rcases hk with rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
        have hcard2 : 2 ≤ countLast j := by
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        omega
      · exact hj_inj_other a b hab ha
    · have hge2 : 2 ≤ countLast j := by omega
      let S_last : Finset (Fin t) := Finset.univ.filter (fun k ↦ j k = last)
      have hl_ge2 : 2 ≤ S_last.card := hge2
      let U : Finset (Fin (N' + 1)) := Finset.univ.filter (fun a ↦ a ≠ last ∧ a ∉ Set.range j)
      have hU_sub : (Finset.univ \ {last}) \ (S_lastᶜ.image j) ⊆ U := by
        intro a ha
        rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton] at ha
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ha.1.2, fun ⟨k, hk⟩ ↦ ha.2 ?_⟩
        refine Finset.mem_image.mpr ⟨k, ?_, hk⟩
        rw [Finset.mem_compl, Finset.mem_filter]
        exact fun h ↦ ha.1.2 (hk.symm.trans h.2)
      have hU_card : (t - 1) * d < U.card := by
        have h1 : (Finset.univ \ ({last} : Finset (Fin (N' + 1)))).card = N' := by
          simp [Finset.card_sdiff]
        have h2 : (S_lastᶜ.image j).card ≤ S_lastᶜ.card := Finset.card_image_le
        have h3 : S_lastᶜ.card = t - S_last.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        have h4 : N' - (S_lastᶜ.image j).card ≤ U.card := by
          have := Finset.card_le_card hU_sub
          have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ \ {last}) (S_lastᶜ.image j)
          have hinter : ((Finset.univ \ {last}) ∩ (S_lastᶜ.image j)).card ≤
              (S_lastᶜ.image j).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        have hmul : (t - 1) * (d + 1) = (t - 1) * d + (t - 1) := by ring
        omega
      obtain ⟨i0, hi0_mem⟩ := Finset.card_pos.mp (by omega : 0 < S_last.card)
      have hi0_last : j i0 = last := (Finset.mem_filter.mp hi0_mem).2
      let gens : Set V := { v | ∃ a ∈ U, ∃ k : Fin t, x a k = v }
      let S : Submodule F V := Submodule.span F gens
      have hy_not_mem : y i0 ∉ S := by
        intro hyS
        let L : V →ₗ[F] F := φ.toLinearMap y i0
        have hL_ne : L (y i0) ≠ 0 := by
          simpa [L, Function.update_eq_self] using hy_ne
        have hnot_le : ¬ (S ≤ LinearMap.ker L) := fun hle_ker ↦ hL_ne (hle_ker hyS)
        rw [Submodule.span_le, Set.not_subset] at hnot_le
        obtain ⟨v, ⟨a, haU, k, rfl⟩, hv_nker⟩ := hnot_le
        have ha_props : a ≠ last ∧ a ∉ Set.range j := (Finset.mem_filter.mp haU).2
        let j' : Fin t → Fin (N' + 1) := Function.update j i0 a
        let y' : Fin t → V := Function.update y i0 (x a k)
        have hj'_valid : j' ∈ valid := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · obtain ⟨i1, hi1_mem⟩ := Finset.exists_mem_ne hl_ge2 i0
            refine ⟨i1, ?_⟩
            simp only [j', Function.update_of_ne hi1_mem.2]
            exact (Finset.mem_filter.mp hi1_mem.1).2
          · intro c c' hcc' hc_ne
            by_cases hc0 : c = i0 <;> by_cases hc'0 : c' = i0
            · exact hc0.trans hc'0.symm
            · exfalso
              apply ha_props.2
              refine ⟨c', ?_⟩
              dsimp [j'] at hcc'
              rw [← Function.update_of_ne hc'0 a j, ← hcc', hc0, Function.update_self]
            · exfalso
              apply ha_props.2
              refine ⟨c, ?_⟩
              dsimp [j'] at hcc'
              rw [← Function.update_of_ne hc0 a j, hcc', hc'0, Function.update_self]
            · dsimp [j'] at hcc' hc_ne
              rw [Function.update_of_ne hc0, Function.update_of_ne hc'0] at hcc'
              rw [Function.update_of_ne hc0] at hc_ne
              exact hj_inj_other c c' hcc' hc_ne
          · refine ⟨y', fun m ↦ ?_, ?_⟩
            · by_cases hm : m = i0
              · subst hm
                simp [j', y']
              · simp only [j', y', Function.update_of_ne hm]
                exact hy_range m
            · simpa [L, y'] using hv_nker
        have hcount_lt : countLast j' < countLast j := by
          have hfilter : Finset.univ.filter (fun m ↦ j' m = last) = S_last.erase i0 := by
            ext m
            rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
            by_cases hm : m = i0
            · subst hm
              simp [j', ha_props.1]
            · simp [j', hm]
          change (Finset.univ.filter (fun m ↦ j' m = last)).card < S_last.card
          rw [hfilter, Finset.card_erase_of_mem hi0_mem]
          omega
        exact (hj_min j' hj'_valid).not_gt hcount_lt
      have hS_ne_top : S ≠ ⊤ := fun htop ↦ hy_not_mem (htop ▸ Submodule.mem_top)
      obtain ⟨V', hSV', hV'_finrank⟩ := exists_submodule_le_finrank_pred hd hS_ne_top
      let M := U.card
      let e : Fin M ≃ U := U.equivFin.symm
      let φ' : MultilinearMap (RingHom.id F) (fun _ : Fin t ↦ V') F :=
        φ.compLinearMap (fun _ ↦ V'.subtype)
      let x' : Fin M → Fin t → V' := fun m k ↦
        ⟨x (e m) k, hSV' (Submodule.subset_span ⟨e m, (e m).2, k, rfl⟩)⟩
      have hx' : ∀ m : Fin M, φ' (x' m) ≠ 0 := fun m ↦ by
        simpa [φ', x'] using hx (e m).1
      obtain ⟨j', y', hj'_inj, hy'_range, hy'_ne⟩ := ih V' hV'_finrank φ' x' hU_card hx'
      refine ⟨fun i ↦ (e (j' i)).1, fun i ↦ (y' i : V), ?_, fun i ↦ ?_, ?_⟩
      · intro a b hab
        exact hj'_inj (e.injective (Subtype.ext hab))
      · obtain ⟨k, hk⟩ := hy'_range i
        exact ⟨k, congrArg Subtype.val hk⟩
      · simpa [φ'] using hy'_ne

/-- For any vector space `V` over a field `F`, `t ≥ 2`, a `t`-multilinear map `φ : V^t → F`, and
`N` tuples `x j : Fin t → V` with `((t - 1 : ℕ) : Cardinal) * Module.rank F V < N` such that
`φ (x j) ≠ 0` for all `j`, there exist distinct indices `j : Fin t → Fin N` and elements
`y i ∈ Set.range (x (j i))` such that `φ y ≠ 0`. -/
theorem exists_distinct_apply_ne_zero
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {t N : ℕ} (ht : 2 ≤ t)
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin t ↦ V) F)
    (x : Fin N → Fin t → V)
    (hN : ((t - 1 : ℕ) : Cardinal) * Module.rank F V < (N : Cardinal))
    (hx : ∀ j : Fin N, φ (x j) ≠ 0) :
    ∃ (j : Fin t → Fin N) (y : Fin t → V),
      Function.Injective j ∧ (∀ i : Fin t, y i ∈ Set.range (x (j i))) ∧ φ y ≠ 0 := by
  have hrank_lt : Module.rank F V < Cardinal.aleph0 := by
    by_contra hge
    rw [not_lt] at hge
    have ht1 : (1 : Cardinal) ≤ ((t - 1 : ℕ) : Cardinal) := by
      exact_mod_cast (by omega : 1 ≤ t - 1)
    have hle : Cardinal.aleph0 ≤ ((t - 1 : ℕ) : Cardinal) * Module.rank F V := by
      calc
        Cardinal.aleph0 = 1 * Cardinal.aleph0 := (one_mul _).symm
        _ ≤ ((t - 1 : ℕ) : Cardinal) * Module.rank F V := mul_le_mul' ht1 hge
    have hNlt : (N : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    exact absurd (hle.trans_lt (hN.trans hNlt)) (lt_irrefl _)
  have : Module.Finite F V := Module.rank_lt_aleph0_iff.mp hrank_lt
  have hN_nat : (t - 1) * Module.finrank F V < N := by
    rw [← Nat.cast_lt (α := Cardinal), Nat.cast_mul, Module.finrank_eq_rank]
    exact hN
  exact exists_distinct_apply_ne_zero_of_finrank ht (Module.finrank F V) V rfl φ x hN_nat hx

/-- Finite-dimensional specialization of `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero`
stated with `Module.finrank F V`. -/
theorem exists_distinct_apply_ne_zero_of_finite
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {t N : ℕ} (ht : 2 ≤ t)
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin t ↦ V) F)
    (x : Fin N → Fin t → V)
    (hN : (t - 1) * Module.finrank F V < N)
    (hx : ∀ j : Fin N, φ (x j) ≠ 0) :
    ∃ (j : Fin t → Fin N) (y : Fin t → V),
      Function.Injective j ∧ (∀ i : Fin t, y i ∈ Set.range (x (j i))) ∧ φ y ≠ 0 :=
  exists_distinct_apply_ne_zero ht φ x (by
    rw [← Module.finrank_eq_rank, ← Nat.cast_mul, Nat.cast_lt]
    exact hN) hx

/-- Tightness and non-vacuity witness for `thm-linear-algebra` (`line 593`): for any field
`F`, integer `t ≥ 2`, and dimension `d : ℕ`, taking `V = Fin d → F` (so
`Module.finrank F V = d`), there exist a `t`-multilinear map `φ : V^t → F` and `(t - 1) * d`
tuples `x j : Fin t → V` with `φ (x j) ≠ 0` for all `j`, such that no injective
`j : Fin t → Fin ((t - 1) * d)` and choices `y i ∈ Set.range (x (j i))` satisfy `φ y ≠ 0`. -/
theorem exists_distinct_apply_ne_zero_sharp
    (F : Type*) [Field F] {t : ℕ} (ht : 2 ≤ t) (d : ℕ) :
    ∃ (φ : MultilinearMap (RingHom.id F) (fun _ : Fin t ↦ (Fin d → F)) F)
      (x : Fin ((t - 1) * d) → Fin t → (Fin d → F)),
      (∀ j : Fin ((t - 1) * d), φ (x j) ≠ 0) ∧
      ¬ ∃ (j : Fin t → Fin ((t - 1) * d)) (y : Fin t → (Fin d → F)),
        Function.Injective j ∧ (∀ i : Fin t, y i ∈ Set.range (x (j i))) ∧ φ y ≠ 0 := by
  classical
  let φ : MultilinearMap (RingHom.id F) (fun _ : Fin t ↦ (Fin d → F)) F :=
    ∑ s : Fin d,
      (MultilinearMap.mkPiRing F (Fin t) (1 : F)).compLinearMap
        (fun _ ↦ LinearMap.proj (R := F) (φ := fun _ : Fin d ↦ F) s)
  have hφ_apply : ∀ z : Fin t → (Fin d → F), φ z = ∑ s : Fin d, ∏ i : Fin t, z i s := by
    intro z
    simp [φ]
  let coordOf : Fin ((t - 1) * d) → Fin d := fun m ↦ (finProdFinEquiv.symm m).2
  let x : Fin ((t - 1) * d) → Fin t → (Fin d → F) :=
    fun m _ ↦ Pi.single (coordOf m) (1 : F)
  refine ⟨φ, x, fun m ↦ ?_, ?_⟩
  · have hsum : φ (x m) = 1 := by
      rw [hφ_apply]
      have hterm : ∀ s : Fin d,
          (∏ _i : Fin t, x m _i s) = if s = coordOf m then (1 : F) else 0 := by
        intro s
        by_cases hs : s = coordOf m
        · subst hs
          simp [x]
        · have hi0 : (⟨0, by omega⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)) :=
            Finset.mem_univ _
          simp [x, hs, Finset.prod_eq_zero hi0]
      simp_rw [hterm]
      simp
    rw [hsum]
    exact one_ne_zero
  · rintro ⟨j, y, hj_inj, hy_range, hy_ne⟩
    rw [hφ_apply] at hy_ne
    obtain ⟨s, _, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy_ne
    have hcoord : ∀ i : Fin t, coordOf (j i) = s := by
      intro i
      obtain ⟨k, hk⟩ := hy_range i
      have hyi : y i = Pi.single (coordOf (j i)) (1 : F) := hk.symm
      by_contra hne
      have h0 : y i s = 0 := by
        rw [hyi]
        simp [Ne.symm hne]
      exact hs_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    let f : Fin t → Fin (t - 1) := fun i ↦ (finProdFinEquiv.symm (j i)).1
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfi
      have hpair : finProdFinEquiv.symm (j i₁) = finProdFinEquiv.symm (j i₂) :=
        Prod.ext hfi ((hcoord i₁).trans (hcoord i₂).symm)
      exact hj_inj (finProdFinEquiv.symm.injective hpair)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega

/-! ### Vandermonde general position -/

/-- The `m`-th Vandermonde vector `(m^0, m^1, ..., m^(d-1))` in `Fin d → F`. -/
def vandermondeVec (F : Type*) [Semiring F] (d : ℕ) (m : ℕ) : Fin d → F :=
  fun j ↦ (m : F) ^ (j : ℕ)

@[simp]
theorem vandermondeVec_apply (F : Type*) [Semiring F] (d m : ℕ) (j : Fin d) :
    vandermondeVec F d m j = (m : F) ^ (j : ℕ) := by
  rw [vandermondeVec]

theorem vandermondeVec_def (F : Type*) [Semiring F] (d m : ℕ) :
    vandermondeVec F d m = fun j : Fin d ↦ (m : F) ^ (j : ℕ) := by
  ext j
  rw [vandermondeVec_apply]

/-- Over a field of characteristic zero, any `d` distinct Vandermonde vectors in `Fin d → F` are
linearly independent. -/
theorem linearIndependent_vandermondeVec {F : Type*} [Field F] [CharZero F]
    {d : ℕ} {f : Fin d → ℕ} (hf : Function.Injective f) :
    LinearIndependent F (fun i ↦ vandermondeVec F d (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hf_cast : Function.Injective (fun j ↦ (f j : F)) :=
    Nat.cast_injective.comp hf
  have hsum : ∀ k : Fin d, ∑ j : Fin d, c j * (f j : F) ^ (k : ℕ) = 0 := by
    intro k
    have hk := congrFun hc k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vandermondeVec_apply] using hk
  exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_cast hsum) i

/-- Specialization of `Papers.arxiv_2212_07580.linearIndependent_vandermondeVec` to
`Fin M`-indexed points. -/
theorem linearIndependent_vandermondeVec_fin {F : Type*} [Field F] [CharZero F]
    {M d : ℕ} {f : Fin d → Fin M} (hf : Function.Injective f) :
    LinearIndependent F (fun i ↦ vandermondeVec F d (f i).1) :=
  linearIndependent_vandermondeVec (Fin.val_injective.comp hf)

/-! ### Iterated exterior products and top-degree evaluation -/

/-- The `t`-multilinear map sending `(x₀, ..., x_{t-1})` in `(⋀[R]^r M)^t` to their product
in `⋀[R]^(t * r) M`. -/
noncomputable def prodExteriorPower (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (t r : ℕ) : (Fin t → ⋀[R]^r M) →ₘₗ[R] ⋀[R]^(t * r) M where
  toFun x := ⟨(List.ofFn fun i ↦ (x i : ExteriorAlgebra R M)).prod, by
    induction t with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, zero_mul, ExteriorAlgebra.exteriorPower, pow_zero]
      exact ⟨1, by simp⟩
    | succ t ih =>
      rw [List.ofFn_succ, List.prod_cons, Nat.succ_mul, add_comm,
        ExteriorAlgebra.exteriorPower, pow_add]
      exact Submodule.mul_mem_mul (x 0).2 (ih (fun i ↦ x i.succ))⟩
  map_update_add' := by
    classical
    intro _ x i a b
    ext
    exact ((MultilinearMap.mkPiAlgebraFin R t (ExteriorAlgebra R M)).compLinearMap
      (fun _ ↦ (⋀[R]^r M).subtype)).map_update_add x i a b
  map_update_smul' := by
    classical
    intro _ x i c a
    ext
    exact ((MultilinearMap.mkPiAlgebraFin R t (ExteriorAlgebra R M)).compLinearMap
      (fun _ ↦ (⋀[R]^r M).subtype)).map_update_smul x i c a

@[simp]
theorem coe_prodExteriorPower {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (t r : ℕ) (x : Fin t → ⋀[R]^r M) :
    (prodExteriorPower R M t r x : ExteriorAlgebra R M) =
      (List.ofFn fun i ↦ (x i : ExteriorAlgebra R M)).prod := by
  rw [prodExteriorPower]
  rfl

private lemma list_prod_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t r : ℕ} (u : Fin t → Fin r → M) :
    (List.ofFn fun i ↦ ExteriorAlgebra.ιMulti R r (u i)).prod =
      ExteriorAlgebra.ιMulti R (t * r) (fun k ↦ u k.divNat k.modNat) := by
  induction t with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_apply]
  | succ t ih =>
    have hmul : (t + 1) * r = r + t * r := by ring
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ u i.succ),
      ExteriorAlgebra.ιMulti_mul_ιMulti, ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hmul]
    congr 1
    ext k
    simp only [Function.comp_apply]
    have hk_lt : k.1 < r + t * r := hmul ▸ k.2
    by_cases hk : k.1 < r
    · have hcast : Fin.cast hmul k = Fin.castAdd (t * r) ⟨k.1, hk⟩ := rfl
      rw [hcast, Fin.append_left]
      congr 1
      · ext; exact (Nat.div_eq_of_lt hk).symm
      · ext; exact (Nat.mod_eq_of_lt hk).symm
    · have hk_le : r ≤ k.1 := le_of_not_gt hk
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
        have := k.2
        simp [hr0] at this
      let l : Fin (t * r) := ⟨k.1 - r, by omega⟩
      have hcast : Fin.cast hmul k = Fin.natAdd r l := by
        ext
        simp [l, Nat.add_sub_cancel' hk_le]
      rw [hcast, Fin.append_right]
      have hdiv : k.1 / r = l.1 / r + 1 := by
        have := Nat.div_eq_sub_div hr_pos hk_le
        simpa [l, add_comm] using this
      have hmod : k.1 % r = l.1 % r := by
        simpa [l] using Nat.mod_eq_sub_mod hk_le
      congr 1
      · ext; exact hdiv.symm
      · ext; exact hmod.symm

@[simp]
theorem prodExteriorPower_apply_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t r : ℕ} (u : Fin t → Fin r → M) :
    prodExteriorPower R M t r (fun i ↦ exteriorPower.ιMulti R r (u i)) =
      exteriorPower.ιMulti R (t * r)
        (fun k ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  ext
  simpa [coe_prodExteriorPower] using list_prod_ιMulti u

/-- Given a basis `b : Module.Basis (Fin (t * r)) R M`, `wedgeTopMultilinear b` is the
`t`-multilinear functional `(⋀[R]^r M)^t → R` computing the top-degree wedge determinant of the
product of `t` `r`-forms. -/
noncomputable def wedgeTopMultilinear {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t r : ℕ} (b : Module.Basis (Fin (t * r)) R M) : (Fin t → ⋀[R]^r M) →ₘₗ[R] R :=
  b.exteriorPowerTopEquiv.toLinearMap.compMultilinearMap (prodExteriorPower R M t r)

theorem wedgeTopMultilinear_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t r : ℕ} (b : Module.Basis (Fin (t * r)) R M) (x : Fin t → ⋀[R]^r M) :
    wedgeTopMultilinear b x = b.exteriorPowerTopEquiv (prodExteriorPower R M t r x) := by
  rw [wedgeTopMultilinear]
  rfl

@[simp]
theorem wedgeTopMultilinear_apply_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {t r : ℕ} (b : Module.Basis (Fin (t * r)) R M) (u : Fin t → Fin r → M) :
    wedgeTopMultilinear b (fun i ↦ exteriorPower.ιMulti R r (u i)) =
      b.det (fun k ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  simp [wedgeTopMultilinear]

/-- Over a field, a family of `n` vectors has nonzero determinant with respect to a basis indexed
by `Fin n` if and only if the family is linearly independent. -/
theorem basis_det_ne_zero_iff_linearIndependent {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] {n : ℕ} (b : Module.Basis (Fin n) F W) (v : Fin n → W) :
    b.det v ≠ 0 ↔ LinearIndependent F v := by
  rw [← exteriorPower.ιMulti_ne_zero_iff, b.exteriorPower_ιMulti_eq_det_smul v,
    smul_ne_zero_iff]
  have hb : exteriorPower.ιMulti F n ⇑b ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff ⇑b).mpr b.linearIndependent
  exact (and_iff_left hb).symm

/-! ### Hypergraph edge encoding for `thm-correia-sudakov-tomon` -/

/-- Exterior-power vector `edgeVec z r e ∈ ⋀[R]^r W` associated to an `r`-element subset
`e : Finset α` via a vertex map `z : α → W`, taking the wedge in the increasing order of `α`
and returning `0` if `e.card ≠ r`. -/
noncomputable def edgeVec {R W α : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [LinearOrder α] (z : α → W) (r : ℕ) (e : Finset α) : ⋀[R]^r W :=
  if h : e.card = r then exteriorPower.ιMulti R r (z ∘ e.orderEmbOfFin h) else 0

theorem edgeVec_def {R W α : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [LinearOrder α] (z : α → W) (r : ℕ) (e : Finset α) :
    edgeVec (R := R) z r e =
      if h : e.card = r then exteriorPower.ιMulti R r (z ∘ e.orderEmbOfFin h) else 0 := by
  rw [edgeVec]

@[simp]
theorem edgeVec_of_card {R W α : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [LinearOrder α] (z : α → W) {r : ℕ} {e : Finset α} (h : e.card = r) :
    edgeVec (R := R) z r e = exteriorPower.ιMulti R r (z ∘ e.orderEmbOfFin h) := by
  simp [edgeVec, h]

/-- Outside cardinality `r`, the exterior edge vector `edgeVec z r e` is `0`. -/
@[simp]
theorem edgeVec_of_card_ne {R W α : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [LinearOrder α] (z : α → W) {r : ℕ} {e : Finset α} (h : e.card ≠ r) :
    edgeVec (R := R) z r e = 0 := by
  simp [edgeVec, h]

/-- If `z : α → W` is in `(t * r)`-general position, then the top-degree wedge of `edgeVec` on
`t` edges of size `r` is nonzero if and only if the `t` edges are pairwise disjoint. -/
theorem wedgeTopMultilinear_edgeVec_ne_zero_iff {F W α : Type*} [Field F] [AddCommGroup W]
    [Module F W] [LinearOrder α] {t r : ℕ} (b : Module.Basis (Fin (t * r)) F W)
    {z : α → W} (hz : ∀ f : Fin (t * r) → α, Function.Injective f → LinearIndependent F (z ∘ f))
    {e : Fin t → Finset α} (he : ∀ i, (e i).card = r) :
    wedgeTopMultilinear b (fun i ↦ edgeVec (R := F) z r (e i)) ≠ 0 ↔
      Pairwise (fun a c ↦ Disjoint (e a) (e c)) := by
  have heq : (fun i ↦ edgeVec (R := F) z r (e i)) =
      fun i ↦ exteriorPower.ιMulti F r (z ∘ (e i).orderEmbOfFin (he i)) := by
    ext1 i
    exact edgeVec_of_card z (he i)
  rw [heq, wedgeTopMultilinear_apply_ιMulti, basis_det_ne_zero_iff_linearIndependent]
  let idx : Fin (t * r) → α := fun k ↦
    (e (finProdFinEquiv.symm k).1).orderEmbOfFin (he _) (finProdFinEquiv.symm k).2
  have hcomp : (fun k ↦ (z ∘ (e (finProdFinEquiv.symm k).1).orderEmbOfFin
      (he (finProdFinEquiv.symm k).1)) (finProdFinEquiv.symm k).2) = z ∘ idx := rfl
  rw [hcomp]
  constructor
  · intro hli a c hac
    rw [Finset.disjoint_left]
    intro v hva hvc
    obtain ⟨j1, hj1⟩ : ∃ j1 : Fin r, (e a).orderEmbOfFin (he a) j1 = v := by
      have hmem : v ∈ Set.range ((e a).orderEmbOfFin (he a)) := by
        simpa [Finset.range_orderEmbOfFin] using hva
      exact hmem
    obtain ⟨j2, hj2⟩ : ∃ j2 : Fin r, (e c).orderEmbOfFin (he c) j2 = v := by
      have hmem : v ∈ Set.range ((e c).orderEmbOfFin (he c)) := by
        simpa [Finset.range_orderEmbOfFin] using hvc
      exact hmem
    let k1 : Fin (t * r) := finProdFinEquiv (a, j1)
    let k2 : Fin (t * r) := finProdFinEquiv (c, j2)
    have hk_ne : k1 ≠ k2 := fun h ↦ by
      have hpair := finProdFinEquiv.injective h
      exact hac (congrArg Prod.fst hpair)
    have hval_eq : (z ∘ idx) k1 = (z ∘ idx) k2 := by
      simp only [Function.comp_apply, idx, k1, k2, finProdFinEquiv.symm_apply_apply]
      rw [hj1, hj2]
    exact hk_ne (hli.injective hval_eq)
  · intro hpair
    apply hz idx
    intro k1 k2 hk
    have hmem1 : idx k1 ∈ e (finProdFinEquiv.symm k1).1 := Finset.orderEmbOfFin_mem _ _ _
    have hmem2 : idx k2 ∈ e (finProdFinEquiv.symm k2).1 := Finset.orderEmbOfFin_mem _ _ _
    have hfst : (finProdFinEquiv.symm k1).1 = (finProdFinEquiv.symm k2).1 := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hpair hne) hmem1) (hk ▸ hmem2)
    have hsnd : (finProdFinEquiv.symm k1).2 = (finProdFinEquiv.symm k2).2 := by
      have horder : ∀ {x y : Fin t} (hxy : x = y) (hx : (e x).card = r) (hy : (e y).card = r)
          {j1 j2 : Fin r}, (e x).orderEmbOfFin hx j1 = (e y).orderEmbOfFin hy j2 → j1 = j2 := by
        rintro x _ rfl hx hy j1 j2 hj
        exact ((e x).orderEmbOfFin hx).injective hj
      exact horder hfst (he _) (he _) hk
    exact finProdFinEquiv.symm.injective (Prod.ext hfst hsnd)

/-! ### `r`-partite subspace and edge encoding for `thm-fixed-t-f` -/

/-- The canonical inclusion of `Fin t → R` into the `k`-th block of `Fin r × Fin t → R`. -/
noncomputable def partiteIncl (R : Type*) [Semiring R] (r t : ℕ) (k : Fin r) :
    (Fin t → R) →ₗ[R] (Fin r × Fin t → R) where
  toFun u p := if p.1 = k then u p.2 else 0
  map_add' u v := by
    ext p
    by_cases h : p.1 = k <;> simp [h]
  map_smul' c u := by
    ext p
    by_cases h : p.1 = k <;> simp [h]

@[simp]
theorem partiteIncl_apply (R : Type*) [Semiring R] (r t : ℕ) (k : Fin r)
    (u : Fin t → R) (p : Fin r × Fin t) :
    partiteIncl R r t k u p = if p.1 = k then u p.2 else 0 := by
  rw [partiteIncl]
  rfl

/-- The subspace of `⋀[R]^r (Fin r × Fin t → R)` spanned by pure `r`-wedges with one factor
in each of the `r` coordinate blocks. -/
noncomputable def partiteSubspace (R : Type*) [CommRing R] (r t : ℕ) :
    Submodule R (⋀[R]^r (Fin r × Fin t → R)) :=
  Submodule.span R
    { x | ∃ w : Fin r → (Fin t → R),
      x = exteriorPower.ιMulti R r (fun k ↦ partiteIncl R r t k (w k)) }

theorem partiteSubspace_def (R : Type*) [CommRing R] (r t : ℕ) :
    partiteSubspace R r t = Submodule.span R
      { x | ∃ w : Fin r → (Fin t → R),
        x = exteriorPower.ιMulti R r (fun k ↦ partiteIncl R r t k (w k)) } := by
  rw [partiteSubspace]

/-- The `r`-partite exterior subspace has dimension at most `t ^ r`. -/
theorem finrank_partiteSubspace_le (F : Type*) [Field F] (r t : ℕ) :
    Module.finrank F (partiteSubspace F r t) ≤ t ^ r := by
  classical
  let e : Fin t → (Fin t → F) := fun j ↦ Pi.single j 1
  let basisGen : (Fin r → Fin t) → ⋀[F]^r (Fin r × Fin t → F) := fun f ↦
    exteriorPower.ιMulti F r (fun k ↦ partiteIncl F r t k (e (f k)))
  have hle : partiteSubspace F r t ≤ Submodule.span F (Set.range basisGen) := by
    rw [partiteSubspace, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hw : ∀ k : Fin r,
        partiteIncl F r t k (w k) = ∑ j : Fin t, w k j • partiteIncl F r t k (e j) := by
      intro k
      have hwk : w k = ∑ j : Fin t, w k j • e j := by
        ext j
        simp [e, Pi.single_apply]
      conv_lhs => rw [hwk, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
    have hfun : (fun k ↦ partiteIncl F r t k (w k)) =
        fun k ↦ ∑ j : Fin t, w k j • partiteIncl F r t k (e j) := funext hw
    rw [hfun]
    have hsum := ((exteriorPower.ιMulti F r).toMultilinearMap).map_sum_finset
      (fun k j ↦ w k j • partiteIncl F r t k (e j)) (fun _ ↦ Finset.univ)
    change exteriorPower.ιMulti F r
        (fun k ↦ ∑ j ∈ Finset.univ, w k j • partiteIncl F r t k (e j)) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.univ),
        exteriorPower.ιMulti F r (fun k ↦ w k (f k) • partiteIncl F r t k (e (f k))) at hsum
    rw [hsum]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    have hsmul := ((exteriorPower.ιMulti F r).toMultilinearMap).map_smul_univ
      (fun k ↦ w k (f k)) (fun k ↦ partiteIncl F r t k (e (f k)))
    change exteriorPower.ιMulti F r (fun k ↦ w k (f k) • partiteIncl F r t k (e (f k))) =
      (∏ k : Fin r, w k (f k)) • basisGen f at hsmul
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  calc
    Module.finrank F (partiteSubspace F r t)
      ≤ Module.finrank F (Submodule.span F (Set.range basisGen)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin r → Fin t) := finrank_range_le_card basisGen
    _ = t ^ r := by simp

/-- The `r`-partite edge vector in `partiteSubspace R r t` associated to an `r`-tuple of vertices
`v : Fin r → α` via part-wise embeddings `z : Fin r → α → (Fin t → R)`. -/
noncomputable def partiteEdgeVec {R α : Type*} [CommRing R] {r t : ℕ}
    (z : Fin r → α → (Fin t → R)) (v : Fin r → α) : partiteSubspace R r t :=
  ⟨exteriorPower.ιMulti R r (fun k ↦ partiteIncl R r t k (z k (v k))),
    Submodule.subset_span ⟨fun k ↦ z k (v k), rfl⟩⟩

@[simp]
theorem coe_partiteEdgeVec {R α : Type*} [CommRing R] {r t : ℕ}
    (z : Fin r → α → (Fin t → R)) (v : Fin r → α) :
    (partiteEdgeVec (R := R) z v : ⋀[R]^r (Fin r × Fin t → R)) =
      exteriorPower.ιMulti R r (fun k ↦ partiteIncl R r t k (z k (v k))) := by
  rw [partiteEdgeVec]

/-- Canonical basis of `Fin r × Fin t → R` indexed by `Fin (t * r)`. -/
noncomputable def partiteBasis (R : Type*) [CommRing R] (r t : ℕ) :
    Module.Basis (Fin (t * r)) R (Fin r × Fin t → R) :=
  (Pi.basisFun R (Fin r × Fin t)).reindex (finProdFinEquiv.trans (finCongr (mul_comm r t)))

theorem partiteBasis_def (R : Type*) [CommRing R] (r t : ℕ) :
    partiteBasis R r t =
      (Pi.basisFun R (Fin r × Fin t)).reindex
        (finProdFinEquiv.trans (finCongr (mul_comm r t))) := by
  rw [partiteBasis]

/-- The `t`-multilinear functional on `partiteSubspace R r t` obtained by restricting
`wedgeTopMultilinear (partiteBasis R r t)`. -/
noncomputable def partiteWedgeMultilinear (R : Type*) [CommRing R] (r t : ℕ) :
    (Fin t → partiteSubspace R r t) →ₘₗ[R] R :=
  (wedgeTopMultilinear (partiteBasis R r t)).compLinearMap
    (fun _ ↦ (partiteSubspace R r t).subtype)

@[simp]
theorem partiteWedgeMultilinear_apply (R : Type*) [CommRing R] (r t : ℕ)
    (x : Fin t → partiteSubspace R r t) :
    partiteWedgeMultilinear R r t x =
      wedgeTopMultilinear (partiteBasis R r t) (fun i ↦ (x i : ⋀[R]^r (Fin r × Fin t → R))) := by
  rw [partiteWedgeMultilinear]
  rfl

/-- If `z k : α → (Fin t → F)` is in `t`-general position for every part `k : Fin r`, then
`partiteWedgeMultilinear` on `t` `r`-partite edges is nonzero if and only if the `t` edges use
distinct vertices in every part `k : Fin r`. -/
theorem partiteWedgeMultilinear_partiteEdgeVec_ne_zero_iff {F α : Type*} [Field F] {r t : ℕ}
    {z : Fin r → α → (Fin t → F)}
    (hz : ∀ k : Fin r, ∀ f : Fin t → α, Function.Injective f → LinearIndependent F (z k ∘ f))
    (v : Fin t → Fin r → α) :
    partiteWedgeMultilinear F r t (fun i ↦ partiteEdgeVec (R := F) z (v i)) ≠ 0 ↔
      ∀ k : Fin r, Function.Injective (fun i ↦ v i k) := by
  rw [partiteWedgeMultilinear_apply]
  have heq : (fun i ↦ (partiteEdgeVec (R := F) z (v i) : ⋀[F]^r (Fin r × Fin t → F))) =
      fun i ↦ exteriorPower.ιMulti F r (fun k ↦ partiteIncl F r t k (z k (v i k))) := by
    ext1 i
    exact coe_partiteEdgeVec (R := F) z (v i)
  rw [heq, wedgeTopMultilinear_apply_ιMulti, basis_det_ne_zero_iff_linearIndependent]
  let w : Fin (t * r) → (Fin r × Fin t → F) := fun p ↦
    partiteIncl F r t (finProdFinEquiv.symm p).2 (z (finProdFinEquiv.symm p).2
      (v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
  change LinearIndependent F w ↔ ∀ k : Fin r, Function.Injective (fun i ↦ v i k)
  constructor
  · intro hli k i1 i2 hi
    let p1 : Fin (t * r) := finProdFinEquiv (i1, k)
    let p2 : Fin (t * r) := finProdFinEquiv (i2, k)
    have hwp : w p1 = w p2 := by
      simp only [w, p1, p2, finProdFinEquiv.symm_apply_apply, hi]
    have hp := hli.injective hwp
    exact congrArg Prod.fst (finProdFinEquiv.injective hp)
  · intro hinj
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hpart : ∀ k : Fin r, ∀ i : Fin t, c (finProdFinEquiv (i, k)) = 0 := by
      intro k
      have hlin := (Fintype.linearIndependent_iff.mp (hz k (fun i ↦ v i k) (hinj k)))
        (fun i ↦ c (finProdFinEquiv (i, k)))
      apply hlin
      ext j
      have hcj := congrFun hc (k, j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right] at hcj
      have hsingle : ∀ k' ∈ (Finset.univ : Finset (Fin r)),
          (∑ i : Fin t, c (finProdFinEquiv (i, k')) *
            w (finProdFinEquiv (i, k')) (k, j)) =
          if k' = k then ∑ i : Fin t, c (finProdFinEquiv (i, k)) * z k (v i k) j else 0 := by
        intro k' _
        by_cases hk' : k' = k
        · subst hk'
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [w, finProdFinEquiv.symm_apply_apply, partiteIncl_apply, ↓reduceIte]
        · simp only [hk', ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp only [w, finProdFinEquiv.symm_apply_apply, partiteIncl_apply,
            Ne.symm hk', ↓reduceIte, mul_zero]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_congr rfl hsingle] at hcj
      simpa using hcj
    have hp := hpart (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1
    rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hp

end Papers.arxiv_2212_07580
