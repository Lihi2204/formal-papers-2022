module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujan Pal, Jyotirmoy Poddar, "A Study Of
   Some Generalized Central Sets Theorem Along Phulara's Way", arXiv:2207.01247 (v3),
   https://arxiv.org/abs/2207.01247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01247.Defs
public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic
public import PaperLib.Combinatorics.CentralSet.StoneCech
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Near-Zero Stone--Čech Compactification and Minimal Kernel Algebra

This module develops the topological, semigroup, star-set, and minimal-kernel theory for the
near-zero Stone--Čech subsemigroup `0^+(S)` in `arXiv:2207.01247v3` (*Some Generalized Central
Sets Theorem Near Zero Along Phulara's Way*, Jyotirmoy Poddar and Sujan Pal), building on the core
definitions in `Papers.arxiv_2207_01247.Defs` under standard Lean axioms:

1. **Topological density in `(0, +∞)` (`DensePosAddSubsemigroup.dense_Ioi`)**: every dense
   positive additive subsemigroup `S ⊆ ((0, +∞), +)` is dense in `Set.Ioi (0 : ℝ)`.
2. **Topological and semigroup structure of `0^+(S)` (`Definition 2.3`, `main.tex` line 288)**:
   closedness (`isClosed_zeroPlus`), nonemptiness (`zeroPlus_nonempty`), containment in the
   Stone--Čech remainder `β S*` (`zeroPlus_subset_remainderSet`), compact Hausdorff right
   topological semigroup instances (`Nonempty`, `CompactSpace`, `IsRightTopologicalSemigroup`),
   nonemptiness of the minimal kernel `K(0^+(S))` (`minimalIdeal_zeroPlus_nonempty`), and
   existence of minimal idempotents (`exists_isMinimalIdempotentElem_zeroPlus`).
3. **Star-set translation invariance (`main.tex` lines 359–361)**: Hindman--Strauss Corollary 4.14
   (`leftAddPreimageSet_betaAddStar_mem_paper`, `leftAddPreimageSet_betaAddStar_mem_zeroPlus`).
4. **Near-zero largeness and minimal-kernel lemmas (`Definition 2.4(1)–(2)`, `main.tex` lines
   294–304)**: kernel characterization of central sets near zero
   (`isCentralNearZero_iff_mem_minimalIdeal_idempotent`) and supporting minimal-kernel lemmas
   used for `J_0(S)` in `NearZeroJSets.lean`
   (`exists_mem_minimalIdeal_zeroPlus_imp_isPiecewiseSyndeticNearZero`,
   `IsCentralNearZero.isPiecewiseSyndeticNearZero`, `IsThickNearZero.isPiecewiseSyndeticNearZero`,
   `IsSyndeticNearZero.inter_isThickNearZero_mem_minimalIdeal_zeroPlus`).
-/

public section

namespace Papers.arxiv_2207_01247

open Filter Set Topology

/-! ### 1. Topological Density of `DensePosAddSubsemigroup` in `(0, +∞)` -/

namespace DensePosAddSubsemigroup

private lemma natCast_mul_mem_of_pos (S : DensePosAddSubsemigroup) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ S.carrier) : (n : ℝ) * x ∈ S.carrier := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ m =>
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      have hcast : ((m + 2 : ℕ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x + x := by
        push_cast
        ring
      rw [hcast]
      exact S.carrier.add_mem' (ih (Nat.succ_pos m)) hx

/-- Every dense positive additive subsemigroup `S` is topologically dense in `Set.Ioi (0 : ℝ)`. -/
theorem dense_Ioi (S : DensePosAddSubsemigroup) :
    DenseRange (fun x : S ↦ (⟨(x : ℝ), S.coe_pos x⟩ : Set.Ioi (0 : ℝ))) := by
  rw [denseRange_iff_closure_range]
  ext ⟨u, hu⟩
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro r hr
  have hε : 0 < min u r := lt_min hu hr
  obtain ⟨x, hxS, hxε⟩ := S.dense_near_zero (min u r) hε
  have hx_pos : 0 < x := S.pos x hxS
  have hxu : x < u := lt_of_lt_of_le hxε (min_le_left _ _)
  have hxr : x < r := lt_of_lt_of_le hxε (min_le_right _ _)
  let n : ℕ := ⌊u / x⌋₊
  have hn_ge_one : 1 ≤ n := by
    rw [Nat.le_floor_iff (div_nonneg hu.le hx_pos.le)]
    simpa using le_of_lt ((one_lt_div hx_pos).mpr hxu)
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn_ge_one
  have hnx_mem : (n : ℝ) * x ∈ S.carrier := S.natCast_mul_mem_of_pos hn_pos hxS
  have hnx_le : (n : ℝ) * x ≤ u :=
    (le_div_iff₀ hx_pos).mp (Nat.floor_le (div_nonneg hu.le hx_pos.le))
  have hu_lt : u < (n : ℝ) * x + x := by
    have h1 : u / x < (n : ℝ) + 1 := Nat.lt_floor_add_one (u / x)
    have h2 : u < ((n : ℝ) + 1) * x := (div_lt_iff₀ hx_pos).mp h1
    linarith
  refine ⟨⟨(n : ℝ) * x, S.pos _ hnx_mem⟩, ⟨⟨(n : ℝ) * x, hnx_mem⟩, rfl⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hnx_le)]
  linarith

end DensePosAddSubsemigroup

/-! ### 2. Topological and Minimal-Kernel Structure of `0^+(S)` (Definition 2.3) -/

section ZeroPlus

open scoped PaperLib.UltrafilterSemigroup

/-- `0^+(S)` is closed in `Ultrafilter S`. -/
theorem isClosed_zeroPlus (S : DensePosAddSubsemigroup) : IsClosed (zeroPlus S) := by
  have heq : zeroPlus S =
      ⋂ ε : {ε : ℝ // 0 < ε}, {p : Ultrafilter S | {x : S | (x : ℝ) < ε.1} ∈ p} := by
    ext p
    simp only [mem_zeroPlus_iff, Set.mem_iInter, Subtype.forall, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun ε ↦ ultrafilter_isClosed_basic {x : S | (x : ℝ) < ε.1}

/-- `0^+(S)` is nonempty for every dense positive additive subsemigroup `S`. -/
theorem zeroPlus_nonempty (S : DensePosAddSubsemigroup) : (zeroPlus S).Nonempty := by
  let ℱ : Set (Set S) := Set.range fun ε : {ε : ℝ // 0 < ε} ↦ {x : S | (x : ℝ) < ε.1}
  have hfip : ∀ T : Finset (Set S), (T : Set (Set S)) ⊆ ℱ → (⋂₀ (T : Set (Set S))).Nonempty := by
    intro T hT
    by_cases hTne : T.Nonempty
    · classical
      let pick : Set S → {ε : ℝ // 0 < ε} := fun B ↦
        if hB : B ∈ ℱ then Classical.choose hB else ⟨1, zero_lt_one⟩
      let ε₀ : ℝ := T.inf' hTne fun B ↦ (pick B).1
      have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hTne).mpr fun B _ ↦ (pick B).2
      obtain ⟨x, hx⟩ := S.exists_lt hε₀
      refine ⟨x, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
      have hBℱ : B ∈ ℱ := hT hBT
      have hEq : {y : S | (y : ℝ) < (pick B).1} = B := by
        dsimp only [pick]
        split_ifs
        exact Classical.choose_spec hBℱ
      rw [← hEq]
      exact lt_of_lt_of_le hx (Finset.inf'_le (fun A ↦ (pick A).1) hBT)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne]
      simp
  obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ℱ hfip
  exact ⟨p, fun ε hε ↦ hp ⟨⟨ε, hε⟩, rfl⟩⟩

/-- Every ultrafilter in `0^+(S)` is nonprincipal (`0^+(S) ⊆ β S*`). -/
theorem zeroPlus_subset_remainderSet (S : DensePosAddSubsemigroup) :
    zeroPlus S ⊆ Ultrafilter.remainderSet S := by
  intro p hp
  rw [Ultrafilter.mem_remainderSet_iff]
  intro s rfl
  have hmem := hp (s : ℝ) (S.coe_pos s)
  rw [Ultrafilter.mem_pure, Set.mem_ofPred_eq] at hmem
  exact lt_irrefl _ hmem

instance (S : DensePosAddSubsemigroup) : Nonempty (ZeroPlus S) :=
  (zeroPlus_nonempty S).to_subtype

instance (S : DensePosAddSubsemigroup) : CompactSpace (ZeroPlus S) :=
  isCompact_iff_compactSpace.mp (isClosed_zeroPlus S).isCompact

instance (S : DensePosAddSubsemigroup) :
    IsRightTopologicalSemigroup (Multiplicative (ZeroPlus S)) where
  continuous_mul_right y := by
    have hcont : Continuous (fun p : ZeroPlus S ↦ p + y.toAdd) :=
      ((Ultrafilter.continuous_add_left y.toAdd.1).comp continuous_subtype_val).subtype_mk _
    exact Homeomorph.ofAdd.continuous.comp (hcont.comp Homeomorph.ofAdd.symm.continuous)

/-- The minimal two-sided ideal `K(0^+(S))` of `0^+(S)` is nonempty. -/
theorem minimalIdeal_zeroPlus_nonempty (S : DensePosAddSubsemigroup) :
    (AddSemigroup.minimalIdeal (ZeroPlus S)).Nonempty :=
  AddSemigroup.minimalIdeal_nonempty

/-- `0^+(S)` contains at least one minimal additive idempotent. -/
theorem exists_isMinimalIdempotentElem_zeroPlus (S : DensePosAddSubsemigroup) :
    ∃ p : ZeroPlus S, AddSemigroup.IsMinimalIdempotentElem p :=
  AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative

end ZeroPlus

/-! ### 3. Star-Set Translation Invariance (`main.tex` lines 359–361) -/

section StarSet

open scoped PaperLib.UltrafilterSemigroup

/-- Hindman--Strauss Corollary 4.14 (`main.tex` lines 359–361): for an additive idempotent
ultrafilter `p + p = p` on an additive semigroup `S` and any `s ∈ A⋆(p)`, the left translate
`-s + A⋆(p)` belongs to `p`. -/
theorem leftAddPreimageSet_betaAddStar_mem_paper {S : Type*} [AddSemigroup S]
    {p : Ultrafilter S} {A : Set S} (hp : p + p = p) {s : S}
    (hs : s ∈ Ultrafilter.betaAddStar p A) :
    Set.leftAddPreimageSet s (Ultrafilter.betaAddStar p A) ∈ p :=
  Ultrafilter.leftAddPreimageSet_betaAddStar_mem hp hs

/-- Specialization of Hindman--Strauss Corollary 4.14 to an additive idempotent `p : ZeroPlus S`.
-/
theorem leftAddPreimageSet_betaAddStar_mem_zeroPlus {S : DensePosAddSubsemigroup}
    {p : ZeroPlus S} {A : Set S} (hp : p + p = p) {s : S}
    (hs : s ∈ Ultrafilter.betaAddStar (p : Ultrafilter S) A) :
    Set.leftAddPreimageSet s (Ultrafilter.betaAddStar (p : Ultrafilter S) A) ∈
      (p : Ultrafilter S) :=
  Ultrafilter.leftAddPreimageSet_betaAddStar_mem (congrArg Subtype.val hp) hs

end StarSet

/-! ### 4. Near-Zero Largeness and Minimal-Kernel Lemmas (`Definition 2.4(1)–(2)`) -/

section NearZeroLargeness

open scoped PaperLib.UltrafilterSemigroup

/-- A subset `A ⊆ S` is central near zero if and only if there exists an additive idempotent
`p ∈ K(0^+(S))` with `A ∈ p`. -/
theorem isCentralNearZero_iff_mem_minimalIdeal_idempotent (S : DensePosAddSubsemigroup)
    (A : Set S) :
    IsCentralNearZero S A ↔
      ∃ p ∈ AddSemigroup.minimalIdeal (ZeroPlus S), p + p = p ∧ A ∈ (p : Ultrafilter S) := by
  rw [isCentralNearZero_iff]
  simp only [AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal]
  exact ⟨fun ⟨p, ⟨hpK, hpp⟩, hpA⟩ ↦ ⟨p, hpK, hpp, hpA⟩,
    fun ⟨p, hpK, hpp, hpA⟩ ↦ ⟨p, ⟨hpK, hpp⟩, hpA⟩⟩

private lemma range_add_right_eq_of_isMinimalLeftIdeal_zeroPlus {S : DensePosAddSubsemigroup}
    {L : Set (ZeroPlus S)} (hL : AddSemigroup.IsMinimalLeftIdeal (ZeroPlus S) L)
    {q : ZeroPlus S} (hqL : q ∈ L) :
    Set.range (fun r : ZeroPlus S ↦ r + q) = L := by
  have hsub : Set.range (fun r : ZeroPlus S ↦ r + q) ⊆ L := by
    rintro _ ⟨r, rfl⟩
    exact hL.add_mem r hqL
  have hideal :
      AddSemigroup.IsLeftIdeal (ZeroPlus S) (Set.range (fun r : ZeroPlus S ↦ r + q)) :=
    ⟨⟨q + q, q, rfl⟩, fun s _ ⟨r, hr⟩ ↦ ⟨s + r, by dsimp only at hr ⊢; rw [← hr, add_assoc]⟩⟩
  exact hL.eq_of_subset hsub hideal

private lemma isCompact_of_isMinimalLeftIdeal_zeroPlus {S : DensePosAddSubsemigroup}
    {L : Set (ZeroPlus S)} (hL : AddSemigroup.IsMinimalLeftIdeal (ZeroPlus S) L) :
    IsCompact L := by
  obtain ⟨q, hqL⟩ := hL.nonempty
  rw [← range_add_right_eq_of_isMinimalLeftIdeal_zeroPlus hL hqL]
  have hcont : Continuous (fun r : ZeroPlus S ↦ r + q) :=
    ((Ultrafilter.continuous_add_left q.1).comp continuous_subtype_val).subtype_mk _
  exact isCompact_range hcont

private lemma isThickNearZero_of_mem_isMinimalLeftIdeal_zeroPlus {S : DensePosAddSubsemigroup}
    {L : Set (ZeroPlus S)} (hL : AddSemigroup.IsMinimalLeftIdeal (ZeroPlus S) L)
    {B : Set S} (hBL : ∀ q ∈ L, B ∈ (q : Ultrafilter S)) :
    IsThickNearZero S B := by
  obtain ⟨q, hqL⟩ := hL.nonempty
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ x : S, (x : ℝ) < ε →
      Set.leftAddPreimageSet x B ∈ (q : Ultrafilter S) := by
    by_contra! hnot
    let D : Set S := {x : S | Set.leftAddPreimageSet x B ∉ (q : Ultrafilter S)}
    let ℱ : Set (Set S) :=
      insert D (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ {x : S | (x : ℝ) < ε.1})
    have hfip : ∀ T : Finset (Set S), (T : Set (Set S)) ⊆ ℱ →
        (⋂₀ (T : Set (Set S))).Nonempty := by
      intro T hT
      let T' : Finset (Set S) := T.erase D
      have hT'_sub : (T' : Set (Set S)) ⊆
          Set.range fun ε : {ε : ℝ // 0 < ε} ↦ {x : S | (x : ℝ) < ε.1} := by
        intro C hC
        have hCT : C ∈ T := Finset.mem_of_mem_erase hC
        have hne : C ≠ D := (Finset.mem_erase.mp hC).1
        rcases Set.mem_insert_iff.mp (hT hCT) with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
      by_cases hT'ne : T'.Nonempty
      · classical
        let pick : Set S → {ε : ℝ // 0 < ε} := fun C ↦
          if hC : C ∈ Set.range fun ε : {ε : ℝ // 0 < ε} ↦ {x : S | (x : ℝ) < ε.1} then
            Classical.choose hC
          else ⟨1, zero_lt_one⟩
        let ε₀ : ℝ := T'.inf' hT'ne fun C ↦ (pick C).1
        have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hT'ne).mpr fun C _ ↦ (pick C).2
        obtain ⟨x, hxε₀, hxD⟩ := hnot ε₀ hε₀
        refine ⟨x, Set.mem_sInter.mpr fun C hCT ↦ ?_⟩
        by_cases hCD : C = D
        · subst hCD
          exact hxD
        · have hCT' : C ∈ T' := Finset.mem_erase.mpr ⟨hCD, hCT⟩
          have hC_rng := hT'_sub hCT'
          have hEq : {y : S | (y : ℝ) < (pick C).1} = C := by
            dsimp only [pick]
            split_ifs
            exact Classical.choose_spec hC_rng
          rw [← hEq]
          exact lt_of_lt_of_le hxε₀ (Finset.inf'_le (fun A ↦ (pick A).1) hCT')
      · obtain ⟨x, _, hxD⟩ := hnot 1 zero_lt_one
        refine ⟨x, Set.mem_sInter.mpr fun C hCT ↦ ?_⟩
        by_cases hCD : C = D
        · subst hCD
          exact hxD
        · exfalso
          exact hT'ne ⟨C, Finset.mem_erase.mpr ⟨hCD, hCT⟩⟩
    obtain ⟨u, hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ℱ hfip
    have hu_zp : u ∈ zeroPlus S := fun ε hε ↦ hu (Set.mem_insert_of_mem D ⟨⟨ε, hε⟩, rfl⟩)
    let u' : ZeroPlus S := ⟨u, hu_zp⟩
    have hBu : B ∈ ((u' + q : ZeroPlus S) : Ultrafilter S) := hBL (u' + q) (hL.add_mem u' hqL)
    rw [coe_add_zeroPlus, Ultrafilter.mem_add_iff_leftAddPreimageSet] at hBu
    have hDu : D ∈ u := hu (Set.mem_insert D _)
    have hDc : Dᶜ ∈ u := by
      convert hBu using 2
      ext x
      simp [D]
    exact Ultrafilter.compl_notMem_iff.mpr hDu hDc
  obtain ⟨ε, hε, hε_mem⟩ := hex
  rw [isThickNearZero_iff]
  refine ⟨ε, hε, fun E hE η hη ↦ ?_⟩
  have hE_mem : (⋂ x ∈ E, Set.leftAddPreimageSet x B) ∈ (q : Ultrafilter S) :=
    (Filter.biInter_finset_mem E).mpr fun x hxE ↦ hε_mem x (hE x hxE)
  have hη_mem : {y : S | (y : ℝ) < η} ∈ (q : Ultrafilter S) := q.2 η hη
  obtain ⟨y, hy⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hE_mem hη_mem)
  rw [Set.mem_inter_iff, Set.mem_iInter₂, Set.mem_ofPred_eq] at hy
  exact ⟨y, hy.2, fun x hxE ↦ Set.mem_leftAddPreimageSet_iff.mp (hy.1 x hxE)⟩

/-- Forward minimal-kernel characterization of piecewise syndeticity near zero: if `A` belongs to
some ultrafilter in `K(0^+(S))`, then `A` is piecewise syndetic near zero. -/
theorem exists_mem_minimalIdeal_zeroPlus_imp_isPiecewiseSyndeticNearZero
    {S : DensePosAddSubsemigroup} {A : Set S}
    (h : ∃ p ∈ AddSemigroup.minimalIdeal (ZeroPlus S), A ∈ (p : Ultrafilter S)) :
    IsPiecewiseSyndeticNearZero S A := by
  classical
  obtain ⟨p, hpK, hpA⟩ := h
  obtain ⟨L, hL, hpL⟩ := AddSemigroup.mem_minimalIdeal_iff.mp hpK
  have hL_comp : IsCompact L := isCompact_of_isMinimalLeftIdeal_zeroPlus hL
  rw [isPiecewiseSyndeticNearZero_iff]
  intro δ hδ
  let U : {t : S // (t : ℝ) < δ} → Set (ZeroPlus S) := fun t ↦
    {q : ZeroPlus S | Set.leftAddPreimageSet t.1 A ∈ (q : Ultrafilter S)}
  have hU_open : ∀ t, IsOpen (U t) := fun t ↦
    (ultrafilter_isOpen_basic (Set.leftAddPreimageSet t.1 A)).preimage continuous_subtype_val
  have hcov : L ⊆ ⋃ t : {t : S // (t : ℝ) < δ}, U t := by
    intro q hqL
    have hp_rng : p ∈ Set.range (fun r : ZeroPlus S ↦ r + q) := by
      rw [range_add_right_eq_of_isMinimalLeftIdeal_zeroPlus hL hqL]
      exact hpL
    obtain ⟨r, hr⟩ := hp_rng
    dsimp only at hr
    have hArq : A ∈ ((r + q : ZeroPlus S) : Ultrafilter S) := by
      rw [hr]
      exact hpA
    rw [coe_add_zeroPlus, Ultrafilter.mem_add_iff_leftAddPreimageSet] at hArq
    obtain ⟨t, ht⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hArq (r.2 δ hδ))
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht.2⟩, ht.1⟩
  obtain ⟨F₀, hF₀⟩ := hL_comp.elim_finite_subcover U hU_open hcov
  let F : Finset S := F₀.image Subtype.val
  have hF_ne : F.Nonempty := by
    obtain ⟨t, htF₀, _⟩ := Set.mem_iUnion₂.mp (hF₀ hpL)
    exact ⟨t.1, Finset.mem_image_of_mem _ htF₀⟩
  have hF_lt : ∀ t ∈ F, (t : ℝ) < δ := by
    intro t htF
    rcases Finset.mem_image.mp htF with ⟨t', _, rfl⟩
    exact t'.2
  have hB_mem : ∀ q ∈ L, (⋃ t ∈ F, Set.leftAddPreimageSet t A) ∈ (q : Ultrafilter S) := by
    intro q hqL
    obtain ⟨t, htF₀, htq⟩ := Set.mem_iUnion₂.mp (hF₀ hqL)
    refine Filter.mem_of_superset htq ?_
    exact Set.subset_biUnion_of_mem (u := fun x ↦ Set.leftAddPreimageSet x A)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val htF₀))
  exact ⟨F, hF_ne, hF_lt, isThickNearZero_of_mem_isMinimalLeftIdeal_zeroPlus hL hB_mem⟩

/-- Every central set near zero is piecewise syndetic near zero. -/
theorem IsCentralNearZero.isPiecewiseSyndeticNearZero {S : DensePosAddSubsemigroup} {A : Set S}
    (hA : IsCentralNearZero S A) : IsPiecewiseSyndeticNearZero S A := by
  obtain ⟨p, hpK, _, hpA⟩ := (isCentralNearZero_iff_mem_minimalIdeal_idempotent S A).mp hA
  exact exists_mem_minimalIdeal_zeroPlus_imp_isPiecewiseSyndeticNearZero ⟨p, hpK, hpA⟩

/-- Every thick set near zero is piecewise syndetic near zero. -/
theorem IsThickNearZero.isPiecewiseSyndeticNearZero {S : DensePosAddSubsemigroup} {A : Set S}
    (hA : IsThickNearZero S A) : IsPiecewiseSyndeticNearZero S A := by
  classical
  rw [isThickNearZero_iff] at hA
  rw [isPiecewiseSyndeticNearZero_iff]
  obtain ⟨ε, hε, hthick⟩ := hA
  intro δ hδ
  obtain ⟨t₀, ht₀⟩ := S.exists_lt (lt_min hδ (half_pos hε))
  have ht₀_δ : (t₀ : ℝ) < δ := lt_of_lt_of_le ht₀ (min_le_left _ _)
  have ht₀_ε : (t₀ : ℝ) < ε / 2 := lt_of_lt_of_le ht₀ (min_le_right _ _)
  simp only [isThickNearZero_iff]
  refine ⟨{t₀}, Finset.singleton_nonempty t₀, fun t ht ↦ ?_,
    ε / 2, half_pos hε, fun E hE η hη ↦ ?_⟩
  · rw [Finset.mem_singleton] at ht
    subst ht
    exact ht₀_δ
  · obtain ⟨y, hyη, hyA⟩ := hthick (E.image (fun x ↦ t₀ + x)) (fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨x, hxE, rfl⟩
      rw [DensePosAddSubsemigroup.coe_add]
      linarith [hE x hxE]) η hη
    refine ⟨y, hyη, fun x hxE ↦ ?_⟩
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_leftAddPreimageSet_iff]
    rw [← add_assoc]
    exact hyA (t₀ + x) (Finset.mem_image_of_mem _ hxE)

private lemma exists_isMinimalLeftIdeal_subset_thick_zeroPlus {S : DensePosAddSubsemigroup}
    {C : Set S} (hC : IsThickNearZero S C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Set (ZeroPlus S), AddSemigroup.IsMinimalLeftIdeal (ZeroPlus S) L ∧
      ∀ q ∈ L, ∀ x : S, (x : ℝ) < ε → Set.leftAddPreimageSet x C ∈ (q : Ultrafilter S) := by
  rw [isThickNearZero_iff] at hC
  obtain ⟨ε, hε, hthick⟩ := hC
  let M : Set (ZeroPlus S) :=
    {q : ZeroPlus S | ∀ x : S, (x : ℝ) < ε → Set.leftAddPreimageSet x C ∈ (q : Ultrafilter S)}
  have hM_ne : M.Nonempty := by
    let ℱ : Set (Set S) :=
      (Set.range fun x : {x : S // (x : ℝ) < ε} ↦ Set.leftAddPreimageSet x.1 C) ∪
        (Set.range fun η : {η : ℝ // 0 < η} ↦ {y : S | (y : ℝ) < η.1})
    have hfip : ∀ T : Finset (Set S), (T : Set (Set S)) ⊆ ℱ →
        (⋂₀ (T : Set (Set S))).Nonempty := by
      intro T hT
      classical
      let E : Finset S := T.biUnion fun D ↦
        if hD : D ∈ Set.range fun x : {x : S // (x : ℝ) < ε} ↦ Set.leftAddPreimageSet x.1 C then
          {(Classical.choose hD).1}
        else ∅
      have hE : ∀ x ∈ E, (x : ℝ) < ε := by
        intro x hxE
        rcases Finset.mem_biUnion.mp hxE with ⟨D, _, hxD⟩
        dsimp only at hxD
        split_ifs at hxD with hD
        · rw [Finset.mem_singleton] at hxD
          subst hxD
          exact (Classical.choose hD).2
        · simp at hxD
      let Tη : Finset (Set S) := T.filter fun D ↦
        D ∈ Set.range fun η : {η : ℝ // 0 < η} ↦ {y : S | (y : ℝ) < η.1}
      let pickη : Set S → {η : ℝ // 0 < η} := fun D ↦
        if hD : D ∈ Set.range fun η : {η : ℝ // 0 < η} ↦ {y : S | (y : ℝ) < η.1} then
          Classical.choose hD
        else ⟨1, zero_lt_one⟩
      let η₀ : ℝ := if hne : Tη.Nonempty then Tη.inf' hne fun D ↦ (pickη D).1 else 1
      have hη₀ : 0 < η₀ := by
        dsimp only [η₀]
        split_ifs with hne
        · exact (Finset.lt_inf'_iff hne).mpr fun D _ ↦ (pickη D).2
        · exact zero_lt_one
      obtain ⟨y, hyη₀, hyE⟩ := hthick E hE η₀ hη₀
      refine ⟨y, Set.mem_sInter.mpr fun D hDT ↦ ?_⟩
      rcases hT hDT with hDx | hDη
      · have hxE : (Classical.choose hDx).1 ∈ E := by
          refine Finset.mem_biUnion.mpr ⟨D, hDT, ?_⟩
          dsimp only
          split_ifs
          exact Finset.mem_singleton_self _
        have hEq : Set.leftAddPreimageSet (Classical.choose hDx).1 C = D :=
          Classical.choose_spec hDx
        rw [← hEq, Set.mem_leftAddPreimageSet_iff]
        exact hyE _ hxE
      · have hDTη : D ∈ Tη := Finset.mem_filter.mpr ⟨hDT, hDη⟩
        have hne : Tη.Nonempty := ⟨D, hDTη⟩
        have hEq : {z : S | (z : ℝ) < (pickη D).1} = D := by
          dsimp only [pickη]
          split_ifs
          exact Classical.choose_spec hDη
        rw [← hEq, Set.mem_ofPred_eq]
        have hle : η₀ ≤ (pickη D).1 := by
          dsimp only [η₀]
          split_ifs
          exact Finset.inf'_le (fun A ↦ (pickη A).1) hDTη
        exact lt_of_lt_of_le hyη₀ hle
    obtain ⟨q, hq⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ℱ hfip
    have hq_zp : q ∈ zeroPlus S := fun η hη ↦ hq (Set.mem_union_right _ ⟨⟨η, hη⟩, rfl⟩)
    exact ⟨⟨q, hq_zp⟩, fun x hx ↦ hq (Set.mem_union_left _ ⟨⟨x, hx⟩, rfl⟩)⟩
  have hM_ideal : AddSemigroup.IsLeftIdeal (ZeroPlus S) M := by
    refine ⟨hM_ne, fun r q hqM x hx ↦ ?_⟩
    rw [coe_add_zeroPlus, Ultrafilter.mem_add_iff_leftAddPreimageSet]
    have hpos : 0 < ε - (x : ℝ) := sub_pos.mpr hx
    refine Filter.mem_of_superset (r.2 (ε - (x : ℝ)) hpos) fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq] at hz
    have hxz : ((x + z : S) : ℝ) < ε := by
      rw [DensePosAddSubsemigroup.coe_add]
      linarith
    simpa [Set.leftAddPreimageSet, add_assoc] using hqM (x + z) hxz
  obtain ⟨L, hLM, hL⟩ := AddSemigroup.exists_isMinimalLeftIdeal_subset hM_ideal
  exact ⟨ε, hε, L, hL, fun q hqL x hx ↦ hLM hqL x hx⟩

/-- Converse for syndetic-thick intersections (Bayatmanesh--Akbari Tootkaboni 2016,
Theorem 2.4): if `B` is syndetic near zero and `C` is thick near zero, then `B ∩ C` belongs to an
ultrafilter in `K(0^+(S))`. -/
theorem IsSyndeticNearZero.inter_isThickNearZero_mem_minimalIdeal_zeroPlus
    {S : DensePosAddSubsemigroup} {B C : Set S}
    (hB : IsSyndeticNearZero S B) (hC : IsThickNearZero S C) :
    ∃ p ∈ AddSemigroup.minimalIdeal (ZeroPlus S), B ∩ C ∈ (p : Ultrafilter S) := by
  classical
  rw [isSyndeticNearZero_iff] at hB
  obtain ⟨ε, hε, L, hL, hCL⟩ := exists_isMinimalLeftIdeal_subset_thick_zeroPlus hC
  obtain ⟨q, hqL⟩ := hL.nonempty
  let D : Set S := {t : S | Set.leftAddPreimageSet t (B ∩ C) ∈ (q : Ultrafilter S)}
  have hD_near : ∀ η : ℝ, 0 < η → ∃ t : S, (t : ℝ) < η ∧ t ∈ D := by
    intro η hη
    have hmin : 0 < min ε η := lt_min hε hη
    obtain ⟨F, hF, δ, hδ, hcov⟩ := hB (min ε η) hmin
    have hsub : {y : S | (y : ℝ) < δ} ⊆ ⋃ t ∈ F, Set.leftAddPreimageSet t B := by
      intro y hy
      rw [Set.mem_ofPred_eq] at hy
      obtain ⟨t, htF, hty⟩ := hcov y hy
      exact Set.mem_biUnion htF hty
    have hunion : (⋃ t ∈ F, Set.leftAddPreimageSet t B) ∈ (q : Ultrafilter S) :=
      Filter.mem_of_superset (q.2 δ hδ) hsub
    obtain ⟨t₀, ht₀F, ht₀B⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff F.finite_toSet).mp hunion
    have ht₀_min : (t₀ : ℝ) < min ε η := hF t₀ ht₀F
    have ht₀_ε : (t₀ : ℝ) < ε := lt_of_lt_of_le ht₀_min (min_le_left _ _)
    have ht₀_η : (t₀ : ℝ) < η := lt_of_lt_of_le ht₀_min (min_le_right _ _)
    have ht₀C : Set.leftAddPreimageSet t₀ C ∈ (q : Ultrafilter S) := hCL q hqL t₀ ht₀_ε
    have ht₀BC : Set.leftAddPreimageSet t₀ (B ∩ C) ∈ (q : Ultrafilter S) :=
      Filter.inter_mem ht₀B ht₀C
    exact ⟨t₀, ht₀_η, ht₀BC⟩
  let ℱ : Set (Set S) :=
    insert D (Set.range fun η : {η : ℝ // 0 < η} ↦ {t : S | (t : ℝ) < η.1})
  have hfip : ∀ T : Finset (Set S), (T : Set (Set S)) ⊆ ℱ →
      (⋂₀ (T : Set (Set S))).Nonempty := by
    intro T hT
    let T' : Finset (Set S) := T.erase D
    have hT'_sub : (T' : Set (Set S)) ⊆
        Set.range fun η : {η : ℝ // 0 < η} ↦ {t : S | (t : ℝ) < η.1} := by
      intro E hE
      have hET : E ∈ T := Finset.mem_of_mem_erase hE
      have hne : E ≠ D := (Finset.mem_erase.mp hE).1
      rcases Set.mem_insert_iff.mp (hT hET) with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    by_cases hT'ne : T'.Nonempty
    · let pick : Set S → {η : ℝ // 0 < η} := fun E ↦
        if hE : E ∈ Set.range fun η : {η : ℝ // 0 < η} ↦ {t : S | (t : ℝ) < η.1} then
          Classical.choose hE
        else ⟨1, zero_lt_one⟩
      let η₀ : ℝ := T'.inf' hT'ne fun E ↦ (pick E).1
      have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff hT'ne).mpr fun E _ ↦ (pick E).2
      obtain ⟨t, htη₀, htD⟩ := hD_near η₀ hη₀
      refine ⟨t, Set.mem_sInter.mpr fun E hET ↦ ?_⟩
      by_cases hED : E = D
      · subst hED
        exact htD
      · have hET' : E ∈ T' := Finset.mem_erase.mpr ⟨hED, hET⟩
        have hE_rng := hT'_sub hET'
        have hEq : {y : S | (y : ℝ) < (pick E).1} = E := by
          dsimp only [pick]
          split_ifs
          exact Classical.choose_spec hE_rng
        rw [← hEq]
        exact lt_of_lt_of_le htη₀ (Finset.inf'_le (fun A ↦ (pick A).1) hET')
    · obtain ⟨t, _, htD⟩ := hD_near 1 zero_lt_one
      refine ⟨t, Set.mem_sInter.mpr fun E hET ↦ ?_⟩
      by_cases hED : E = D
      · subst hED
        exact htD
      · exfalso
        exact hT'ne ⟨E, Finset.mem_erase.mpr ⟨hED, hET⟩⟩
  obtain ⟨u, hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ℱ hfip
  have hu_zp : u ∈ zeroPlus S := fun η hη ↦ hu (Set.mem_insert_of_mem D ⟨⟨η, hη⟩, rfl⟩)
  let u' : ZeroPlus S := ⟨u, hu_zp⟩
  refine ⟨u' + q, hL.subset_minimalIdeal (hL.add_mem u' hqL), ?_⟩
  rw [coe_add_zeroPlus, Ultrafilter.mem_add_iff_leftAddPreimageSet]
  exact hu (Set.mem_insert D _)

end NearZeroLargeness

end Papers.arxiv_2207_01247
