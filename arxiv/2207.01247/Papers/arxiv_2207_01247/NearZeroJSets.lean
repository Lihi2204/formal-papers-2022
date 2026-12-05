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
public import Papers.arxiv_2207_01247.NearZeroStoneCech

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Semigroup

/-!
# Near-Zero `J`-Sets, `J_0(S)`, and Minimal-Kernel Inclusions

This module formalizes the `J`-set near-zero and `J_0(S)` theory for `arXiv:2207.01247v3`
(*Some Generalized Central Sets Theorem Near Zero Along Phulara's Way*, Jyotirmoy Poddar and
Sujan Pal), using the convergent (`lim = 0`) definitions in `Papers.arxiv_2207_01247.Defs`
under standard Lean axioms:

- **Strong piecewise syndeticity converse (`IsPiecewiseSyndeticNearZeroStrong`,
  `IsThickNearZero.exists_mem_minimalIdeal_zeroPlus`)**: sets containing the intersection of a
  syndetic set near zero and a thick set near zero belong to an ultrafilter in `K(0^+(S))`.
- **Lemma 3.1 (`isJSetNearZero_iff_forall_min_gt`, `main.tex` lines 322–329)**: shifting indices
  yields `min H > m` in `IsJSetNearZero` (`Definition 2.4(3)–(4)`, `main.tex` lines 305–311).
- **Minimal-kernel inclusions into `J_0(S)` (`Definition 2.4(5)`, `main.tex` line 312)**:
  `IsCentralNearZero.isJSetNearZero`, `IsPiecewiseSyndeticNearZero.isJSetNearZero`,
  `minimalIdeal_zeroPlus_subset_jZeroSetUltrafilters`,
  `IsMinimalIdempotentElem.mem_jZeroSetUltrafilters`, and
  `exists_isIdempotentElem_mem_jZeroSetUltrafilters`.
- **Non-vacuity benchmarks (`concrete_nearZero_benchmarks`)**: witnesses on
  `DensePosAddSubsemigroup.posRealSubsemigroup` and
  `DensePosAddSubsemigroup.posRatSubsemigroup`.
-/

public section

namespace Papers.arxiv_2207_01247

open Filter Set Topology

/-! ### 1. Strong Piecewise Syndeticity Converse and `J`-Sets Near Zero -/

section FullLargenessAndJSets

open scoped PaperLib.UltrafilterSemigroup

/-- Every thick set near zero belongs to some ultrafilter in the minimal kernel `K(0^+(S))`. -/
theorem IsThickNearZero.exists_mem_minimalIdeal_zeroPlus {S : DensePosAddSubsemigroup}
    {C : Set S} (hC : IsThickNearZero S C) :
    ∃ p ∈ AddSemigroup.minimalIdeal (ZeroPlus S), C ∈ (p : Ultrafilter S) := by
  have hsynd : IsSyndeticNearZero S Set.univ := isSyndeticNearZero_iff.mpr fun ε hε ↦
    let ⟨t, ht⟩ := S.exists_lt hε
    ⟨{t}, fun x hx ↦ by rw [Finset.mem_singleton] at hx; subst hx; exact ht,
      1, zero_lt_one, fun y _ ↦ ⟨t, Finset.mem_singleton_self t, Set.mem_univ _⟩⟩
  simpa using hsynd.inter_isThickNearZero_mem_minimalIdeal_zeroPlus hC

/-- Strong piecewise syndeticity near zero (Bayatmanesh--Akbari Tootkaboni 2016, Definition 2.1):
`A ⊆ S` contains the intersection `B ∩ C` of a syndetic set near zero `B` and a thick set near
zero `C`. -/
def IsPiecewiseSyndeticNearZeroStrong (S : DensePosAddSubsemigroup) (A : Set S) : Prop :=
  ∃ B C : Set S, IsSyndeticNearZero S B ∧ IsThickNearZero S C ∧ B ∩ C ⊆ A

theorem isPiecewiseSyndeticNearZeroStrong_def (S : DensePosAddSubsemigroup) (A : Set S) :
    IsPiecewiseSyndeticNearZeroStrong S A =
      (∃ B C : Set S, IsSyndeticNearZero S B ∧ IsThickNearZero S C ∧ B ∩ C ⊆ A) := by rfl

@[simp, grind =]
theorem isPiecewiseSyndeticNearZeroStrong_iff {S : DensePosAddSubsemigroup} {A : Set S} :
    IsPiecewiseSyndeticNearZeroStrong S A ↔
      ∃ B C : Set S, IsSyndeticNearZero S B ∧ IsThickNearZero S C ∧ B ∩ C ⊆ A := by rfl

/-- Converse for strong piecewise syndeticity (Bayatmanesh--Akbari Tootkaboni 2016,
Theorem 2.4): if `A ⊆ S` contains the intersection of a syndetic set near zero and a thick set
near zero, then `A` belongs to some ultrafilter in `K(0^+(S))`. -/
theorem IsPiecewiseSyndeticNearZeroStrong.exists_mem_minimalIdeal_zeroPlus
    {S : DensePosAddSubsemigroup} {A : Set S} (hA : IsPiecewiseSyndeticNearZeroStrong S A) :
    ∃ p ∈ AddSemigroup.minimalIdeal (ZeroPlus S), A ∈ (p : Ultrafilter S) := by
  rw [isPiecewiseSyndeticNearZeroStrong_iff] at hA
  obtain ⟨B, C, hB, hC, hBC⟩ := hA
  obtain ⟨p, hpK, hpBC⟩ := hB.inter_isThickNearZero_mem_minimalIdeal_zeroPlus hC
  exact ⟨p, hpK, Filter.mem_of_superset hpBC hBC⟩

/-- **Lemma 3.1** (`main.tex` lines 322–329): shifting indices in a `J`-set near zero gives
`min H > m` (`∀ t ∈ H, m < t`). -/
theorem isJSetNearZero_iff_forall_min_gt (S : DensePosAddSubsemigroup) (A : Set S) :
    IsJSetNearZero S A ↔
      ∀ F : Finset (ℕ → S), (∀ f ∈ F, IsNearZeroSeq S f) →
        ∀ δ : ℝ, 0 < δ → ∀ m : ℕ,
          ∃ a : S, (a : ℝ) < δ ∧ ∃ (H : Finset ℕ) (hH : H.Nonempty),
            (∀ t ∈ H, m < t) ∧
              ∀ f ∈ F, a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH f ∈ A := by
  classical
  rw [isJSetNearZero_iff]
  refine ⟨fun hJ F hF δ hδ m ↦ ?_, fun hall F hF δ hδ ↦ ?_⟩
  · let shift : (ℕ → S) → (ℕ → S) := fun f n ↦ f (n + (m + 1))
    obtain ⟨a, haδ, H', hH', hmem'⟩ := hJ (F.image shift) (fun g hg ↦ by
      rcases Finset.mem_image.mp hg with ⟨f, hfF, rfl⟩
      rw [isNearZeroSeq_iff]
      exact (isNearZeroSeq_iff.mp (hF f hfF)).comp (Filter.tendsto_add_atTop_nat (m + 1))) δ hδ
    let H : Finset ℕ := H'.image (fun t ↦ t + (m + 1))
    refine ⟨a, haδ, H, hH'.image _, fun t ht ↦ ?_, fun f hfF ↦ ?_⟩
    · rcases Finset.mem_image.mp ht with ⟨s, _, rfl⟩; omega
    · have hf' := hmem' (shift f) (Finset.mem_image_of_mem shift hfF)
      have heq : DensePosAddSubsemigroup.nonemptyFinsetSum H (hH'.image _) f =
          DensePosAddSubsemigroup.nonemptyFinsetSum H' hH' (shift f) := by
        apply Subtype.ext
        simp only [DensePosAddSubsemigroup.coe_nonemptyFinsetSum, H, shift]
        exact Finset.sum_image fun x _ y _ hxy ↦ Nat.add_right_cancel hxy
      rwa [heq]
  · obtain ⟨a, haδ, H, hH, _, hmem⟩ := hall F hF δ hδ 0
    exact ⟨a, haδ, H, hH, hmem⟩

private lemma range_add_eq_of_mem_minimalLeftIdeal {S : DensePosAddSubsemigroup}
    {L : Set (ZeroPlus S)} (hL : AddSemigroup.IsMinimalLeftIdeal (ZeroPlus S) L)
    {x : ZeroPlus S} (hxL : x ∈ L) :
    Set.range (fun r : ZeroPlus S ↦ r + x) = L :=
  hL.eq_of_subset (by rintro _ ⟨r, rfl⟩; exact hL.add_mem r hxL)
    ⟨⟨x + x, x, rfl⟩, fun s _ ⟨r, hr⟩ ↦ ⟨s + r, by dsimp only at hr ⊢; rw [← hr, add_assoc]⟩⟩

private lemma isOpen_pi_ball {S : DensePosAddSubsemigroup} {ι : Type*} [Finite ι] (r : ℝ) :
    IsOpen {u : ι → Ultrafilter S | ∀ i : ι, {x : S | (x : ℝ) < r} ∈ u i} := by
  have heq : {u : ι → Ultrafilter S | ∀ i : ι, {x : S | (x : ℝ) < r} ∈ u i} =
      ⋂ i ∈ (Set.univ : Set ι), (fun u : ι → Ultrafilter S ↦ u i) ⁻¹'
        {w : Ultrafilter S | {x : S | (x : ℝ) < r} ∈ w} := by ext u; simp
  rw [heq]
  exact Set.finite_univ.isOpen_biInter fun i _ ↦
    (ultrafilter_isOpen_basic {x : S | (x : ℝ) < r}).preimage (continuous_apply i)

private lemma exists_pure_diag_mem_open {S : DensePosAddSubsemigroup} {ι : Type*}
    (r : ZeroPlus S) {W : Set (ι → Ultrafilter S)} (hW_open : IsOpen W)
    (hrW : (fun _ : ι ↦ (r : Ultrafilter S)) ∈ W) :
    ∃ b : S, (fun _ : ι ↦ (pure b : Ultrafilter S)) ∈ W := by
  rw [isOpen_pi_iff] at hW_open
  obtain ⟨J, T, hT, hsubW⟩ := hW_open (fun _ ↦ (r : Ultrafilter S)) hrW
  obtain ⟨y, hyT, b, rfl⟩ := denseRange_pure.inter_open_nonempty (⋂ j ∈ J, T j)
    (J.finite_toSet.isOpen_biInter fun j hj ↦ (hT j hj).1)
    ⟨(r : Ultrafilter S), Set.mem_iInter₂.mpr fun j hj ↦ (hT j hj).2⟩
  exact ⟨b, hsubW (Set.mem_pi.mpr fun j hj ↦ Set.mem_iInter₂.mp hyT j hj)⟩

private def finTupleNearZeroSet {S : DensePosAddSubsemigroup} (ι : Type*)
    (seq : ι → ℕ → S) (M : ℕ) (η : ℝ) : Set (ι → Ultrafilter S) :=
  {q | ∃ (a : S) (_ : (a : ℝ) < η) (H : Finset ℕ) (hH : H.Nonempty),
    (∀ t ∈ H, M < t) ∧
      ∀ i : ι, q i = pure (a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i))}

private def finTupleClosureSet {S : DensePosAddSubsemigroup} (ι : Type*)
    (seq : ι → ℕ → S) : Set (ι → ZeroPlus S) :=
  {q | ∀ (M : ℕ) (η : ℝ), 0 < η →
    (fun i : ι ↦ (q i : Ultrafilter S)) ∈ closure (finTupleNearZeroSet ι seq M η)}

private lemma finTupleClosureSet_nonempty {S : DensePosAddSubsemigroup} {ι : Type*} [Finite ι]
    (seq : ι → ℕ → S) (hseq : ∀ i : ι, IsNearZeroSeq S (seq i)) :
    (finTupleClosureSet ι seq).Nonempty := by
  classical
  let δm : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδm : ∀ m : ℕ, 0 < δm m := fun m ↦ by dsimp [δm]; positivity
  have hδm_le : ∀ {m n : ℕ}, n ≤ m → δm m ≤ δm n := fun h ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  let witness : ℕ → S × ℕ := fun m ↦
    let t_m : ℕ :=
      (Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun i : ι ↦
        (tendsto_order.mp (isNearZeroSeq_iff.mp (hseq i))).2
          (δm m / 2) (half_pos (hδm m)))).choose + m + 1
    ⟨Classical.choose (S.exists_lt (half_pos (hδm m))), t_m⟩
  have hw_a : ∀ m : ℕ, ((witness m).1 : ℝ) < δm m / 2 := fun m ↦
    Classical.choose_spec (S.exists_lt (half_pos (hδm m)))
  have hw_val : ∀ (m : ℕ) (i : ι), ((seq i (witness m).2 : S) : ℝ) < δm m / 2 := fun m i ↦
    (Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun j : ι ↦
      (tendsto_order.mp (isNearZeroSeq_iff.mp (hseq j))).2
        (δm m / 2) (half_pos (hδm m)))).choose_spec _ (by dsimp [witness]; omega) i
  let qSeq : ℕ → ι → Ultrafilter S := fun m i ↦
    pure ((witness m).1 + DensePosAddSubsemigroup.nonemptyFinsetSum
      {(witness m).2} (Finset.singleton_nonempty (witness m).2) (seq i))
  let K : ℕ → Set (ι → Ultrafilter S) := fun n ↦ closure {q | ∃ m ≥ n, q = qSeq m}
  obtain ⟨u₀, hu₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun i ↦ closure_mono fun q ⟨k, hk, hq⟩ ↦ ⟨k, Nat.le_trans (Nat.le_succ i) hk, hq⟩)
    (fun n ↦ ⟨qSeq n, subset_closure ⟨n, le_rfl, rfl⟩⟩)
    isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
  have hu₀_zp : ∀ i : ι, u₀ i ∈ zeroPlus S := fun i ε hε ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hsub : {q : ι → Ultrafilter S | ∃ m ≥ n, q = qSeq m} ⊆
        (fun p : ι → Ultrafilter S ↦ p i) ⁻¹' {u : Ultrafilter S | {x : S | (x : ℝ) < ε} ∈ u} := by
      rintro q ⟨m, hm, rfl⟩
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Ultrafilter.mem_pure, Set.mem_ofPred_eq,
        DensePosAddSubsemigroup.coe_add, DensePosAddSubsemigroup.nonemptyFinsetSum_singleton]
      linarith [hw_a m, hw_val m i, hδm_le hm]
    exact (((ultrafilter_isClosed_basic {x : S | (x : ℝ) < ε}).preimage
      (continuous_apply i)).closure_subset_iff.mpr hsub) (Set.mem_iInter.mp hu₀ n)
  refine ⟨fun i ↦ ⟨u₀ i, hu₀_zp i⟩, fun M η hη ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  have hsub : {q : ι → Ultrafilter S | ∃ m ≥ max n M, q = qSeq m} ⊆
      finTupleNearZeroSet ι seq M η := by
    rintro q ⟨m, hm, rfl⟩
    refine ⟨(witness m).1, by linarith [hw_a m, hδm m, hδm_le (le_trans (le_max_left n M) hm)],
      {(witness m).2}, Finset.singleton_nonempty (witness m).2, fun t ht ↦ ?_, fun _ ↦ rfl⟩
    rw [Finset.mem_singleton] at ht; subst ht
    have hgt : m < (witness m).2 := by dsimp [witness]; omega
    exact lt_of_le_of_lt (le_trans (le_max_right n M) hm) hgt
  exact closure_mono hsub (Set.mem_iInter.mp hu₀ (max n M))

private lemma finTupleClosureSet_isClosed {S : DensePosAddSubsemigroup} {ι : Type*}
    (seq : ι → ℕ → S) : IsClosed (finTupleClosureSet ι seq) := by
  have heq : finTupleClosureSet ι seq = ⋂ (pidx : ℕ × {η : ℝ // 0 < η}),
      (fun q : ι → ZeroPlus S ↦ fun i : ι ↦ (q i : Ultrafilter S)) ⁻¹'
        closure (finTupleNearZeroSet ι seq pidx.1 pidx.2.1) := by ext q; simp [finTupleClosureSet]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_closure.preimage
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))

private lemma finTupleClosureSet_add {S : DensePosAddSubsemigroup} {ι : Type*} [Finite ι]
    (seq : ι → ℕ → S) {q₁ q₂ : ι → ZeroPlus S}
    (hq₁ : q₁ ∈ finTupleClosureSet ι seq) (hq₂ : q₂ ∈ finTupleClosureSet ι seq) :
    q₁ + q₂ ∈ finTupleClosureSet ι seq := by
  classical
  intro M η hη
  rw [mem_closure_iff]
  intro U hU_open hU_mem
  let V : Set (ι → Ultrafilter S) :=
    {u | (fun i : ι ↦ u i + (q₂ i : Ultrafilter S)) ∈ U} ∩
      {u | ∀ i : ι, {x : S | (x : ℝ) < η / 2} ∈ u i}
  have hV_open : IsOpen V :=
    (hU_open.preimage (continuous_pi fun i ↦
      (Ultrafilter.continuous_add_left (q₂ i : Ultrafilter S)).comp
        (continuous_apply i))).inter (isOpen_pi_ball (η / 2))
  obtain ⟨_, hqV, b, hb_lt, H₁, hH₁, hH₁_gt, hq₁_eq⟩ :=
    mem_closure_iff.mp (hq₁ M (η / 2) (half_pos hη)) V hV_open
      ⟨hU_mem, fun i ↦ (q₁ i).2 (η / 2) (half_pos hη)⟩
  rw [← funext fun i ↦ (hq₁_eq i).symm] at hqV
  let W : Set (ι → Ultrafilter S) :=
    {w | (fun i : ι ↦ (pure (b + DensePosAddSubsemigroup.nonemptyFinsetSum H₁ hH₁ (seq i)) :
      Ultrafilter S) + w i) ∈ U}
  have hW_open : IsOpen W := hU_open.preimage (continuous_pi fun i ↦
    (Ultrafilter.continuous_pure_add _).comp (continuous_apply i))
  obtain ⟨_, hqW, a, ha_lt, H₂, hH₂, hH₂_gt, hq₂_eq⟩ :=
    mem_closure_iff.mp (hq₂ (H₁.max' hH₁) (η / 2) (half_pos hη)) W hW_open hqV.1
  rw [← funext fun i ↦ (hq₂_eq i).symm] at hqW
  have hdisj : Disjoint H₁ H₂ := Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦
    not_lt_of_ge (Finset.le_max' H₁ t ht₁) (hH₂_gt t ht₂)
  refine ⟨fun i : ι ↦ pure ((b + a) + DensePosAddSubsemigroup.nonemptyFinsetSum
    (H₁ ∪ H₂) (hH₁.mono Finset.subset_union_left) (seq i)), ?_,
    ⟨b + a, ?_, H₁ ∪ H₂, hH₁.mono Finset.subset_union_left, fun t ht ↦ ?_, fun _ ↦ rfl⟩⟩
  · have heq_fn :
        (fun i : ι ↦ pure ((b + a) + DensePosAddSubsemigroup.nonemptyFinsetSum
          (H₁ ∪ H₂) (hH₁.mono Finset.subset_union_left) (seq i))) =
        (fun i : ι ↦ (pure (b + DensePosAddSubsemigroup.nonemptyFinsetSum H₁ hH₁ (seq i)) :
          Ultrafilter S) +
            pure (a + DensePosAddSubsemigroup.nonemptyFinsetSum H₂ hH₂ (seq i))) := by
      funext i; rw [Ultrafilter.pure_add_pure]; congr 1; apply Subtype.ext
      simp only [DensePosAddSubsemigroup.coe_add, DensePosAddSubsemigroup.coe_nonemptyFinsetSum]
      rw [Finset.sum_union hdisj]; ring
    rwa [heq_fn]
  · rw [DensePosAddSubsemigroup.coe_add]; linarith
  · exact (Finset.mem_union.mp ht).elim (hH₁_gt t)
      fun ht₂ ↦ lt_trans (hH₁_gt _ (Finset.max'_mem H₁ hH₁)) (hH₂_gt t ht₂)

private lemma finTupleClosureSet_diag_left {S : DensePosAddSubsemigroup} {ι : Type*} [Nonempty ι]
    [Finite ι] (seq : ι → ℕ → S) (r : ZeroPlus S) {q : ι → ZeroPlus S}
    (hq : q ∈ finTupleClosureSet ι seq) :
    (fun _ : ι ↦ r) + q ∈ finTupleClosureSet ι seq := by
  intro M η hη
  rw [mem_closure_iff]
  intro U hU_open hU_mem
  let V : Set (ι → Ultrafilter S) :=
    {u | (fun i : ι ↦ u i + (q i : Ultrafilter S)) ∈ U} ∩
      {u | ∀ i : ι, {x : S | (x : ℝ) < η / 2} ∈ u i}
  have hV_open : IsOpen V :=
    (hU_open.preimage (continuous_pi fun i ↦
      (Ultrafilter.continuous_add_left (q i : Ultrafilter S)).comp
        (continuous_apply i))).inter (isOpen_pi_ball (η / 2))
  obtain ⟨b, hbV⟩ := exists_pure_diag_mem_open r hV_open ⟨hU_mem, fun _ ↦ r.2 (η / 2) (half_pos hη)⟩
  have hb_lt : (b : ℝ) < η / 2 := by simpa using hbV.2 (Classical.arbitrary ι)
  let W : Set (ι → Ultrafilter S) := {w | (fun i : ι ↦ (pure b : Ultrafilter S) + w i) ∈ U}
  have hW_open : IsOpen W := hU_open.preimage (continuous_pi fun i ↦
    (Ultrafilter.continuous_pure_add b).comp (continuous_apply i))
  obtain ⟨_, hW_hit, a, ha_lt, H, hH, hH_gt, hq_eq⟩ :=
    mem_closure_iff.mp (hq M (η / 2) (half_pos hη)) W hW_open hbV.1
  rw [← funext fun i ↦ (hq_eq i).symm] at hW_hit
  refine ⟨fun i : ι ↦ pure ((b + a) + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i)),
    ?_, ⟨b + a, ?_, H, hH, hH_gt, fun _ ↦ rfl⟩⟩
  · have heq_fn :
        (fun i : ι ↦ pure ((b + a) + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i))) =
        (fun i : ι ↦ (pure b : Ultrafilter S) +
          pure (a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i))) := by
      funext i; rw [Ultrafilter.pure_add_pure, add_assoc]
    rwa [heq_fn]
  · rw [DensePosAddSubsemigroup.coe_add]; linarith

private lemma finTupleClosureSet_diag_right {S : DensePosAddSubsemigroup} {ι : Type*} [Nonempty ι]
    [Finite ι] (seq : ι → ℕ → S) {q : ι → ZeroPlus S} (r : ZeroPlus S)
    (hq : q ∈ finTupleClosureSet ι seq) :
    q + (fun _ : ι ↦ r) ∈ finTupleClosureSet ι seq := by
  intro M η hη
  rw [mem_closure_iff]
  intro U hU_open hU_mem
  let V : Set (ι → Ultrafilter S) := {u | (fun i : ι ↦ u i + (r : Ultrafilter S)) ∈ U}
  have hV_open : IsOpen V := hU_open.preimage (continuous_pi fun i ↦
    (Ultrafilter.continuous_add_left (r : Ultrafilter S)).comp (continuous_apply i))
  obtain ⟨_, hV_hit, a, ha_lt, H, hH, hH_gt, hq_eq⟩ :=
    mem_closure_iff.mp (hq M (η / 2) (half_pos hη)) V hV_open hU_mem
  rw [← funext fun i ↦ (hq_eq i).symm] at hV_hit
  let W : Set (ι → Ultrafilter S) :=
    {w | (fun i : ι ↦ (pure (a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i)) :
      Ultrafilter S) + w i) ∈ U} ∩ {w | ∀ i : ι, {x : S | (x : ℝ) < η / 2} ∈ w i}
  have hW_open : IsOpen W :=
    (hU_open.preimage (continuous_pi fun i ↦
      (Ultrafilter.continuous_pure_add _).comp (continuous_apply i))).inter
      (isOpen_pi_ball (η / 2))
  obtain ⟨b, hbW⟩ := exists_pure_diag_mem_open r hW_open ⟨hV_hit, fun _ ↦ r.2 (η / 2) (half_pos hη)⟩
  have hb_lt : (b : ℝ) < η / 2 := by simpa using hbW.2 (Classical.arbitrary ι)
  refine ⟨fun i : ι ↦ pure ((a + b) + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i)),
    ?_, ⟨a + b, ?_, H, hH, hH_gt, fun _ ↦ rfl⟩⟩
  · have heq_fn :
        (fun i : ι ↦ pure ((a + b) + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i))) =
        (fun i : ι ↦ (pure (a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH (seq i)) :
          Ultrafilter S) + pure b) := by
      funext i; rw [Ultrafilter.pure_add_pure]; congr 1; apply Subtype.ext
      simp only [DensePosAddSubsemigroup.coe_add]; ring
    rw [heq_fn]; exact hbW.1
  · rw [DensePosAddSubsemigroup.coe_add]; linarith

private lemma diag_mem_finTupleClosureSet {S : DensePosAddSubsemigroup} {ι : Type*} [Nonempty ι]
    [Finite ι] (seq : ι → ℕ → S) (hseq : ∀ i : ι, IsNearZeroSeq S (seq i))
    {p : ZeroPlus S} (hp_min : AddSemigroup.IsMinimalIdempotentElem p) :
    (fun _ : ι ↦ p) ∈ finTupleClosureSet ι seq := by
  let Lp : Set (ZeroPlus S) := Set.range (fun r : ZeroPlus S ↦ r + p)
  have hLp_ideal : AddSemigroup.IsLeftIdeal (ZeroPlus S) Lp :=
    ⟨⟨p + p, p, rfl⟩, fun s _ ⟨r, hr⟩ ↦ ⟨s + r, by dsimp only at hr ⊢; rw [← hr, add_assoc]⟩⟩
  have hLp_min : AddSemigroup.IsMinimalLeftIdeal (ZeroPlus S) Lp := by
    obtain ⟨L₀, hL₀, hpL₀⟩ := AddSemigroup.mem_minimalIdeal_iff.mp
      (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp_min).1
    have hEq := hL₀.eq_of_subset (by rintro _ ⟨r, rfl⟩; exact hL₀.add_mem r hpL₀) hLp_ideal
    rwa [hEq]
  let Kset : Set (ι → ZeroPlus S) := finTupleClosureSet ι seq ∩ Set.pi Set.univ fun _ : ι ↦ Lp
  have hKset_ne : Kset.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := finTupleClosureSet_nonempty seq hseq
    exact ⟨q₀ + (fun _ : ι ↦ p), finTupleClosureSet_diag_right seq p hq₀, fun i _ ↦ ⟨q₀ i, rfl⟩⟩
  have hKset_closed : IsClosed Kset :=
    (finTupleClosureSet_isClosed seq).inter (isClosed_set_pi fun _ _ ↦
      (isCompact_range (f := fun r : ZeroPlus S ↦ r + p)
        (((Ultrafilter.continuous_add_left p.1).comp
          continuous_subtype_val).subtype_mk _)).isClosed)
  let Ksub : AddSubsemigroup (ι → ZeroPlus S) :=
    { carrier := Kset
      add_mem' := fun {q₁ q₂} hq₁ hq₂ ↦ ⟨finTupleClosureSet_add seq hq₁.1 hq₂.1,
        fun i _ ↦ hLp_ideal.add_mem (q₁ i) (hq₂.2 i trivial)⟩ }
  have : Nonempty (Multiplicative Ksub) := hKset_ne.to_subtype
  have : CompactSpace (Multiplicative Ksub) := isCompact_iff_compactSpace.mp hKset_closed.isCompact
  have : T2Space (Multiplicative Ksub) := inferInstanceAs (T2Space Ksub)
  obtain ⟨w_mul, hw_mul⟩ := exists_idempotent_of_compact_t2_of_continuous_mul_left
    (M := Multiplicative Ksub) fun y ↦ by
      have hcont : Continuous (fun q : Ksub ↦
          (⟨q.1 + y.toAdd.1, Ksub.add_mem' q.2 y.toAdd.2⟩ : Ksub)) :=
        Continuous.subtype_mk (continuous_pi fun i : ι ↦ Continuous.subtype_mk
          ((Ultrafilter.continuous_add_left (y.toAdd.1 i).1).comp
            ((continuous_subtype_val.comp (continuous_apply i)).comp continuous_subtype_val)) _) _
      exact Homeomorph.ofAdd.continuous.comp (hcont.comp Homeomorph.ofAdd.symm.continuous)
  have hw_idem : w_mul.toAdd.1 + w_mul.toAdd.1 = w_mul.toAdd.1 :=
    congrArg (fun z : Multiplicative Ksub ↦ z.toAdd.1) hw_mul
  have heq_p : (fun _ : ι ↦ p) + w_mul.toAdd.1 = (fun _ : ι ↦ p) := by
    ext i : 1; dsimp only [Pi.add_apply]
    have hR_eq : Set.range (fun r : ZeroPlus S ↦ r + w_mul.toAdd.1 i) = Lp :=
      range_add_eq_of_mem_minimalLeftIdeal hLp_min (w_mul.toAdd.2.2 i trivial)
    have hp_Lp : p ∈ Lp := ⟨p, hp_min.add_self⟩
    obtain ⟨x, hx⟩ := hR_eq.symm ▸ hp_Lp
    dsimp only at hx
    have hwi_idem : w_mul.toAdd.1 i + w_mul.toAdd.1 i = w_mul.toAdd.1 i := congrFun hw_idem i
    calc p + w_mul.toAdd.1 i = (x + w_mul.toAdd.1 i) + w_mul.toAdd.1 i := by rw [hx]
      _ = x + (w_mul.toAdd.1 i + w_mul.toAdd.1 i) := add_assoc _ _ _
      _ = x + w_mul.toAdd.1 i := by rw [hwi_idem]
      _ = p := hx
  rw [← heq_p]
  exact finTupleClosureSet_diag_left seq p w_mul.toAdd.2.1

/-- Every central set near zero `A ⊆ S` is a `J`-set near zero (`Definition 2.4(1),(4)`;
Bayatmanesh--Akbari Tootkaboni 2016, Theorem 3.4). -/
theorem IsCentralNearZero.isJSetNearZero {S : DensePosAddSubsemigroup} {A : Set S}
    (hA : IsCentralNearZero S A) : IsJSetNearZero S A := by
  classical
  rw [isJSetNearZero_iff]
  intro F hF δ hδ
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · obtain ⟨a, haδ⟩ := S.exists_lt hδ
    exact ⟨a, haδ, {0}, Finset.singleton_nonempty 0, fun _ hf ↦ by simp at hf⟩
  rw [isCentralNearZero_iff] at hA
  obtain ⟨p, hp_min, hpA⟩ := hA
  let ι := ↥F
  have : Nonempty ι := hFne.to_subtype
  have : Finite ι := Set.Finite.to_subtype F.finite_toSet
  have hp_diag := diag_mem_finTupleClosureSet (fun i : ι ↦ i.1) (fun i ↦ hF i.1 i.2) hp_min
  let U_A : Set (ι → Ultrafilter S) := ⋂ i ∈ (Set.univ : Set ι),
    (fun q : ι → Ultrafilter S ↦ q i) ⁻¹' {u : Ultrafilter S | A ∈ u}
  have hU_open : IsOpen U_A := (Set.finite_univ (α := ι)).isOpen_biInter fun i _ ↦
    (ultrafilter_isOpen_basic A).preimage (continuous_apply i)
  obtain ⟨_, hU_hit, a, haδ, H, hH, _, hq_eq⟩ := mem_closure_iff.mp
    (hp_diag 0 δ hδ) U_A hU_open (Set.mem_iInter₂.mpr fun _ _ ↦ hpA)
  refine ⟨a, haδ, H, hH, fun f hfF ↦ ?_⟩
  have hiA := Set.mem_iInter₂.mp hU_hit ⟨f, hfF⟩ trivial
  rwa [Set.mem_preimage, Set.mem_ofPred_eq, hq_eq ⟨f, hfF⟩, Ultrafilter.mem_pure] at hiA

private lemma exists_isMinimalIdempotentElem_mem_isMinimalLeftIdeal
    {S : DensePosAddSubsemigroup} {L : Set (ZeroPlus S)}
    (hL : AddSemigroup.IsMinimalLeftIdeal (ZeroPlus S) L) :
    ∃ e ∈ L, AddSemigroup.IsMinimalIdempotentElem e := by
  obtain ⟨p, hpL⟩ := hL.nonempty
  have hL_compact : IsCompact L := by
    rw [← range_add_eq_of_mem_minimalLeftIdeal hL hpL]
    exact isCompact_range (Continuous.subtype_mk
      ((Ultrafilter.continuous_add_left p.1).comp continuous_subtype_val) _)
  let Lsub : AddSubsemigroup (ZeroPlus S) :=
    { carrier := L, add_mem' := fun {x y} hx hy ↦ hL.add_mem x hy }
  have : Nonempty (Multiplicative Lsub) := ⟨⟨p, hpL⟩⟩
  have : CompactSpace (Multiplicative Lsub) := isCompact_iff_compactSpace.mp hL_compact
  have : T2Space (Multiplicative Lsub) := inferInstanceAs (T2Space Lsub)
  obtain ⟨e_mul, he_mul⟩ := exists_idempotent_of_compact_t2_of_continuous_mul_left
    (M := Multiplicative Lsub) fun y ↦ by
      have hcont : Continuous (fun q : Lsub ↦
          (⟨q.1 + y.toAdd.1, hL.add_mem q.1 y.toAdd.2⟩ : Lsub)) :=
        Continuous.subtype_mk (Continuous.subtype_mk
          ((Ultrafilter.continuous_add_left y.toAdd.1.1).comp
            (continuous_subtype_val.comp continuous_subtype_val)) _) _
      exact Homeomorph.ofAdd.continuous.comp (hcont.comp Homeomorph.ofAdd.symm.continuous)
  exact ⟨e_mul.toAdd.1, e_mul.toAdd.2, AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mpr
    ⟨AddSemigroup.mem_minimalIdeal_iff.mpr ⟨L, hL, e_mul.toAdd.2⟩,
      congrArg (fun z : Multiplicative Lsub ↦ z.toAdd.1) he_mul⟩⟩

/-- Every piecewise syndetic set near zero `A ⊆ S` is a `J`-set near zero
(Bayatmanesh--Akbari Tootkaboni 2016, Theorem 3.4). -/
theorem IsPiecewiseSyndeticNearZero.isJSetNearZero {S : DensePosAddSubsemigroup}
    {A : Set S} (hA : IsPiecewiseSyndeticNearZero S A) : IsJSetNearZero S A := by
  classical
  rw [isPiecewiseSyndeticNearZero_iff] at hA
  rw [isJSetNearZero_iff]
  intro F hF δ hδ
  obtain ⟨G, hGne, hGlt, hthick⟩ := hA (δ / 2) (half_pos hδ)
  obtain ⟨p, hpK, hpB⟩ := hthick.exists_mem_minimalIdeal_zeroPlus
  obtain ⟨L, hL, hpL⟩ := AddSemigroup.mem_minimalIdeal_iff.mp hpK
  obtain ⟨e, heL, he_min⟩ := exists_isMinimalIdempotentElem_mem_isMinimalLeftIdeal hL
  obtain ⟨r, hr⟩ := (range_add_eq_of_mem_minimalLeftIdeal hL heL).symm ▸ hpL
  have hpB' : (⋃ t ∈ G, Set.leftAddPreimageSet t A) ∈ ((r + e : ZeroPlus S) : Ultrafilter S) := by
    dsimp only at hr
    rwa [hr]
  rw [coe_add_zeroPlus, Ultrafilter.mem_add_iff_leftAddPreimageSet] at hpB'
  obtain ⟨s₀, hs₀⟩ :=
    Ultrafilter.nonempty_of_mem (Filter.inter_mem hpB' (r.2 (δ / 2) (half_pos hδ)))
  rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hs₀
  have hunion_e : (⋃ t ∈ G, Set.leftAddPreimageSet (s₀ + t) A) ∈ (e : Ultrafilter S) := by
    convert hs₀.1 using 1; ext y
    simp only [Set.mem_iUnion, Set.mem_leftAddPreimageSet_iff]
    constructor <;> rintro ⟨a, haG, hsum⟩ <;> refine ⟨a, haG, ?_⟩ <;>
      convert hsum using 1 <;> apply Subtype.ext <;>
      simp only [DensePosAddSubsemigroup.coe_add] <;> ring
  obtain ⟨t₀, ht₀G, ht₀_mem⟩ := (Ultrafilter.finite_biUnion_mem_iff G.finite_toSet).mp hunion_e
  have hcent : IsCentralNearZero S (Set.leftAddPreimageSet (s₀ + t₀) A) :=
    isCentralNearZero_iff.mpr ⟨e, he_min, ht₀_mem⟩
  have hrem : 0 < δ - ((s₀ + t₀ : S) : ℝ) := by
    rw [DensePosAddSubsemigroup.coe_add]; linarith [hs₀.2, hGlt t₀ ht₀G]
  obtain ⟨a, ha_lt, H, hH, hmem⟩ :=
    isJSetNearZero_iff.mp hcent.isJSetNearZero F hF (δ - ((s₀ + t₀ : S) : ℝ)) hrem
  refine ⟨(s₀ + t₀) + a, ?_, H, hH, fun f hfF ↦ ?_⟩
  · rw [DensePosAddSubsemigroup.coe_add]; linarith
  · have hfa := hmem f hfF
    rwa [Set.mem_leftAddPreimageSet_iff, ← add_assoc] at hfa

/-- Every ultrafilter in the minimal kernel `K(0^+(S))` belongs to `J_0(S)`
(`Definition 2.4(5)`, `main.tex` line 312). -/
theorem minimalIdeal_zeroPlus_subset_jZeroSetUltrafilters {S : DensePosAddSubsemigroup} :
    AddSemigroup.minimalIdeal (ZeroPlus S) ⊆ jZeroSetUltrafilters S := by
  intro p hpK
  rw [mem_jZeroSetUltrafilters_iff]
  intro A hpA
  exact (exists_mem_minimalIdeal_zeroPlus_imp_isPiecewiseSyndeticNearZero
    ⟨p, hpK, hpA⟩).isJSetNearZero

/-- Every minimal idempotent in `0^+(S)` belongs to `J_0(S)`. -/
theorem IsMinimalIdempotentElem.mem_jZeroSetUltrafilters {S : DensePosAddSubsemigroup}
    {p : ZeroPlus S} (hp : AddSemigroup.IsMinimalIdempotentElem p) :
    p ∈ jZeroSetUltrafilters S :=
  minimalIdeal_zeroPlus_subset_jZeroSetUltrafilters
    (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp).1

/-- `J_0(S)` contains at least one additive idempotent `p ∈ 0^+(S)`. -/
theorem exists_isIdempotentElem_mem_jZeroSetUltrafilters (S : DensePosAddSubsemigroup) :
    ∃ p ∈ jZeroSetUltrafilters S, p + p = p := by
  obtain ⟨p, hp⟩ := exists_isMinimalIdempotentElem_zeroPlus S
  exact ⟨p, IsMinimalIdempotentElem.mem_jZeroSetUltrafilters hp, hp.add_self⟩

end FullLargenessAndJSets

/-! ### 2. Non-Vacuity Benchmarks on Concrete Dense Positive Subsemigroups -/

section ConcreteBenchmarks

/-- Concrete verification of near-zero largeness, near-zero sequences, `J`-sets near zero, and
idempotent membership in `J_0(S)` on `DensePosAddSubsemigroup.posRealSubsemigroup` and
`DensePosAddSubsemigroup.posRatSubsemigroup`. -/
theorem concrete_nearZero_benchmarks :
    (IsSyndeticNearZero DensePosAddSubsemigroup.posRealSubsemigroup
        {x : DensePosAddSubsemigroup.posRealSubsemigroup | (x : ℝ) < 1} ∧
      IsCentralNearZero DensePosAddSubsemigroup.posRealSubsemigroup
        {x : DensePosAddSubsemigroup.posRealSubsemigroup | (x : ℝ) < 1} ∧
      IsJSetNearZero DensePosAddSubsemigroup.posRealSubsemigroup
        {x : DensePosAddSubsemigroup.posRealSubsemigroup | (x : ℝ) < 1} ∧
      ∃ p ∈ jZeroSetUltrafilters DensePosAddSubsemigroup.posRealSubsemigroup, p + p = p) ∧
    (IsSyndeticNearZero DensePosAddSubsemigroup.posRatSubsemigroup
        {x : DensePosAddSubsemigroup.posRatSubsemigroup | (x : ℝ) < 1} ∧
      IsCentralNearZero DensePosAddSubsemigroup.posRatSubsemigroup
        {x : DensePosAddSubsemigroup.posRatSubsemigroup | (x : ℝ) < 1} ∧
      IsNearZeroSeq DensePosAddSubsemigroup.posRatSubsemigroup
        (fun n : ℕ ↦ ⟨1 / ((n : ℝ) + 1),
          ⟨by positivity, (1 : ℚ) / ((n : ℚ) + 1), by push_cast; rfl⟩⟩) ∧
      IsJSetNearZero DensePosAddSubsemigroup.posRatSubsemigroup
        {x : DensePosAddSubsemigroup.posRatSubsemigroup | (x : ℝ) < 1} ∧
      ∃ p ∈ jZeroSetUltrafilters DensePosAddSubsemigroup.posRatSubsemigroup, p + p = p) := by
  have hsynd : ∀ S : DensePosAddSubsemigroup, IsSyndeticNearZero S {x : S | (x : ℝ) < 1} :=
    fun S ↦ isSyndeticNearZero_iff.mpr fun ε hε ↦ by
      obtain ⟨t, ht⟩ := S.exists_lt (lt_min hε (by positivity : (0 : ℝ) < 1 / 2))
      refine ⟨{t}, fun x hx ↦ ?_, 1 / 2, by positivity, fun y hy ↦
        ⟨t, Finset.mem_singleton_self t, ?_⟩⟩
      · rw [Finset.mem_singleton] at hx; subst hx; exact lt_of_lt_of_le ht (min_le_left _ _)
      · rw [Set.mem_ofPred_eq, DensePosAddSubsemigroup.coe_add]
        linarith [lt_of_lt_of_le ht (min_le_right _ _)]
  have hcent : ∀ S : DensePosAddSubsemigroup, IsCentralNearZero S {x : S | (x : ℝ) < 1} :=
    fun S ↦ isCentralNearZero_iff.mpr
      (let ⟨e, he⟩ := exists_isMinimalIdempotentElem_zeroPlus S; ⟨e, he, e.2 1 zero_lt_one⟩)
  refine ⟨⟨hsynd _, hcent _, (hcent _).isJSetNearZero,
      exists_isIdempotentElem_mem_jZeroSetUltrafilters _⟩,
    ⟨hsynd _, hcent _, ?_, (hcent _).isJSetNearZero,
      exists_isIdempotentElem_mem_jZeroSetUltrafilters _⟩⟩
  rw [isNearZeroSeq_iff, tendsto_order]
  refine ⟨fun b hb ↦ Filter.Eventually.of_forall fun _ ↦ lt_trans hb (by positivity),
    fun b hb ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hb; Filter.eventually_atTop.mpr
      ⟨N, fun n hn ↦ lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)) hN⟩⟩

end ConcreteBenchmarks

end Papers.arxiv_2207_01247
