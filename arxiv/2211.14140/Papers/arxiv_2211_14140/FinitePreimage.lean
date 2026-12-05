module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.Preliminaries
import Mathlib.Topology.Connected.Basic

/-!
# Asymptotic Periodicity from Finite Singular Preimage Trace (`arXiv:2211.14140v1`)

This module formalizes Section 2 (`lem:finite`, Lemma 2.4) of José Pedro Gaivão, *Hausdorff
dimension of the exceptional set of interval piecewise affine contractions*
(`arXiv:2211.14140v1`), proved under standard Lean axioms strictly inside
`namespace Papers.arxiv_2211_14140`:
1. **Asymptotic periodicity from finite preimage trace (`lem:finite`)**: when $k \ge 2$, $\Phi$ is
   an injective IFS, $a \in \Omega_k$, $(\Phi, a)$ has no singular connections, and the compact
   singular preimage trace $Q_a = \left(\bigcup_{n \ge 0} Q_a^{(n)}\right) \cap K_\Phi$ is finite,
   the piecewise contraction $f_{\Phi, a}$ has finitely many periodic orbits and every orbit
   converges to a periodic orbit.
2. **Concrete intended-domain witness**: `Dynamics.halfContractionIFS` with breakpoint $a = ![3]$
   has no singular connections and satisfies all hypotheses and conclusions of Lemma 2.4 with a
   nonempty finite singular preimage trace $Q_a \neq \emptyset$.

## Main declarations

- `Papers.arxiv_2211_14140.isAsymptoticallyPeriodic_of_finite_preimageInCompact`
- `Papers.arxiv_2211_14140.not_hasSingularConnection_halfContractionIFS_three`
- `Papers.arxiv_2211_14140.isAsymptoticallyPeriodic_halfContractionIFS_three`

## Source correspondence

- Section 2 (`lem:finite`, Lemma 2.4): `isAsymptoticallyPeriodic_of_finite_preimageInCompact`,
  `not_hasSingularConnection_halfContractionIFS_three`,
  `isAsymptoticallyPeriodic_halfContractionIFS_three`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter
open scoped NNReal Topology

/-! ### 1. Connected Components and Zero-Radius Case -/

section FinitePreimageHelpers

private lemma connectedComponent_eq_of_uIcc_subset {B : Set ℝ} {u v : ↥B}
    (hsub : Set.uIcc u.1 v.1 ⊆ B) : connectedComponent u = connectedComponent v := by
  let f : Set.Icc (min u.1 v.1) (max u.1 v.1) → ↥B := fun t ↦ ⟨t.1, hsub t.2⟩
  have : ConnectedSpace (Set.Icc (min u.1 v.1) (max u.1 v.1)) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc min_le_max)
  have hrange_conn : IsConnected (Set.range f) :=
    isConnected_range (continuous_subtype_val.subtype_mk _)
  exact connectedComponent_eq (hrange_conn.subset_connectedComponent
    ⟨⟨u.1, Set.left_mem_uIcc⟩, Subtype.ext rfl⟩ ⟨⟨v.1, Set.right_mem_uIcc⟩, Subtype.ext rfl⟩)

private lemma isAsymptoticallyPeriodic_of_ifsRadius_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ)
    (hr : ifsRadius Φ = 0) : IsAsymptoticallyPeriodic (piecewiseContraction Φ a) := by
  set f := piecewiseContraction Φ a
  have hfix0 : ∀ i : Fin k, Φ i 0 = 0 := fun i ↦ by
    have h0 := (ifsRadius_eq_zero_iff hΦ).mp hr i
    have hsp := branchFixedPt_branch_spec hΦ i
    rwa [h0] at hsp
  have hf0 : f 0 = 0 := by
    obtain ⟨i, hi⟩ := exists_branch_eq_piecewiseContraction (by omega) Φ a 0
    dsimp [f]
    rw [hi, hfix0 i]
  have hf_le : ∀ x : ℝ, |f x| ≤ ifsLambda Φ * |x| := fun x ↦ by
    obtain ⟨i, hi⟩ := exists_branch_eq_piecewiseContraction (by omega) Φ a x
    have hd := dist_branch_le_ifsLambda_mul hΦ i x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, hfix0 i, sub_zero] at hd
    dsimp [f]
    rwa [hi]
  have hf_iter_le : ∀ (n : ℕ) (x : ℝ), |f^[n] x| ≤ ifsLambda Φ ^ n * |x| := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hf_le _).trans
        ((mul_le_mul_of_nonneg_left ih (ifsLambda_nonneg Φ)).trans_eq (by ring))
  have hper_sub : Function.periodicPts f ⊆ {0} := by
    rintro y ⟨p, hp, hyp⟩
    rw [Set.mem_singleton_iff]
    by_contra! hy0
    have hpos : 0 < |y| := abs_pos.mpr hy0
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 by norm_num) (ifsLambda_lt_one hΦ)
    have hbound := hf_iter_le (m * p) y
    rw [(hyp.const_mul m).eq] at hbound
    have hpow_le : ifsLambda Φ ^ (m * p) ≤ ifsLambda Φ ^ m := pow_le_pow_of_le_one
      (ifsLambda_nonneg Φ) (ifsLambda_lt_one hΦ).le (Nat.le_mul_of_pos_right m hp)
    nlinarith
  rw [isAsymptoticallyPeriodic_iff]
  refine ⟨finite_setOf_isPeriodicOrbit_iff.mpr ((Set.finite_singleton 0).subset hper_sub),
    fun x ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hden : 0 < |x| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg x) zero_lt_one
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hden) (ifsLambda_lt_one hΦ)
    rw [lt_div_iff₀ hden] at hN
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hpow_le := pow_le_pow_of_le_one (ifsLambda_nonneg Φ) (ifsLambda_lt_one hΦ).le hn
    have hmul : ifsLambda Φ ^ n * |x| ≤ ifsLambda Φ ^ n * (|x| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (ifsLambda_nonneg Φ) n)
    have hmulN := mul_le_mul_of_nonneg_right hpow_le hden.le
    linarith [hf_iter_le n x]
  have hrange0 : (Set.range fun n : ℕ ↦ f^[n] 0) = {0} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, h.symm⟩⟩
    rintro ⟨n, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hf0]
  refine isPeriodicOrbit_iff.mpr ⟨0, Function.mk_mem_periodicPts Nat.zero_lt_one hf0, ?_⟩
  rw [hrange0]
  ext y
  simp only [mem_omegaLimitPt_iff_mapClusterPt, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ htend.mapClusterPt⟩
  by_contra! hy0
  obtain ⟨U, V, hUo, hVo, hyU, h0V, hdisj⟩ := t2_separation hy0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (hVo.mem_nhds h0V))
  obtain ⟨n, hn, hmem⟩ :=
    (Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hy _ (hUo.mem_nhds hyU))) N
  exact Set.disjoint_left.mp hdisj hmem (hN n hn)

private lemma finite_range_connectedComponent_Icc_sdiff_finset (a₀ b₀ : ℝ) (F : Finset ℝ) :
    (Set.range (connectedComponent :
      ↥(Set.Icc a₀ b₀ \ (F : Set ℝ)) → Set ↥(Set.Icc a₀ b₀ \ (F : Set ℝ)))).Finite := by
  induction F using Finset.induction_on with
  | empty =>
    refine (Set.finite_singleton Set.univ).subset ?_
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_singleton_iff]
    ext y
    simp only [Set.mem_univ, iff_true]
    rw [connectedComponent_eq_of_uIcc_subset (u := x) (v := y)
      (fun t ht ↦ ⟨ordConnected_Icc.uIcc_subset x.2.1 y.2.1 ht, by simp⟩)]
    exact mem_connectedComponent
  | insert c F hc ih =>
    classical
    let A := Set.Icc a₀ b₀ \ (F : Set ℝ)
    let B := Set.Icc a₀ b₀ \ ((insert c F : Finset ℝ) : Set ℝ)
    have hBA : ∀ x : ↥B, x.1 ∈ A := fun x ↦
      ⟨x.2.1, fun h ↦ x.2.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp h)))⟩
    have hBc : ∀ x : ↥B, x.1 ≠ c := fun x h ↦
      x.2.2 (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self c F))
    let incl : ↥B → ↥A := fun x ↦ ⟨x.1, hBA x⟩
    let CompA := Set.range (connectedComponent : ↥A → Set ↥A)
    let CompB := Set.range (connectedComponent : ↥B → Set ↥B)
    have : Finite CompA := ih.to_subtype
    let tag : CompB → CompA × Bool := fun C ↦
      (⟨connectedComponent (incl C.2.choose), ⟨incl C.2.choose, rfl⟩⟩, decide (C.2.choose.1 < c))
    have hfinB : Finite CompB := by
      refine Finite.of_injective tag fun C₁ C₂ htag ↦ ?_
      obtain ⟨hA_eq, hbool⟩ := Prod.mk.inj htag
      set x₁ := C₁.2.choose
      set x₂ := C₂.2.choose
      have hsameA : connectedComponent (incl x₁) = connectedComponent (incl x₂) :=
        Subtype.ext_iff.mp hA_eq
      let S : Set ℝ := Subtype.val '' connectedComponent (incl x₁)
      have hS_ord : OrdConnected S := isPreconnected_iff_ordConnected.mp
        (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn).isPreconnected
      have huIcc_sub : Set.uIcc x₁.1 x₂.1 ⊆ B := fun t ht ↦ by
        obtain ⟨y, _, rfl⟩ := hS_ord.uIcc_subset
          ⟨incl x₁, mem_connectedComponent, rfl⟩ ⟨incl x₂, hsameA ▸ mem_connectedComponent, rfl⟩ ht
        refine ⟨y.2.1, fun htc ↦ ?_⟩
        have htc_eq : y.1 = c := by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp htc) with h | hF
          · exact h
          · exact (y.2.2 (Finset.mem_coe.mpr hF)).elim
        rcases lt_or_gt_of_ne (hBc x₁) with h1 | h1
        · have h2 : x₂.1 < c := of_decide_eq_true (hbool.symm.trans (decide_eq_true h1))
          linarith [ht.2, max_lt h1 h2, htc_eq]
        · have h2 : ¬ x₂.1 < c := of_decide_eq_false (hbool.symm.trans (decide_eq_false h1.not_gt))
          have h2' : c < x₂.1 := lt_of_le_of_ne (not_lt.mp h2) (hBc x₂).symm
          linarith [ht.1, lt_min h1 h2', htc_eq]
      exact Subtype.ext (C₁.2.choose_spec.symm.trans
        ((connectedComponent_eq_of_uIcc_subset huIcc_sub).trans C₂.2.choose_spec))
    exact Set.finite_coe_iff.mp hfinB

private lemma not_periodicPt_of_mem_preimageLevel {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k)
    (hns : ¬ HasSingularConnection Φ a) {n : ℕ} {x : ℝ} (hx : x ∈ preimageLevel Φ a n) :
    ¬ Function.IsPeriodicPt (piecewiseContraction Φ a) p x := by
  intro hper
  set f := piecewiseContraction Φ a
  have hsn : f^[n] x ∈ singularSet a := mem_preimageLevel_iff.mp hx
  set s₀ := f^[n] x
  have hs₀_per : f^[p] s₀ = s₀ := by
    dsimp [s₀]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper.eq]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ f^[r] s₀ ∈ singularSet a := ⟨p, hp, hs₀_per.symm ▸ hsn⟩
  classical
  let r := Nat.find hex
  obtain ⟨hr1, hrs⟩ := Nat.find_spec hex
  have hr_min : ∀ j : ℕ, 1 ≤ j → j < r → f^[j] s₀ ∉ singularSet a :=
    fun j hj1 hjr hmem ↦ Nat.find_min hex hjr ⟨hj1, hmem⟩
  obtain ⟨i₀, hi₀⟩ := exists_branch_eq_piecewiseContraction (by omega) Φ a s₀
  obtain ⟨η, _, hword_tail⟩ := exists_word_of_forall_notMem_singularSet hk Φ ha
    (y := f s₀) (r := r - 1) fun j hj ↦ by
      rw [← Function.iterate_succ_apply]
      exact hr_min (j + 1) (by omega) (by omega)
  have hword_full : f^[r] s₀ = wordMap Φ (Fin.cons i₀ η) s₀ := by
    dsimp [f] at hword_tail
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [Function.iterate_succ_apply, hword_tail, hi₀, ← wordMap_succ_cons]
  exact hns (hasSingularConnection_iff.mpr ⟨(r - 1) + 1, by omega, Fin.cons i₀ η, f^[r] s₀,
    ⟨s₀, hsn, hword_full.symm⟩, hrs⟩)

private lemma exists_iterate_notMem_preimageInCompact {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k)
    (hns : ¬ HasSingularConnection Φ a) (hfin : (preimageInCompact Φ a).Finite)
    {x : ℝ} (_hx : x ∈ preimageInCompact Φ a) :
    ∃ n : ℕ, (piecewiseContraction Φ a)^[n] x ∉ preimageInCompact Φ a := by
  by_contra! hall
  set f := piecewiseContraction Φ a
  have : Finite ↥(preimageInCompact Φ a) := hfin.to_subtype
  obtain ⟨m₁, m₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ (⟨f^[n] x, hall n⟩ : ↥(preimageInCompact Φ a)))
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ hne.symm heq.symm (by omega)
  have hper : Function.IsPeriodicPt f (m₂ - m₁) (f^[m₁] x) := by
    change f^[m₂ - m₁] (f^[m₁] x) = f^[m₁] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact (Subtype.ext_iff.mp heq).symm
  obtain ⟨_, i, hi⟩ := mem_preimageInCompact_iff.mp (hall m₁)
  exact not_periodicPt_of_mem_preimageLevel hk (by omega) ha hns hi hper

private lemma periodicPt_mem_attractingInterval_diff_preimageInCompact {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) (hr : 0 < ifsRadius Φ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) (hns : ¬ HasSingularConnection Φ a)
    {y : ℝ} (hy : y ∈ Function.periodicPts (piecewiseContraction Φ a)) :
    y ∈ attractingInterval Φ \ preimageInCompact Φ a := by
  obtain ⟨p, hp, hyp⟩ := hy
  set f := piecewiseContraction Φ a
  obtain ⟨m, hm⟩ := exists_iterate_mem_attractingInterval hk hΦ hr a y
  have hyK : y ∈ attractingInterval Φ := by
    have heq : y = f^[m * p - m] (f^[m] y) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_right m hp),
        (hyp.const_mul m).eq]
    rw [heq]
    exact iterate_piecewiseContraction_mapsTo_attractingInterval hk hΦ a _ hm
  refine ⟨hyK, fun hyQ ↦ ?_⟩
  obtain ⟨_, i, hi⟩ := mem_preimageInCompact_iff.mp hyQ
  exact not_periodicPt_of_mem_preimageLevel hk hp ha hns hi hyp

private lemma component_image_subset_openPiece {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k)
    (x₀ : ↥(attractingInterval Φ \ preimageInCompact Φ a)) :
    ∃ i : Fin k, Subtype.val '' connectedComponent x₀ ⊆ openPiece a i := by
  let J : Set ℝ := Subtype.val '' connectedComponent x₀
  have hJ_conn : IsConnected J :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hnotS : ∀ w ∈ J, w ∉ singularSet a := by
    rintro _ ⟨z, _, rfl⟩ hwS
    exact z.2.2 (mem_preimageInCompact_iff.mpr ⟨z.2.1, 0, by simpa using hwS⟩)
  have hx₀_mem : x₀.1 ∈ ⋃ i : Fin k, openPiece a i := by
    rw [iUnion_openPiece_eq_compl_singularSet hk ha]
    exact hnotS x₀.1 ⟨x₀, mem_connectedComponent, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx₀_mem
  refine ⟨i, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ ⋃ j : Fin k, openPiece a j := by
    rw [iUnion_openPiece_eq_compl_singularSet hk ha]
    exact hnotS y hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy_mem
  by_cases hij : i = j
  · rwa [hij]
  · exfalso
    have hsub_union : J ⊆ openPiece a i ∪ (⋃ m ≠ i, openPiece a m) := fun w hw ↦ by
      have hw_mem : w ∈ ⋃ m : Fin k, openPiece a m := by
        rw [iUnion_openPiece_eq_compl_singularSet hk ha]
        exact hnotS w hw
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hw_mem
      by_cases hmi : m = i
      · exact Or.inl (hmi ▸ hm)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmi, hm⟩⟩)
    have hdisj2 : Disjoint (openPiece a i) (⋃ m ≠ i, openPiece a m) := by
      rw [Set.disjoint_left]
      intro w hwi hwm
      obtain ⟨m, hmi, hm⟩ := by simpa using hwm
      exact Set.disjoint_left.mp (pairwise_disjoint_openPiece hk ha (Ne.symm hmi)) hwi hm
    obtain ⟨w, _, hwi, hwm⟩ := hJ_conn.isPreconnected (openPiece a i) (⋃ m ≠ i, openPiece a m)
      (isOpen_openPiece a i) (isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_openPiece a m)
      hsub_union ⟨x₀.1, ⟨x₀, mem_connectedComponent, rfl⟩, hi⟩
      ⟨y, hy, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Ne.symm hij, hj⟩⟩⟩
    exact Set.disjoint_left.mp hdisj2 hwi hwm

private lemma iterate_on_component_eq_wordMap {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k)
    {f_sub : ↥(attractingInterval Φ \ preimageInCompact Φ a) →
             ↥(attractingInterval Φ \ preimageInCompact Φ a)}
    (hf_sub_val : ∀ z, (f_sub z).1 = piecewiseContraction Φ a z.1)
    (hf_sub_cont : Continuous f_sub) (p : ℕ)
    (x₀ : ↥(attractingInterval Φ \ preimageInCompact Φ a)) :
    ∃ ω : Fin p → Fin k, (∀ y ∈ Subtype.val '' connectedComponent x₀,
        (piecewiseContraction Φ a)^[p] y = wordMap Φ ω y) ∧
      (∀ y ∈ Subtype.val '' connectedComponent x₀, ∀ t : Fin p,
        (piecewiseContraction Φ a)^[t.1] y ∈ openPiece a (ω t)) := by
  induction p generalizing x₀ with
  | zero => exact ⟨Fin.elim0, fun _ _ ↦ by simp, fun _ _ t ↦ Fin.elim0 t⟩
  | succ p ih =>
    obtain ⟨i₀, hi₀⟩ := component_image_subset_openPiece hk ha x₀
    obtain ⟨ω', hω'_eq, hω'_open⟩ := ih (f_sub x₀)
    have hstep_im : ∀ z ∈ connectedComponent x₀,
        piecewiseContraction Φ a z.1 ∈ Subtype.val '' connectedComponent (f_sub x₀) :=
      fun z hzC ↦ ⟨f_sub z, hf_sub_cont.mapsTo_connectedComponent x₀ hzC, hf_sub_val z⟩
    refine ⟨Fin.cons i₀ ω', fun y hy ↦ ?_, fun y hy t ↦ ?_⟩
    · rcases hy with ⟨z, hzC, rfl⟩
      rw [Function.iterate_succ_apply, hω'_eq _ (hstep_im z hzC),
        piecewiseContraction_eq_of_mem_openPiece hk Φ ha (hi₀ ⟨z, hzC, rfl⟩), ← wordMap_succ_cons]
    · cases t using Fin.cases with
      | zero => exact hi₀ hy
      | succ t =>
        rcases hy with ⟨z, hzC, rfl⟩
        rw [Fin.val_succ, Function.iterate_succ_apply]
        exact hω'_open _ (hstep_im z hzC) t

private lemma fixedPoint_wordMap_notMem_preimageInCompact {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) (hns : ¬ HasSingularConnection Φ a) {J : Set ℝ} {ω : Fin p → Fin k}
    (hopen : ∀ y ∈ J, ∀ t : Fin p, (piecewiseContraction Φ a)^[t.1] y ∈ openPiece a (ω t))
    {z : ℝ} (hz_cl : z ∈ closure J) (hz_fix : wordMap Φ ω z = z) :
    z ∉ preimageInCompact Φ a := by
  intro hzQ
  obtain ⟨_, r_tot, hr_tot⟩ := mem_preimageInCompact_iff.mp hzQ
  rw [mem_preimageLevel_iff] at hr_tot
  set f := piecewiseContraction Φ a
  let pref : ∀ t : ℕ, t ≤ p → Fin t → Fin k := fun t ht j ↦ ω ⟨j.1, by omega⟩
  let w : ∀ t : ℕ, t ≤ p → ℝ := fun t ht ↦ wordMap Φ (pref t ht) z
  have hw_step : ∀ (t : ℕ) (ht : t < p), w (t + 1) (by omega) = Φ (ω ⟨t, ht⟩) (w t (by omega)) :=
    fun t ht ↦ by dsimp [w, pref]; rw [wordMap_succ_last]; rfl
  have hw_cl : ∀ (t : ℕ) (ht : t < p), w t (by omega) ∈ closure (openPiece a (ω ⟨t, ht⟩)) :=
    fun t ht ↦ by
      have hmap : MapsTo (wordMap Φ (pref t (by omega))) J (openPiece a (ω ⟨t, ht⟩)) :=
        fun y hy ↦ by
          have heq : f^[t] y = wordMap Φ (pref t (by omega)) y :=
            iterate_eq_wordMap_of_forall_mem_openPiece hk Φ ha fun j ↦ hopen y hy ⟨j.1, by omega⟩
          rw [← heq]
          exact hopen y hy ⟨t, ht⟩
      exact hmap.closure (lipschitzWith_wordMap hΦ (pref t (by omega))).continuous hz_cl
  have hw_open_of_ns : ∀ (t : ℕ) (ht : t < p),
      w t (by omega) ∉ singularSet a → w t (by omega) ∈ openPiece a (ω ⟨t, ht⟩) := fun t ht hns_t ↦
    closure_openPiece_diff_singularSet_subset_openPiece a (ω ⟨t, ht⟩) ⟨hw_cl t ht, hns_t⟩
  by_cases hall_ns : ∀ (t : ℕ) (ht : t < p), w t (by omega) ∉ singularSet a
  · have hf_w : ∀ (t : ℕ) (ht : t ≤ p), f^[t] z = w t ht := fun t ↦ by
      induction t with
      | zero => intro _; simp [w]
      | succ t ih =>
        intro ht
        rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp [f]
        rw [piecewiseContraction_eq_of_mem_openPiece hk Φ ha
          (hw_open_of_ns t (by omega) (hall_ns t (by omega))), hw_step t (by omega)]
    have hper_z : Function.IsPeriodicPt f p z := by
      change f^[p] z = z
      rw [hf_w p le_rfl]
      exact hz_fix
    have hmod : f^[r_tot] z = w (r_tot % p) (Nat.mod_lt r_tot hp).le := by
      rw [← hper_z.iterate_mod_apply r_tot, hf_w (r_tot % p) (Nat.mod_lt r_tot hp).le]
    exact hall_ns (r_tot % p) (Nat.mod_lt r_tot hp) (hmod ▸ hr_tot)
  · push Not at hall_ns
    classical
    let S_idx := (Finset.range p).filter fun t ↦ ∃ ht : t < p, w t (by omega) ∈ singularSet a
    have hS_ne : S_idx.Nonempty := by
      obtain ⟨t, ht, hts⟩ := hall_ns
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hts⟩⟩
    let t₀ := S_idx.max' hS_ne
    obtain ⟨ht₀_lt, ht₀_sing⟩ := (Finset.mem_filter.mp (S_idx.max'_mem hS_ne)).2
    let ω' : Fin (p - t₀) → Fin k := fun j ↦ ω ⟨t₀ + j.1, by omega⟩
    have hω'_w : wordMap Φ ω' (w t₀ (by omega)) = z := by
      have happ := wordMap_append Φ (by omega : t₀ ≤ p) ω z
      rw [hz_fix] at happ
      exact happ.symm
    have hex_r : ∃ r : ℕ, f^[r] z ∈ singularSet a := ⟨r_tot, hr_tot⟩
    let r₀ := Nat.find hex_r
    obtain ⟨η, _, hη_word⟩ := exists_word_of_forall_notMem_singularSet hk Φ ha (y := z) (r := r₀)
      fun u hu ↦ Nat.find_min hex_r hu
    let γ : Fin ((p - t₀) + r₀) → Fin k := fun j ↦
      if hj : j.1 < p - t₀ then ω' ⟨j.1, hj⟩ else η ⟨j.1 - (p - t₀), by omega⟩
    have hγ_word : wordMap Φ γ (w t₀ (by omega)) = f^[r₀] z := by
      have happ := wordMap_append Φ (by omega : p - t₀ ≤ (p - t₀) + r₀) γ (w t₀ (by omega))
      have hpref_γ : (fun j : Fin (p - t₀) ↦ γ ⟨j.1, by omega⟩) = ω' := by
        ext j
        simp only [γ, dite_eq_left j.2]
      have hsuff_γ : (fun j : Fin ((p - t₀) + r₀ - (p - t₀)) ↦
          γ ⟨(p - t₀) + j.1, by omega⟩) = fun j ↦ η (finCongr (by omega) j) := by
        ext j
        simp only [γ, dite_eq_right (by omega : ¬ (p - t₀) + j.1 < p - t₀), finCongr_apply]
        congr 2
        ext
        change (p - t₀) + j.1 - (p - t₀) = j.1
        omega
      have hcong : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (ψ : Fin d₂ → Fin k) (y : ℝ),
          wordMap Φ (fun j ↦ ψ (finCongr hd j)) y = wordMap Φ ψ y := by
        intro d₁ d₂ hd
        subst hd
        intro ψ y
        rfl
      rwa [hpref_γ, hω'_w, hsuff_γ, hcong, ← hη_word] at happ
    exact hns (hasSingularConnection_iff.mpr ⟨(p - t₀) + r₀, by omega, γ, f^[r₀] z,
      ⟨w t₀ (by omega), ht₀_sing, hγ_word⟩, Nat.find_spec hex_r⟩)

end FinitePreimageHelpers

/-! ### 2. Main Asymptotic Periodicity Theorem (Lemma 2.4) -/

section MainTheorem

/-- **Lemma 2.4 (`lem:finite`)**: If $(\Phi, a)$ has no singular connections and the preimage trace
$Q_a = \left(\bigcup_{n \ge 0} Q_a^{(n)}\right) \cap K_\Phi$ is finite, then the piecewise
contraction $f_{\Phi, a}$ is asymptotically periodic. -/
theorem isAsymptoticallyPeriodic_of_finite_preimageInCompact {k : ℕ}
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ}
    (hk : 2 ≤ k) (hΦ : IsInjectiveIFS Φ) (ha : a ∈ omegaSimplex k)
    (hns : ¬ HasSingularConnection Φ a) (hfin : (preimageInCompact Φ a).Finite) :
    IsAsymptoticallyPeriodic (piecewiseContraction Φ a) := by
  rcases eq_or_lt_of_le (ifsRadius_nonneg hΦ.isHyperbolicIFS) with hr0 | hr_pos
  · exact isAsymptoticallyPeriodic_of_ifsRadius_eq_zero hk hΦ.isHyperbolicIFS a hr0.symm
  set f := piecewiseContraction Φ a
  set K := attractingInterval Φ
  set Q := preimageInCompact Φ a
  have hfin_comp : (Set.range (connectedComponent : ↥(K \ Q) → Set ↥(K \ Q))).Finite := by
    have hK_eq : K = Set.Icc (-2 * ifsRadius Φ) (2 * ifsRadius Φ) := attractingInterval_def Φ
    rw [hK_eq]
    exact hfin.coe_toFinset ▸ finite_range_connectedComponent_Icc_sdiff_finset
      (-2 * ifsRadius Φ) (2 * ifsRadius Φ) hfin.toFinset
  have hmaps : MapsTo f (K \ Q) (K \ Q) := fun y hy ↦ by
    refine ⟨piecewiseContraction_mapsTo_attractingInterval hk hΦ.isHyperbolicIFS a hy.1,
      fun hfyQ ↦ ?_⟩
    obtain ⟨_, i, hi⟩ := mem_preimageInCompact_iff.mp hfyQ
    exact hy.2 (mem_preimageInCompact_iff.mpr ⟨hy.1, i + 1, by simpa using hi⟩)
  let f_sub : ↥(K \ Q) → ↥(K \ Q) := fun y ↦ ⟨f y.1, hmaps y.2⟩
  have hf_sub_cont : Continuous f_sub :=
    Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun y ↦
      (continuousAt_piecewiseContraction_of_notMem_singularSet hk hΦ.isHyperbolicIFS ha
        fun hyS ↦ y.2.2 (mem_preimageInCompact_iff.mpr ⟨y.2.1, 0, by simpa using hyS⟩)).comp
          continuous_subtype_val.continuousAt) _
  have hf_sub_iter : ∀ (n : ℕ) (y : ↥(K \ Q)), (f_sub^[n] y).1 = f^[n] y.1 := fun n y ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hf_iter_comp : ∀ (n : ℕ) (y : ↥(K \ Q)),
      f_sub^[n] '' connectedComponent y ⊆ connectedComponent (f_sub^[n] y) :=
    fun n y ↦ (hf_sub_cont.iterate n).image_connectedComponent_subset y
  have hper_orbit : ∀ x₀ : ↥(K \ Q), ∃ (q p : ℕ) (_ : 1 ≤ p) (z : ℝ), Function.IsPeriodicPt f p z ∧
        (∀ r < p, ContinuousAt f (f^[r] z)) ∧
        ∀ y ∈ Subtype.val '' connectedComponent (f_sub^[q] x₀),
          Tendsto (fun n : ℕ ↦ f^[n * p] y) atTop (nhds z) := fun x₀ ↦ by
    have : Finite (Set.range (connectedComponent : ↥(K \ Q) → Set ↥(K \ Q))) := hfin_comp.to_subtype
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ (⟨connectedComponent (f_sub^[n] x₀), ⟨f_sub^[n] x₀, rfl⟩⟩ :
        Set.range (connectedComponent : ↥(K \ Q) → Set ↥(K \ Q))))
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hne.symm heq.symm (by omega)
    set q := n₁
    set p := n₂ - n₁
    have hp : 1 ≤ p := by omega
    set y₀ := f_sub^[q] x₀
    have hcomp_p : connectedComponent (f_sub^[p] y₀) = connectedComponent y₀ := by
      dsimp [y₀]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact (Subtype.ext_iff.mp heq).symm
    let J : Set ℝ := Subtype.val '' connectedComponent y₀
    obtain ⟨ω, hω_eq, hω_open⟩ :=
      iterate_on_component_eq_wordMap hk ha (fun _ ↦ rfl) hf_sub_cont p y₀
    have hcw := contractingWith_wordMap hp hΦ.isHyperbolicIFS ω
    set z := branchFixedPt (wordMap Φ ω)
    have hz_fix : wordMap Φ ω z = z := branchFixedPt_spec ⟨_, hcw⟩
    have hJ_conn : IsConnected J :=
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have htend_comp : ∀ y_sub ∈ connectedComponent y₀, (∀ n : ℕ, f^[n * p] y_sub.1 ∈ J) ∧
        Tendsto (fun n : ℕ ↦ f^[n * p] y_sub.1) atTop (nhds z) := fun y_sub hyC ↦ by
      have hiter_J : ∀ n : ℕ, f^[n * p] y_sub.1 ∈ J := fun n ↦ by
        have hsub_mem : f_sub^[n * p] y_sub ∈ connectedComponent y₀ := by
          induction n with
          | zero => simpa using hyC
          | succ n ih =>
            rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
            have hmem := hf_iter_comp p y₀ ⟨f_sub^[n * p] y_sub, ih, rfl⟩
            rwa [hcomp_p] at hmem
        exact ⟨f_sub^[n * p] y_sub, hsub_mem, hf_sub_iter (n * p) y_sub⟩
      have hiter_word : ∀ n : ℕ, (wordMap Φ ω)^[n] y_sub.1 = f^[n * p] y_sub.1 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          have hstep := hω_eq _ (hiter_J n)
          dsimp [f] at hstep ⊢
          rw [← hstep, ← Function.iterate_add_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have ht := hcw.tendsto_iterate_fixedPoint y_sub.1
      rw [eq_branchFixedPt_of_isFixedPt ⟨_, hcw⟩ hcw.fixedPoint_isFixedPt.eq] at ht
      exact ⟨hiter_J, by simpa [hiter_word] using ht⟩
    obtain ⟨hiter_J, htend0⟩ := htend_comp y₀ mem_connectedComponent
    have hz_cl : z ∈ closure J :=
      mem_closure_of_tendsto htend0 (Filter.Eventually.of_forall hiter_J)
    have hzK : z ∈ K := (isCompact_attractingInterval Φ).isClosed.closure_subset_iff.mpr
      (fun w hw ↦ by rcases hw with ⟨u, _, rfl⟩; exact u.2.1) hz_cl
    have hz_notQ : z ∉ Q :=
      fixedPoint_wordMap_notMem_preimageInCompact hk hp hΦ.isHyperbolicIFS ha hns hω_open
        hz_cl hz_fix
    have hzJ : z ∈ J := by
      have hJ_ord : OrdConnected J := isPreconnected_iff_ordConnected.mp hJ_conn.isPreconnected
      have huIcc_KQ : Set.uIcc y₀.1 z ⊆ K \ Q := fun t ht ↦ by
        rcases eq_or_ne t z with rfl | htz
        · exact ⟨hzK, hz_notQ⟩
        · have htJ : t ∈ J := by
            rcases lt_or_gt_of_ne htz with hlt_z | hgt_z
            · have hy₀_lt : y₀.1 ≤ t := by
                rcases le_total y₀.1 z with hle | hge
                · rw [Set.uIcc_of_le hle] at ht; exact ht.1
                · have hmin : min y₀.1 z = z := min_eq_right hge; linarith [ht.1, hmin, hlt_z]
              obtain ⟨y₁, hy₁_gt, hy₁J⟩ :=
                mem_closure_iff_nhds.mp hz_cl (Set.Ioi t) (Ioi_mem_nhds hlt_z)
              exact hJ_ord.out ⟨y₀, mem_connectedComponent, rfl⟩ hy₁J ⟨hy₀_lt, hy₁_gt.le⟩
            · have ht_le : t ≤ y₀.1 := by
                rcases le_total y₀.1 z with hle | hge
                · have hmax : max y₀.1 z = z := max_eq_right hle; linarith [ht.2, hmax, hgt_z]
                · rw [Set.uIcc_of_ge hge] at ht; exact ht.2
              obtain ⟨y₁, hy₁_lt, hy₁J⟩ :=
                mem_closure_iff_nhds.mp hz_cl (Set.Iio t) (Iio_mem_nhds hgt_z)
              exact hJ_ord.out hy₁J ⟨y₀, mem_connectedComponent, rfl⟩ ⟨hy₁_lt.le, ht_le⟩
          rcases htJ with ⟨u, _, rfl⟩
          exact u.2
      let z_sub : ↥(K \ Q) := ⟨z, hzK, hz_notQ⟩
      exact ⟨z_sub, connectedComponent_eq_of_uIcc_subset (u := y₀) (v := z_sub) huIcc_KQ ▸
        mem_connectedComponent, rfl⟩
    have hz_per : Function.IsPeriodicPt f p z := by
      change f^[p] z = z
      rw [hω_eq z hzJ, hz_fix]
    have hcont : ∀ r < p, ContinuousAt f (f^[r] z) := fun r _ ↦ by
      obtain ⟨z_sub, _, hz_eq⟩ := hzJ
      rw [← hz_eq]
      have hfr_ns : (f_sub^[r] z_sub).1 ∉ singularSet a := fun hS ↦
        (f_sub^[r] z_sub).2.2
          (mem_preimageInCompact_iff.mpr ⟨(f_sub^[r] z_sub).2.1, 0, by simpa using hS⟩)
      rw [hf_sub_iter] at hfr_ns
      exact continuousAt_piecewiseContraction_of_notMem_singularSet hk hΦ.isHyperbolicIFS ha hfr_ns
    exact ⟨q, p, hp, z, hz_per, hcont,
      fun y ⟨y_sub, hyC, hy_eq⟩ ↦ hy_eq ▸ (htend_comp y_sub hyC).2⟩
  rw [isAsymptoticallyPeriodic_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · refine finite_setOf_isPeriodicOrbit_iff.mpr ?_
    let perSub : Function.periodicPts f → ↥(K \ Q) := fun y ↦
      ⟨y.1, periodicPt_mem_attractingInterval_diff_preimageInCompact hk hΦ.isHyperbolicIFS
        hr_pos ha hns y.2⟩
    let compOfPer : Function.periodicPts f →
        Set.range (connectedComponent : ↥(K \ Q) → Set ↥(K \ Q)) :=
      fun y ↦ ⟨connectedComponent (perSub y), ⟨perSub y, rfl⟩⟩
    have : Finite (Set.range (connectedComponent : ↥(K \ Q) → Set ↥(K \ Q))) := hfin_comp.to_subtype
    refine Finite.of_injective compOfPer fun y₁ y₂ heq ↦ ?_
    ext
    have hcomp12 : connectedComponent (perSub y₁) = connectedComponent (perSub y₂) :=
      Subtype.ext_iff.mp heq
    obtain ⟨p₁, hp₁, hyp₁⟩ := y₁.2
    obtain ⟨p₂, hp₂, hyp₂⟩ := y₂.2
    let P := p₁ * p₂
    have hP : 1 ≤ P := Nat.mul_pos hp₁ hp₂
    obtain ⟨ωP, hωP_eq, _⟩ :=
      iterate_on_component_eq_wordMap hk ha (fun _ ↦ rfl) hf_sub_cont P (perSub y₁)
    have hcwP := contractingWith_wordMap hP hΦ.isHyperbolicIFS ωP
    have hfix₁ : wordMap Φ ωP y₁.1 = y₁.1 := by
      dsimp [P, f] at hyp₁ ⊢
      rw [← hωP_eq y₁.1 ⟨perSub y₁, mem_connectedComponent, rfl⟩]
      have h := (hyp₁.const_mul p₂).eq
      rwa [Nat.mul_comm] at h
    have hfix₂ : wordMap Φ ωP y₂.1 = y₂.1 := by
      dsimp [P, f] at hyp₂ ⊢
      rw [← hωP_eq y₂.1 ⟨perSub y₂, hcomp12 ▸ mem_connectedComponent, rfl⟩]
      exact (hyp₂.const_mul p₁).eq
    exact (eq_branchFixedPt_of_isFixedPt ⟨_, hcwP⟩ hfix₁).trans
      (eq_branchFixedPt_of_isFixedPt ⟨_, hcwP⟩ hfix₂).symm
  · obtain ⟨m, hmK⟩ := exists_iterate_mem_attractingInterval hk hΦ.isHyperbolicIFS hr_pos a x
    have hex_KQ : ∃ q₀ : ℕ, f^[q₀] x ∈ K \ Q := by
      by_cases hmQ : f^[m] x ∈ Q
      · obtain ⟨r, hrQ⟩ := exists_iterate_notMem_preimageInCompact hk ha hns hfin hmQ
        refine ⟨r + m, ?_, ?_⟩
        · rw [Function.iterate_add_apply]
          exact iterate_piecewiseContraction_mapsTo_attractingInterval hk hΦ.isHyperbolicIFS a r hmK
        · dsimp [Q]
          rw [Function.iterate_add_apply]
          exact hrQ
      · exact ⟨m, hmK, hmQ⟩
    obtain ⟨q₀, hq₀KQ⟩ := hex_KQ
    let x₀ : ↥(K \ Q) := ⟨f^[q₀] x, hq₀KQ⟩
    obtain ⟨q, p, hp, z, hz_per, hcont, htend⟩ := hper_orbit x₀
    have hfqJ : f^[q + q₀] x ∈ Subtype.val '' connectedComponent (f_sub^[q] x₀) :=
      ⟨f_sub^[q] x₀, mem_connectedComponent, by rw [hf_sub_iter, ← Function.iterate_add_apply]⟩
    have htend' : Tendsto (fun n : ℕ ↦ f^[n * p + (q + q₀)] x) atTop (nhds z) := by
      simpa only [Function.iterate_add_apply] using htend (f^[q + q₀] x) hfqJ
    exact isPeriodicOrbit_iff.mpr ⟨z, Function.mk_mem_periodicPts hp hz_per,
      omegaLimitPt_eq_orbit_of_tendsto_mod hp hz_per htend' hcont⟩

end MainTheorem

/-! ### 3. Concrete Non-Degenerate Witness on `Dynamics.halfContractionIFS` -/

section ConcreteWitness

private lemma halfContractionIFS_lt_three (i : Fin 2) {x : ℝ} (hx : x ≤ 3) :
    Dynamics.halfContractionIFS i x < 3 := by
  fin_cases i <;> simp [Dynamics.halfContractionIFS_apply] <;> linarith

private lemma wordMap_halfContractionIFS_lt_three {n : ℕ} (hn : 1 ≤ n) (ω : Fin n → Fin 2)
    {x : ℝ} (hx : x ≤ 3) :
    wordMap Dynamics.halfContractionIFS ω x < 3 := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      rw [wordMap_one]
      exact halfContractionIFS_lt_three (ω 0) hx
    | succ m ih =>
      rw [wordMap_succ_last]
      exact halfContractionIFS_lt_three (ω (Fin.last (m + 1)))
        ((ih (by omega) (ω ∘ Fin.castSucc)).le)

/-- For `Dynamics.halfContractionIFS` with breakpoint $a = ![3]$, no word maps $3$ back to $3$,
so there are no singular connections. -/
theorem not_hasSingularConnection_halfContractionIFS_three :
    ¬ HasSingularConnection Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ) := by
  rw [hasSingularConnection_iff_exists_eq]
  rintro ⟨n, hn, ω, i, j, hij⟩
  fin_cases i
  fin_cases j
  change wordMap Dynamics.halfContractionIFS ω 3 = 3 at hij
  have hlt := wordMap_halfContractionIFS_lt_three hn ω (le_rfl : (3 : ℝ) ≤ 3)
  linarith

private lemma three_mem_omegaSimplex : (![3] : Fin (2 - 1) → ℝ) ∈ omegaSimplex 2 := by
  rw [mem_omegaSimplex_iff]
  intro i j hij
  fin_cases i
  fin_cases j
  exact absurd hij (lt_irrefl _)

private lemma two_le_ifsRadius_halfContractionIFS :
    2 ≤ ifsRadius Dynamics.halfContractionIFS := by
  have hhyp := isInjectiveIFS_halfContractionIFS.isHyperbolicIFS
  have hcw1 := isHyperbolicIFS_iff_forall_exists_contractingWith.mp hhyp 1
  have hfix1 : Dynamics.halfContractionIFS 1 2 = 2 := by
    simp [Dynamics.halfContractionIFS_apply]
    norm_num
  have hbf1 : branchFixedPt (Dynamics.halfContractionIFS 1) = 2 :=
    (eq_branchFixedPt_of_isFixedPt hcw1 hfix1).symm
  have hmax : (2 : ℝ) ≤ ifsMaxFixedNorm Dynamics.halfContractionIFS := by
    have hle := abs_branchFixedPt_le_ifsMaxFixedNorm Dynamics.halfContractionIFS 1
    rw [hbf1] at hle
    simpa using hle
  have hlam0 : 0 ≤ ifsLambda Dynamics.halfContractionIFS :=
    ifsLambda_nonneg Dynamics.halfContractionIFS
  have hlam1 : ifsLambda Dynamics.halfContractionIFS < 1 := ifsLambda_lt_one hhyp
  have hfac : (1 : ℝ) ≤
      (1 + ifsLambda Dynamics.halfContractionIFS) / (1 - ifsLambda Dynamics.halfContractionIFS) :=
    (one_le_div (by linarith)).mpr (by linarith)
  rw [ifsRadius_def]
  nlinarith

private lemma three_mem_attractingInterval_halfContractionIFS :
    (3 : ℝ) ∈ attractingInterval Dynamics.halfContractionIFS := by
  rw [mem_attractingInterval_iff_abs_le]
  have hr := two_le_ifsRadius_halfContractionIFS
  norm_num
  linarith

private lemma three_mem_preimageInCompact_halfContractionIFS :
    (3 : ℝ) ∈ preimageInCompact Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ) := by
  refine mem_preimageInCompact_iff.mpr ⟨three_mem_attractingInterval_halfContractionIFS, 0, ?_⟩
  rw [preimageLevel_zero, mem_singularSet_iff]
  exact ⟨0, rfl⟩

private lemma piecewiseContraction_halfContractionIFS_three_of_lt {x : ℝ} (hx : x < 3) :
    piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ) x = x / 2 := by
  have hx' : x < (![3] : Fin (2 - 1) → ℝ) ⟨0, by omega⟩ := by simpa using hx
  rw [piecewiseContraction_of_lt_first (by omega : 2 ≤ 2) Dynamics.halfContractionIFS
    three_mem_omegaSimplex hx']
  simp [Dynamics.halfContractionIFS_apply]
  ring

private lemma piecewiseContraction_halfContractionIFS_three_of_ge {x : ℝ} (hx : 3 ≤ x) :
    piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ) x = x / 2 + 1 := by
  have hx' : (![3] : Fin (2 - 1) → ℝ) ⟨2 - 2, by omega⟩ ≤ x := by simpa using hx
  rw [piecewiseContraction_of_last_le (by omega : 2 ≤ 2) Dynamics.halfContractionIFS
    three_mem_omegaSimplex hx']
  simp [Dynamics.halfContractionIFS_apply]
  ring

private lemma iterate_halfContractionIFS_three_lt_three (r : ℕ) {y : ℝ} (hy : y < 3) :
    (piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ))^[r] y < 3 := by
  induction r with
  | zero => exact hy
  | succ r ih =>
    rw [Function.iterate_succ_apply', piecewiseContraction_halfContractionIFS_three_of_lt ih]
    linarith

private lemma eq_two_add_two_pow_of_iterate_eq_three {m : ℕ} {x : ℝ}
    (h : (piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ))^[m] x = 3) :
    x = 2 + (2 : ℝ) ^ m := by
  induction m generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    norm_num [h]
  | succ m ih =>
    rw [Function.iterate_succ_apply] at h
    have hx_ge : 3 ≤ x := by
      by_contra! hx_lt
      have hf_lt : piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) →
        ℝ) x < 3 := by
        rw [piecewiseContraction_halfContractionIFS_three_of_lt hx_lt]
        linarith
      have hlt := iterate_halfContractionIFS_three_lt_three m hf_lt
      linarith
    have hfx : piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ) x =
        x / 2 + 1 := piecewiseContraction_halfContractionIFS_three_of_ge hx_ge
    rw [hfx] at h
    have ihm := ih h
    calc x = 2 * (x / 2 + 1) - 2 := by ring
      _ = 2 * (2 + (2 : ℝ) ^ m) - 2 := by rw [ihm]
      _ = 2 + (2 : ℝ) ^ (m + 1) := by rw [pow_succ']; ring

private lemma nat_add_one_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    rw [pow_succ']
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

private lemma finite_preimageInCompact_halfContractionIFS_three :
    (preimageInCompact Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ)).Finite := by
  let N := Nat.ceil (2 * ifsRadius Dynamics.halfContractionIFS) + 1
  refine ((Finset.range N).image (fun m : ℕ ↦ 2 + (2 : ℝ) ^ m)).finite_toSet.subset ?_
  intro x hx
  obtain ⟨hxK, m, hxm⟩ := mem_preimageInCompact_iff.mp hx
  rw [mem_preimageLevel_iff, mem_singularSet_iff] at hxm
  obtain ⟨j, hj⟩ := hxm
  fin_cases j
  change (3 : ℝ) =
    (piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ))^[m] x at hj
  have hx_eq : x = 2 + (2 : ℝ) ^ m := eq_two_add_two_pow_of_iterate_eq_three hj.symm
  have hx_abs : |x| ≤ 2 * ifsRadius Dynamics.halfContractionIFS :=
    mem_attractingInterval_iff_abs_le.mp hxK
  have hx_pos : 0 < x := by
    rw [hx_eq]
    positivity
  have hm_le : (m : ℝ) ≤ 2 * ifsRadius Dynamics.halfContractionIFS := by
    have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := nat_add_one_le_two_pow m
    have h2 : |x| = x := abs_of_pos hx_pos
    linarith
  have hm_lt : m < N :=
    Nat.lt_succ_of_le (Nat.cast_le.mp (le_trans hm_le (Nat.le_ceil _)))
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, hx_eq.symm⟩)

/-- Concrete intended-domain witness for Lemma 2.4 (`lem:finite`): on
`Dynamics.halfContractionIFS` with breakpoint $a = ![3]$, all hypotheses hold with a nonempty
finite singular preimage trace $Q_a \neq \emptyset$, and $f_{\Phi, a}$ is asymptotically
periodic. -/
theorem isAsymptoticallyPeriodic_halfContractionIFS_three :
    IsInjectiveIFS Dynamics.halfContractionIFS ∧
      (![3] : Fin (2 - 1) → ℝ) ∈ omegaSimplex 2 ∧
      ¬ HasSingularConnection Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ) ∧
      (preimageInCompact Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ)).Nonempty ∧
      (preimageInCompact Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ)).Finite ∧
      IsAsymptoticallyPeriodic
        (piecewiseContraction Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ)) :=
  ⟨isInjectiveIFS_halfContractionIFS,
    three_mem_omegaSimplex,
    not_hasSingularConnection_halfContractionIFS_three,
    ⟨3, three_mem_preimageInCompact_halfContractionIFS⟩,
    finite_preimageInCompact_halfContractionIFS_three,
    isAsymptoticallyPeriodic_of_finite_preimageInCompact (by omega)
      isInjectiveIFS_halfContractionIFS three_mem_omegaSimplex
      not_hasSingularConnection_halfContractionIFS_three
      finite_preimageInCompact_halfContractionIFS_three⟩

end ConcreteWitness

end Papers.arxiv_2211_14140
