module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergences of
   ergodic averages", arXiv:2211.06599, https://arxiv.org/abs/2211.06599. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06599.Defs
public import Papers.arxiv_2211_06599.ErgodicSurgery

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pointwise Limit of Automorphisms Modified on Pairwise Disjoint Sets

This module constructs the pointwise limit `T : X ≃ᵐ X` of a sequence of measure-preserving
measurable automorphisms `T_seq n` that differ only on pairwise disjoint measurable sets `Δ n`
(`arXiv:2211.06599`, lines 158–161) and proves that `T` preserves `μ` and inherits ergodicity
when finite-horizon Birkhoff averages converge on an exhausting family `U n` faster than the
bad-tube decay `M n * μ (⋃ k, Δ (n + k)) → 0`.

## Main declarations

- `Papers.«arxiv-2211.06599».exists_countable_piSystem_generating`: countable generating
  `π`-system on any countably generated measurable space.
- `Papers.«arxiv-2211.06599».exists_birkhoff_horizon_on_subset`: finite-horizon Birkhoff
  error bound on an ergodic invariant subset `U`.
- `Papers.«arxiv-2211.06599».limitMeasurableEquiv_of_pairwiseDisjoint`: pointwise limit
  automorphism `T : X ≃ᵐ X` of a disjointly perturbed sequence `T_seq n`.
- `Papers.«arxiv-2211.06599».measurePreserving_limitMeasurableEquiv_of_pairwiseDisjoint`:
  measure preservation of `limitMeasurableEquiv_of_pairwiseDisjoint`.
- `Papers.«arxiv-2211.06599».ergodic_limitMeasurableEquiv_of_pairwiseDisjoint`:
  ergodicity of `limitMeasurableEquiv_of_pairwiseDisjoint`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2211_06599

section PointwiseLimit

/-- On any countably generated measurable space, there exists a countable sequence of measurable
sets whose range is a `π`-system generating the `σ`-algebra. -/
theorem exists_countable_piSystem_generating
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    ∃ E : ℕ → Set X,
      (∀ m : ℕ, MeasurableSet (E m)) ∧
      IsPiSystem (Set.range E) ∧
      ‹MeasurableSpace X› = MeasurableSpace.generateFrom (Set.range E) := by
  obtain ⟨b, hb_cnt, hb_gen⟩ := ‹MeasurableSpace.CountablyGenerated X›.isCountablyGenerated
  rcases b.eq_empty_or_nonempty with rfl | hb_ne
  · exact ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ,
      by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _; exact ⟨0, by simp⟩,
      le_antisymm (by rw [hb_gen]; exact bot_le)
        (MeasurableSpace.generateFrom_le fun _ ⟨_, hm⟩ ↦ hm ▸ MeasurableSet.univ)⟩
  · obtain ⟨G, hG_range⟩ := hb_cnt.exists_eq_range hb_ne
    let P : Set (Set X) := Set.range fun s : Finset ℕ ↦ ⋂ i ∈ s, G i
    obtain ⟨E, hE_range⟩ := (Set.countable_range _ : P.Countable).exists_eq_range
      ⟨Set.univ, ⟨∅, by simp⟩⟩
    have hE_eq_P : Set.range E = P := hE_range.symm
    have hE_in_P : ∀ m : ℕ, E m ∈ P := fun m ↦ hE_eq_P ▸ mem_range_self m
    have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦ by
      rcases hE_in_P m with ⟨s, hs⟩; rw [← hs]
      exact MeasurableSet.biInter s.countable_toSet fun i _ ↦
        hb_gen ▸ MeasurableSpace.measurableSet_generateFrom (hG_range ▸ mem_range_self i)
    refine ⟨E, hE_meas, ?_, le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨m, hm⟩ ↦
      hm ▸ hE_meas m)⟩
    · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ _
      rcases hE_in_P m₁ with ⟨s₁, hs₁⟩; rcases hE_in_P m₂ with ⟨s₂, hs₂⟩
      obtain ⟨m₃, hm₃⟩ := show (⋂ i ∈ s₁ ∪ s₂, G i) ∈ Set.range E by
        rw [hE_eq_P]; exact ⟨s₁ ∪ s₂, rfl⟩
      exact ⟨m₃, by rw [hm₃, ← hs₁, ← hs₂]; ext x; simp [or_imp, forall_and]⟩
    · rw [hb_gen]; refine MeasurableSpace.generateFrom_mono fun A hAb ↦ ?_
      obtain ⟨i, rfl⟩ := hG_range ▸ hAb; rw [hE_eq_P]; exact ⟨{i}, by simp⟩

/-- Finite-horizon Birkhoff error control simultaneously for `E 0, …, E n` on an ergodic
invariant subset `U` (`arXiv:2211.06599`, lines 122–126 and 151–154). -/
theorem exists_birkhoff_horizon_on_subset
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (_hT : MeasurePreserving T μ μ)
    {U : Set X} (hUm : MeasurableSet U) (hU_img : T '' U = U)
    (hU_erg : Ergodic (MapsTo.restrict T U U (mapsTo_of_image_eq hU_img))
      (μ.comap (Subtype.val : U → X)))
    (E : ℕ → Set X) (hEm : ∀ m : ℕ, MeasurableSet (E m))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧
      (0 < μ U → ∀ m ≤ n,
        μ {x ∈ U | ε ≤ |ergodicAverage T ((E m).indicator 1) M x -
          (μ.real (E m ∩ U) / μ.real U)|} < ENNReal.ofReal ε) := by
  by_cases hU0 : μ U = 0
  · exact ⟨1, le_rfl, fun hpos ↦ (hU0 ▸ hpos).false.elim⟩
  have hU_pos : 0 < μ U := pos_iff_ne_zero.mpr hU0
  have hU_ne_top : μ U ≠ ⊤ := measure_ne_top μ U
  let μ_U : Measure U := μ.comap (Subtype.val : U → X)
  have hemb_U := MeasurableEmbedding.subtype_coe hUm
  let ν_U : Measure U := (μ U)⁻¹ • μ_U
  have : IsProbabilityMeasure ν_U := ⟨by
    dsimp only [ν_U, μ_U]; rw [smul_apply, hemb_U.comap_apply, Set.image_univ, Subtype.range_val,
      smul_eq_mul, ENNReal.inv_mul_cancel hU_pos.ne' hU_ne_top]⟩
  let T_U : U ≃ᵐ U := restrictMeasurableEquiv T hU_img
  have hT_U_erg : Ergodic T_U ν_U := ergodic_smul_measure hU_erg _
  let ε' : ℝ := min ε (ε / 2)
  have hev_m : ∀ m ∈ Finset.Iic n, ∀ᶠ M in atTop,
      μ {x ∈ U | ε ≤ |ergodicAverage T ((E m).indicator 1) M x -
        (μ.real (E m ∩ U) / μ.real U)|} < ENNReal.ofReal ε := by
    intro m _; let A_m : Set U := (Subtype.val : U → X) ⁻¹' (E m)
    have hAm_m : MeasurableSet A_m := (hEm m).preimage hemb_U.measurable
    have hreal_Am : ν_U.real A_m = μ.real (E m ∩ U) / μ.real U := by
      have himg_m : (Subtype.val : U → X) '' A_m = E m ∩ U := by
        ext x; simp only [A_m, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
          mem_preimage, mem_inter_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      dsimp only [Measure.real, ν_U, μ_U]
      rw [smul_apply, hemb_U.comap_apply, himg_m, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, div_eq_inv_mul]
    filter_upwards [tendsto_measure_ergodicAverage_indicator hT_U_erg hAm_m MeasurableSet.univ
      (lt_min hε (by linarith) : 0 < ε')] with M hM_lt
    have havg_eq : ∀ u : U,
        ergodicAverage T_U (A_m.indicator 1) M u = ergodicAverage T ((E m).indicator 1) M u.1 := by
      intro u; rw [ergodicAverage_apply, ergodicAverage_apply]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← restrictMeasurableEquiv_iterate_val T hU_img i u]; rfl
    let G_U : Set U :=
      {u ∈ Set.univ | |ergodicAverage T_U (A_m.indicator 1) M u - ν_U.real A_m| < ε'}
    let B_U : Set U := {u : U | ε' ≤ |ergodicAverage T_U (A_m.indicator 1) M u - ν_U.real A_m|}
    have hG_m : MeasurableSet G_U := MeasurableSet.univ.inter
      (measurableSet_lt ((measurable_ergodicAverage hT_U_erg.toMeasurePreserving.measurable
        (measurable_const.indicator hAm_m) M).sub measurable_const).norm measurable_const)
    have hBU_lt : ν_U B_U < ENNReal.ofReal ε' := by
      have huniv : ν_U G_U + ν_U B_U = 1 := by
        rw [← show G_Uᶜ = B_U by ext u; simp [G_U, B_U], prob_compl_eq_one_sub hG_m,
          add_tsub_cancel_of_le prob_le_one]
      rw [measure_univ, ← huniv] at hM_lt
      exact (ENNReal.add_lt_add_iff_left (measure_ne_top ν_U G_U)).mp hM_lt
    have hbad_sub : {x ∈ U | ε ≤ |ergodicAverage T ((E m).indicator 1) M x -
        (μ.real (E m ∩ U) / μ.real U)|} ⊆ (Subtype.val : U → X) '' B_U := by
      rintro x ⟨hxU, hge⟩; refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      simp only [B_U, mem_ofPred_eq, havg_eq, hreal_Am]; exact (min_le_left _ _).trans hge
    have hbad_le : μ ((Subtype.val : U → X) '' B_U) ≤ ENNReal.ofReal (ε / 2) := by
      rw [← hemb_U.comap_apply, show μ_U B_U = μ U * ν_U B_U by
        dsimp only [ν_U]; rw [smul_apply, smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel hU_pos.ne' hU_ne_top, one_mul]]
      exact (mul_le_mul' prob_le_one hBU_lt.le).trans
        (by rw [one_mul]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
    exact lt_of_le_of_lt ((measure_mono hbad_sub).trans hbad_le)
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
  obtain ⟨M, hMall⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and ((Filter.eventually_all_finset (Finset.Iic n)).mpr hev_m))
  exact ⟨M, (hMall M le_rfl).1, fun _ m hm ↦ (hMall M le_rfl).2 m (Finset.mem_Iic.mpr hm)⟩

private lemma image_eq_of_eq_on_compl {X : Type*} (e₁ e₂ : X ≃ X) {S : Set X}
    (hagree : ∀ x, x ∉ S → e₂ x = e₁ x) : e₂ '' S = e₁ '' S := by
  ext y; have hiff : e₁.symm y ∉ S ↔ e₂.symm y ∉ S :=
    ⟨fun h1 ↦ by
      rw [show e₂.symm y = e₁.symm y from
        (congrArg e₂.symm ((hagree _ h1).trans (e₁.apply_symm_apply y)).symm).trans
          (e₂.symm_apply_apply _)]; exact h1,
     fun h2 ↦ by
      rw [show e₁.symm y = e₂.symm y from
        (congrArg e₁.symm ((hagree _ h2).symm.trans (e₂.apply_symm_apply y)).symm).trans
          (e₁.symm_apply_apply _)]; exact h2⟩
  exact ⟨fun ⟨_, hx, hxy⟩ ↦ ⟨e₁.symm y, by_contra fun hn ↦ hiff.mp hn
      (by rwa [← hxy, e₂.symm_apply_apply]), e₁.apply_symm_apply y⟩,
    fun ⟨_, hx, hxy⟩ ↦ ⟨e₂.symm y, by_contra fun hn ↦ hiff.mpr hn
      (by rwa [← hxy, e₁.symm_apply_apply]), e₂.apply_symm_apply y⟩⟩

private lemma exists_stabilize_of_pairwiseDisjoint {X : Type*}
    (f : ℕ → X → X) (D : ℕ → Set X) (hD_disj : Pairwise (Disjoint on D))
    (hf_agree : ∀ n z, z ∉ D n → f (n + 1) z = f n z) (z : X) :
    ∃ N : ℕ, ∀ n ≥ N, f n z = f N z := by
  by_cases hz : ∃ n₀ : ℕ, z ∈ D n₀
  · obtain ⟨n₀, hn₀⟩ := hz; refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      exact (hf_agree k z fun hzk ↦
        Set.disjoint_left.mp (hD_disj (by omega : n₀ ≠ k)) hn₀ hzk).trans ih
  · refine ⟨0, fun n _ ↦ ?_⟩
    induction n with
    | zero => rfl
    | succ k ih => exact (hf_agree k z fun hzk ↦ hz ⟨k, hzk⟩).trans (ih (Nat.zero_le k))

/-- Pointwise limit `T : X ≃ᵐ X` of a sequence of measurable equivalences `T_seq n` that differ
only on pairwise disjoint measurable sets `Δ n`. -/
noncomputable def limitMeasurableEquiv_of_pairwiseDisjoint
    {X : Type*} [MeasurableSpace X]
    (T_seq : ℕ → (X ≃ᵐ X)) (Δ : ℕ → Set X)
    (_hΔm : ∀ n : ℕ, MeasurableSet (Δ n))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hagree : ∀ (n : ℕ) (x : X), x ∉ Δ n → T_seq (n + 1) x = T_seq n x) :
    X ≃ᵐ X := by
  classical
  let Δ' : ℕ → Set X := fun n ↦ T_seq n '' Δ n
  have hΔ'_succ : ∀ n : ℕ, T_seq (n + 1) '' Δ n = Δ' n :=
    fun n ↦ image_eq_of_eq_on_compl (T_seq n).toEquiv (T_seq (n + 1)).toEquiv (hagree n)
  have hΔ'_disj : Pairwise (Disjoint on Δ') := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have himg_j : T_seq j '' Δ i = Δ' i := by
      rw [← hΔ'_succ i]; ext y; simp only [mem_image]
      have hconst : ∀ k ≥ i + 1, ∀ x ∈ Δ i, T_seq k x = T_seq (i + 1) x := by
        intro k hk; induction k, hk using Nat.le_induction with
        | base => intro _ _; rfl
        | succ m _ ih =>
          intro x hx; exact (hagree m x fun hxm ↦
            Set.disjoint_left.mp (hΔ_disj (by omega : i ≠ m)) hx hxm).trans (ih x hx)
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hconst j (Nat.succ_le_of_lt hlt) x hx) ▸ hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hconst j (Nat.succ_le_of_lt hlt) x hx).symm ▸ hxy⟩⟩
    change Disjoint (Δ' i) (Δ' j); rw [← himg_j]
    exact Set.disjoint_image_of_injective (T_seq j).injective (hΔ_disj hij)
  have hsymm_agree : ∀ (n : ℕ) (y : X), y ∉ Δ' n → (T_seq (n + 1)).symm y = (T_seq n).symm y := by
    intro n y hy
    have hnotΔ : (T_seq (n + 1)).symm y ∉ Δ n := fun hm ↦
      (hΔ'_succ n ▸ hy) ⟨(T_seq (n + 1)).symm y, hm, (T_seq (n + 1)).apply_symm_apply y⟩
    have heq : T_seq n ((T_seq (n + 1)).symm y) = y :=
      (hagree n _ hnotΔ).symm.trans ((T_seq (n + 1)).apply_symm_apply y)
    rw [← (T_seq n).symm_apply_apply ((T_seq (n + 1)).symm y), heq]
  have hex_fwd := exists_stabilize_of_pairwiseDisjoint (fun n ↦ T_seq n) Δ hΔ_disj hagree
  have hex_bwd :=
    exists_stabilize_of_pairwiseDisjoint (fun n ↦ (T_seq n).symm) Δ' hΔ'_disj hsymm_agree
  let T_lim : X → X := fun x ↦ T_seq (Nat.find (hex_fwd x)) x
  let T_inv : X → X := fun y ↦ (T_seq (Nat.find (hex_bwd y))).symm y
  have hT_lim_ev : ∀ x : X, ∀ᶠ n in atTop, T_seq n x = T_lim x := fun x ↦
    eventually_atTop.mpr ⟨Nat.find (hex_fwd x), Nat.find_spec (hex_fwd x)⟩
  have hT_inv_ev : ∀ y : X, ∀ᶠ n in atTop, (T_seq n).symm y = T_inv y := fun y ↦
    eventually_atTop.mpr ⟨Nat.find (hex_bwd y), Nat.find_spec (hex_bwd y)⟩
  have hmeas_lim : ∀ (g : X → X) (seq : ℕ → X → X),
      (∀ n, Measurable (seq n)) → (∀ z, ∀ᶠ n in atTop, seq n z = g z) → Measurable g := by
    intro g seq hseq hev s hs
    have hpre : g ⁻¹' s = ⋃ N : ℕ, ⋂ n ≥ N, (seq n) ⁻¹' s := by
      ext z; simp only [mem_preimage, mem_iUnion, mem_iInter]
      refine ⟨fun hz ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
      · obtain ⟨N, hN⟩ := eventually_atTop.mp (hev z); exact ⟨N, fun n hn ↦ by rwa [hN n hn]⟩
      · obtain ⟨M, hM⟩ := eventually_atTop.mp (hev z)
        rw [← hM (max N M) (le_max_right _ _)]; exact hN _ (le_max_left _ _)
    rw [hpre]; exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun (_ : N ≤ n) ↦ hseq n hs
  exact
    { toFun := T_lim, invFun := T_inv
      left_inv := fun x ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((hT_lim_ev x).and (hT_inv_ev (T_lim x)))
        obtain ⟨h1, h2⟩ := hN N le_rfl; rw [← h2, ← h1, (T_seq N).symm_apply_apply]
      right_inv := fun y ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((hT_inv_ev y).and (hT_lim_ev (T_inv y)))
        obtain ⟨h1, h2⟩ := hN N le_rfl; rw [← h2, ← h1, (T_seq N).apply_symm_apply]
      measurable_toFun := hmeas_lim T_lim (fun n ↦ T_seq n) (fun n ↦ (T_seq n).measurable) hT_lim_ev
      measurable_invFun :=
        hmeas_lim T_inv (fun n ↦ (T_seq n).symm) (fun n ↦ (T_seq n).symm.measurable) hT_inv_ev }

lemma limitMeasurableEquiv_of_pairwiseDisjoint_apply_of_forall_notMem
    {X : Type*} [MeasurableSpace X]
    (T_seq : ℕ → (X ≃ᵐ X)) (Δ : ℕ → Set X)
    (hΔm : ∀ n : ℕ, MeasurableSet (Δ n))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hagree : ∀ (n : ℕ) (x : X), x ∉ Δ n → T_seq (n + 1) x = T_seq n x)
    {N : ℕ} {x : X} (havoid : ∀ k ≥ N, x ∉ Δ k) :
    limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree x = T_seq N x := by
  classical
  have hconst : ∀ n ≥ N, T_seq n x = T_seq N x := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rfl | succ k hk ih => exact (hagree k x (havoid k hk)).trans ih
  let hex := exists_stabilize_of_pairwiseDisjoint (fun n ↦ T_seq n) Δ hΔ_disj hagree x
  change T_seq (Nat.find hex) x = T_seq N x
  rw [← Nat.find_spec hex (max N (Nat.find hex)) (le_max_right _ _),
    hconst (max N (Nat.find hex)) (le_max_left _ _)]

/-- Measure preservation of the pointwise limit `limitMeasurableEquiv_of_pairwiseDisjoint` on any
finite measure space. -/
theorem measurePreserving_limitMeasurableEquiv_of_pairwiseDisjoint
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (T_seq : ℕ → (X ≃ᵐ X)) (Δ : ℕ → Set X)
    (hΔm : ∀ n : ℕ, MeasurableSet (Δ n))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hagree : ∀ (n : ℕ) (x : X), x ∉ Δ n → T_seq (n + 1) x = T_seq n x)
    (hT_mp : ∀ n : ℕ, MeasurePreserving (T_seq n) μ μ) :
    MeasurePreserving
      (limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree) μ μ := by
  classical
  let T := limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree
  refine ⟨T.measurable, ?_⟩; ext s hs
  rw [Measure.map_apply T.measurable hs]
  let R : ℕ → Set X := fun n ↦ ⋃ k : ℕ, Δ (n + k)
  have hRm : ∀ n : ℕ, MeasurableSet (R n) := fun n ↦ MeasurableSet.iUnion fun k ↦ hΔm (n + k)
  have hR_anti : Antitone R := fun m n hmn x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨k, hxk⟩
    exact mem_iUnion.mpr ⟨(n - m) + k, by rwa [show m + ((n - m) + k) = n + k by omega]⟩
  have hR_empty : (⋂ n : ℕ, R n) = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : ∃ n₀ : ℕ, x ∈ Δ n₀
    · obtain ⟨n₀, hn₀⟩ := hx; refine ⟨n₀ + 1, fun hmem ↦ ?_⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hmem
      exact Set.disjoint_left.mp (hΔ_disj (by omega : n₀ ≠ n₀ + 1 + k)) hn₀ hxk
    · exact ⟨0, fun hmem ↦ by
        obtain ⟨k, hxk⟩ := mem_iUnion.mp hmem; exact hx ⟨k, by simpa using hxk⟩⟩
  have hR_tendsto : Tendsto (fun n ↦ μ (R n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hRm n).nullMeasurableSet) hR_anti
      ⟨0, measure_ne_top μ _⟩
    rwa [hR_empty, measure_empty] at ht
  have hbound : ∀ n : ℕ, μ (T ⁻¹' s) ≤ μ s + μ (R n) ∧ μ s ≤ μ (T ⁻¹' s) + μ (R n) := fun n ↦ by
    have hagree_n : ∀ x ∉ R n, T x = T_seq n x := fun x hxR ↦
      limitMeasurableEquiv_of_pairwiseDisjoint_apply_of_forall_notMem T_seq Δ hΔm hΔ_disj hagree
        fun k hk hxk ↦ hxR (mem_iUnion.mpr ⟨k - n, by rwa [Nat.add_sub_of_le hk]⟩)
    have hmp_n : μ ((T_seq n) ⁻¹' s) = μ s := (hT_mp n).measure_preimage hs.nullMeasurableSet
    have hsub1 : T ⁻¹' s ⊆ (T_seq n) ⁻¹' s ∪ R n := fun x hx ↦
      if hxR : x ∈ R n then Or.inr hxR else Or.inl (by
        rw [mem_preimage, ← hagree_n x hxR]; exact hx)
    have hsub2 : (T_seq n) ⁻¹' s ⊆ T ⁻¹' s ∪ R n := fun x hx ↦
      if hxR : x ∈ R n then Or.inr hxR else Or.inl (by
        rw [mem_preimage, hagree_n x hxR]; exact hx)
    exact ⟨(measure_mono hsub1).trans ((measure_union_le _ _).trans (by rw [hmp_n])),
      hmp_n ▸ (measure_mono hsub2).trans (measure_union_le _ _)⟩
  exact le_antisymm
    (ge_of_tendsto' (by simpa using tendsto_const_nhds.add hR_tendsto) fun n ↦ (hbound n).1)
    (ge_of_tendsto' (by simpa using tendsto_const_nhds.add hR_tendsto) fun n ↦ (hbound n).2)

private theorem ergodic_of_approx_birkhoff
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT_mp_lim : MeasurePreserving T μ μ)
    (T_seq : ℕ → (X ≃ᵐ X)) (Δ : ℕ → Set X)
    (hΔm : ∀ n : ℕ, MeasurableSet (Δ n))
    (hT_agree : ∀ (n : ℕ) (x : X), (∀ k ≥ n, x ∉ Δ k) → T x = T_seq n x)
    (hT_mp : ∀ n : ℕ, MeasurePreserving (T_seq n) μ μ)
    (U : ℕ → Set X) (hUm : ∀ n : ℕ, MeasurableSet (U n))
    (hU_mono : Monotone U) (hU_union : (⋃ n : ℕ, U n) = Set.univ)
    (E : ℕ → Set X) (hEm : ∀ m : ℕ, MeasurableSet (E m))
    (hE_pi : IsPiSystem (Set.range E))
    (hE_gen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom (Set.range E))
    (M : ℕ → ℕ) (hM_pos : ∀ n : ℕ, 1 ≤ M n)
    (hM_birkhoff : ∀ (n m : ℕ), m ≤ n → 0 < μ (U n) →
      μ {x ∈ U n | (1 / ((n + 1 : ℕ) : ℝ)) ≤
        |ergodicAverage (T_seq n) ((E m).indicator 1) (M n) x -
          (μ.real (E m ∩ U n) / μ.real (U n))|} <
        ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)))
    (hM_decay : Tendsto (fun n : ℕ ↦ (M n : ℝ) * (μ (⋃ k : ℕ, Δ (n + k))).toReal)
      atTop (𝓝 0)) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT_mp_lim fun {B} hBm hB_inv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  have hU_tendsto : Tendsto (fun n ↦ μ (U n)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hU_mono; rwa [hU_union, measure_univ] at ht
  have hU_real_tendsto : Tendsto (fun n ↦ μ.real (U n)) atTop (𝓝 1) :=
    (ENNReal.continuousAt_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hU_tendsto
  have hU_pos_ev : ∀ᶠ n in atTop, 0 < μ (U n) := (tendsto_order.mp hU_tendsto).1 0 zero_lt_one
  have hB_prod : ∀ m : ℕ, μ (B ∩ E m) = μ B * μ (E m) := by
    intro m; let Em := E m; have hEmm : MeasurableSet Em := hEm m
    have hB_iter_inv : ∀ i : ℕ, (T : X → X)^[i] ⁻¹' B = B := fun i ↦ by
      induction i with | zero => rfl | succ k ih => rw [iterate_succ', preimage_comp, hB_inv, ih]
    have hint_exact : ∀ n : ℕ,
        ∫ x in B, ergodicAverage T (Em.indicator 1) (M n) x ∂μ = μ.real (B ∩ Em) := fun n ↦ by
      have hM_ne : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM_pos n; omega)
      have hterm : ∀ i : ℕ,
          ∫ x in B, Em.indicator (1 : X → ℝ) ((T : X → X)^[i] x) ∂μ = μ.real (B ∩ Em) := fun i ↦ by
        let eTi : X ≃ᵐ X := Nat.rec (MeasurableEquiv.refl X) (fun _ e ↦ e.trans T) i
        have heTi : (eTi : X → X) = (T : X → X)^[i] := by
          induction i with | zero => rfl | succ k ih => ext x; simp [eTi, ih, iterate_succ_apply']
        have hind_eq : B.indicator (fun x ↦ Em.indicator (1 : X → ℝ) ((T : X → X)^[i] x)) =
            fun x ↦ (B ∩ Em).indicator (1 : X → ℝ) ((T : X → X)^[i] x) := by
          ext x; have hmem : x ∈ B ↔ (T : X → X)^[i] x ∈ B := by rw [← mem_preimage, hB_iter_inv i]
          by_cases hxB : x ∈ B
          · by_cases hxE : (T : X → X)^[i] x ∈ Em <;> simp [hxB, hmem.mp hxB, hxE]
          · simp [hxB, show (T : X → X)^[i] x ∉ B from fun h ↦ hxB (hmem.mpr h)]
        rw [← integral_indicator hBm, hind_eq,
          (hT_mp_lim.iterate i).integral_comp (heTi ▸ eTi.measurableEmbedding)
            ((B ∩ Em).indicator (1 : X → ℝ)),
          integral_indicator (hBm.inter hEmm)]
        simp [Measure.real]
      have hterm_int : ∀ i : ℕ,
          IntegrableOn (fun x ↦ Em.indicator (1 : X → ℝ) ((T : X → X)^[i] x)) B μ := fun i ↦
        Measure.integrableOn_of_bounded (measure_ne_top μ B)
          (((measurable_const.indicator hEmm).comp
            (hT_mp_lim.measurable.iterate i)).aestronglyMeasurable) (M := 1)
          (Eventually.of_forall fun x ↦ by by_cases hx : (T : X → X)^[i] x ∈ Em <;> simp [hx])
      simp_rw [ergodicAverage_apply]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int i]
      simp [hterm, Nat.card_Icc, hM_ne]
    let c : ℕ → ℝ := fun n ↦ μ.real (Em ∩ U n) / μ.real (U n)
    have hc_tendsto : Tendsto c atTop (𝓝 (μ.real Em)) := by
      have hEU_tendsto : Tendsto (fun n ↦ μ.real (Em ∩ U n)) atTop (𝓝 (μ.real Em)) := by
        have ht := tendsto_measure_iUnion_atTop (μ := μ)
          (fun _ _ hij ↦ inter_subset_inter_right Em (hU_mono hij))
        rw [show (⋃ n : ℕ, Em ∩ U n) = Em by rw [← inter_iUnion, hU_union, inter_univ]] at ht
        exact (ENNReal.continuousAt_toReal (measure_ne_top μ Em)).tendsto.comp ht
      have hdiv := hEU_tendsto.div hU_real_tendsto one_ne_zero; rwa [div_one] at hdiv
    have hL1_tendsto : Tendsto (fun n ↦
        ∫ x, |ergodicAverage T (Em.indicator 1) (M n) x - c n| ∂μ) atTop (𝓝 0) := by
      let R : ℕ → Set X := fun n ↦ ⋃ k : ℕ, Δ (n + k)
      have hRm : ∀ n : ℕ, MeasurableSet (R n) := fun n ↦ MeasurableSet.iUnion fun k ↦ hΔm (n + k)
      let err : ℕ → ℝ := fun n ↦ (1 / ((n + 1 : ℕ) : ℝ)) +
        2 * (μ.real (U n)ᶜ + (1 / ((n + 1 : ℕ) : ℝ)) + (M n : ℝ) * (μ (R n)).toReal)
      have herr_tendsto : Tendsto err atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
        have hUc : Tendsto (fun n ↦ μ.real (U n)ᶜ) atTop (𝓝 0) := by
          rw [show (fun n : ℕ ↦ μ.real (U n)ᶜ) = fun n ↦ 1 - μ.real (U n) from funext fun n ↦ by
            dsimp only [Measure.real]; rw [prob_compl_eq_one_sub (hUm n),
              ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hU_real_tendsto
        simpa [err] using h1.add (tendsto_const_nhds.mul ((hUc.add h1).add hM_decay))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tendsto
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
      filter_upwards [hU_pos_ev, eventually_ge_atTop m] with n hUn_pos hmn
      let BirkBad : Set X := {x ∈ U n | (1 / ((n + 1 : ℕ) : ℝ)) ≤
        |ergodicAverage (T_seq n) (Em.indicator 1) (M n) x - c n|}
      let TubeBad : Set X := ⋃ k ∈ Finset.range (M n), (T_seq n)^[k] ⁻¹' R n
      let Bad : Set X := (U n)ᶜ ∪ BirkBad ∪ TubeBad
      have hBirkBad_m : MeasurableSet BirkBad := (hUm n).inter
        (measurableSet_le measurable_const ((measurable_ergodicAverage
          (hT_mp n).measurable (measurable_const.indicator hEmm) (M n)).sub measurable_const).norm)
      have hBad_m : MeasurableSet Bad := ((hUm n).compl.union hBirkBad_m).union
        (Finset.measurableSet_biUnion _ fun k _ ↦ (hRm n).preimage ((hT_mp n).measurable.iterate k))
      have hc_bounds : 0 ≤ c n ∧ c n ≤ 1 := ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
        div_le_one_of_le₀ (measureReal_mono inter_subset_right) measureReal_nonneg⟩
      have hpoint_all : ∀ x : X, |ergodicAverage T (Em.indicator 1) (M n) x - c n| ≤ 2 := fun x ↦ by
        have h0 := ergodicAverage_indicator_nonneg T Em (M n) x
        have h1 := ergodicAverage_indicator_le_one T Em (M n) x
        rw [abs_le]; constructor <;> linarith [hc_bounds.1, hc_bounds.2]
      have hpoint_good : ∀ x ∈ Badᶜ,
          |ergodicAverage T (Em.indicator 1) (M n) x - c n| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        intro x hx
        have havoid : ∀ k < M n, (T_seq n)^[k] x ∉ R n := fun k hk hmem ↦
          hx (Or.inr (mem_biUnion (Finset.mem_range.mpr hk) hmem))
        rw [ergodicAverage_eq_of_iterates_notMem (fun y hy ↦ hT_agree n y fun k hk hyk ↦
          hy (mem_iUnion.mpr ⟨k - n, by rwa [Nat.add_sub_of_le hk]⟩)) _ (M n) havoid]
        exact le_of_not_ge fun hge ↦
          hx (Or.inl (Or.inr ⟨not_not.mp fun h ↦ hx (Or.inl (Or.inl h)), hge⟩))
      have hint_sub := (integrable_ergodicAverage_indicator_sub
        (μ := μ) hT_mp_lim.measurable hEmm (c n) (M n)).norm
      have hint_split : ∫ x, |ergodicAverage T (Em.indicator 1) (M n) x - c n| ∂μ =
          (∫ x in Badᶜ, |ergodicAverage T (Em.indicator 1) (M n) x - c n| ∂μ) +
          (∫ x in Bad, |ergodicAverage T (Em.indicator 1) (M n) x - c n| ∂μ) := by
        simp_rw [← Real.norm_eq_abs]; rw [← integral_add_compl hBad_m hint_sub, add_comm]
      have hint_good : ∫ x in Badᶜ, |ergodicAverage T (Em.indicator 1) (M n) x - c n| ∂μ ≤
          1 / ((n + 1 : ℕ) : ℝ) :=
        (setIntegral_mono_on hint_sub.integrableOn
          (integrableOn_const (hs := measure_ne_top μ Badᶜ)) hBad_m.compl hpoint_good).trans <| by
          simpa [Measure.real] using mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))) (by positivity)
      have hint_bad : ∫ x in Bad, |ergodicAverage T (Em.indicator 1) (M n) x - c n| ∂μ ≤
          2 * μ.real Bad :=
        (setIntegral_mono_on hint_sub.integrableOn (integrableOn_const (hs := measure_ne_top μ Bad))
          hBad_m fun x _ ↦ hpoint_all x).trans (by simp [Measure.real, mul_comm])
      have hBad_real : μ.real Bad ≤
          μ.real (U n)ᶜ + (1 / ((n + 1 : ℕ) : ℝ)) + (M n : ℝ) * (μ (R n)).toReal := by
        have htot : μ Bad ≤ μ (U n)ᶜ + ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) +
            (M n : ℝ≥0∞) * μ (R n) :=
          ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)).trans
            (add_le_add (add_le_add_right (hM_birkhoff n m hmn hUn_pos).le (μ (U n)ᶜ))
              (measure_badTube_le (hT_mp n) (hRm n) (M n)))
        refine (ENNReal.toReal_mono (by finiteness) htot).trans_eq ?_
        rw [ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
      rw [hint_split]; dsimp only [err]; linarith [hint_good, hint_bad, hBad_real]
    have hdiff_tendsto : Tendsto (fun n ↦ |μ.real (B ∩ Em) - μ.real B * c n|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1_tendsto
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      have h1int :
          Integrable (fun x ↦ ergodicAverage T (Em.indicator 1) (M n) x) (μ.restrict B) :=
        (integrable_ergodicAverage_indicator_sub hT_mp_lim.measurable hEmm 0 (M n)).integrableOn
          |>.congr_fun (fun _ _ ↦ sub_zero _) hBm
      have hsub_eq : μ.real (B ∩ Em) - μ.real B * c n =
          ∫ x in B, (ergodicAverage T (Em.indicator 1) (M n) x - c n) ∂μ := by
        rw [integral_sub h1int (integrableOn_const (hs := measure_ne_top μ B)), hint_exact]
        simp [smul_eq_mul, Measure.real]
      rw [hsub_eq]
      exact abs_integral_le_integral_abs.trans (setIntegral_le_integral
        (integrable_ergodicAverage_indicator_sub hT_mp_lim.measurable hEmm (c n) (M n)).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
    have hreal_eq : μ.real (B ∩ Em) = μ.real B * μ.real Em :=
      sub_eq_zero.mp (tendsto_nhds_unique
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hc_tendsto))
        (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_tendsto)))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp
      (by simpa [Measure.real, ENNReal.toReal_mul] using hreal_eq)
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr (measure_ne_top μ B)
  have hmeas_eq : μ.restrict B = (μ B) • μ := by
    refine MeasureTheory.ext_of_generate_finite (Set.range E) hE_gen hE_pi ?_ ?_
    · rintro _ ⟨m, rfl⟩
      rw [Measure.restrict_apply (hEm m), smul_apply, smul_eq_mul, inter_comm]; exact hB_prod m
    · rw [Measure.restrict_apply_univ, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hB_idem : μ B = μ B * μ B := by
    simpa [Measure.restrict_apply hBm, smul_apply, smul_eq_mul] using
      congrArg (fun ν : Measure X ↦ ν B) hmeas_eq
  by_cases hB0 : μ B = 0
  · exact Or.inl hB0
  · right
    have hB1 : μ B = 1 := by
      have hmul := congrArg ((μ B)⁻¹ * ·) hB_idem
      rw [ENNReal.inv_mul_cancel hB0 (measure_ne_top μ B), ← mul_assoc,
        ENNReal.inv_mul_cancel hB0 (measure_ne_top μ B), one_mul] at hmul
      exact hmul.symm
    rw [prob_compl_eq_one_sub hBm, hB1, tsub_self]

/-- Ergodicity of the pointwise limit `limitMeasurableEquiv_of_pairwiseDisjoint` when each
approximant `T_seq n` satisfies finite-horizon Birkhoff convergence up to `E n` on `U n` and the
bad-tube measure `M n * μ (⋃ k, Δ (n + k))` tends to `0`. -/
theorem ergodic_limitMeasurableEquiv_of_pairwiseDisjoint
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (T_seq : ℕ → (X ≃ᵐ X)) (Δ : ℕ → Set X)
    (hΔm : ∀ n : ℕ, MeasurableSet (Δ n))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hagree : ∀ (n : ℕ) (x : X), x ∉ Δ n → T_seq (n + 1) x = T_seq n x)
    (hT_mp : ∀ n : ℕ, MeasurePreserving (T_seq n) μ μ)
    (U : ℕ → Set X) (hUm : ∀ n : ℕ, MeasurableSet (U n))
    (hU_mono : Monotone U) (hU_union : (⋃ n : ℕ, U n) = Set.univ)
    (E : ℕ → Set X) (hEm : ∀ m : ℕ, MeasurableSet (E m))
    (hE_pi : IsPiSystem (Set.range E))
    (hE_gen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom (Set.range E))
    (M : ℕ → ℕ) (hM_pos : ∀ n : ℕ, 1 ≤ M n)
    (hM_birkhoff : ∀ (n m : ℕ), m ≤ n → 0 < μ (U n) →
      μ {x ∈ U n | (1 / ((n + 1 : ℕ) : ℝ)) ≤
        |ergodicAverage (T_seq n) ((E m).indicator 1) (M n) x -
          (μ.real (E m ∩ U n) / μ.real (U n))|} <
        ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)))
    (hM_decay : Tendsto (fun n : ℕ ↦ (M n : ℝ) * (μ (⋃ k : ℕ, Δ (n + k))).toReal)
      atTop (𝓝 0)) :
    Ergodic (limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree) μ :=
  ergodic_of_approx_birkhoff
    (limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree)
    (measurePreserving_limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree hT_mp)
    T_seq Δ hΔm
    (fun _ _ havoid ↦
      limitMeasurableEquiv_of_pairwiseDisjoint_apply_of_forall_notMem
        T_seq Δ hΔm hΔ_disj hagree havoid)
    hT_mp U hUm hU_mono hU_union E hEm hE_pi hE_gen M hM_pos hM_birkhoff hM_decay

end PointwiseLimit

end Papers.arxiv_2211_06599
