module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Fabian, A. Ioffe, and J. P. Revalski,
"A general scheme for separably reducible properties", arXiv:2205.01599 (v1),
https://arxiv.org/abs/2205.01599. Original paper copyright (c) 2022 M. Fabian, A. Ioffe, and
J. P. Revalski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2205_01599.GeneralScheme

import Mathlib.Data.Finsupp.Encodable

/-!
# Linear-Subspace Separable Determinacy Scheme and Ball Approximation

This module formalizes the linear-subspace separable reduction schemes on real normed spaces,
positive-rational open-ball sequential approximations on pseudometric spaces, and concrete
infinite-dimensional non-vacuity witnesses on `ℓ²(ℝ)`. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_01599.isRichSubspaceFamily_sup_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_sup_eq`: linear-subspace counterparts on a real
  normed space `E`, constructing rich families of closed separable linear subspaces via countable
  rational linear combinations `qSpanSet`.
- `Papers.arxiv_2205_01599.isRichSubspaceFamily_inf_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_inf_eq`: dual linear-subspace separable
  reduction theorems preserving extended-real infima `sInf`.
- `Papers.arxiv_2205_01599.exists_pos_rat_ball_sub_seq`,
  `Papers.arxiv_2205_01599.exists_pos_rat_ball_seq`: approximation of an open ball
  `Metric.ball x r` along any sequence `xSeq → x` by open balls `Metric.ball (xSeq n) r_n` with
  positive rational radii `r_n → r`.
- `Papers.arxiv_2205_01599.isRichFamily_ball_norm_sup_lp_real_two`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_ball_norm_sup_lp_real_two`,
  `Papers.arxiv_2205_01599.exists_nonempty_proper_subset_ball_norm_sup_lp_real_two`,
  `Papers.arxiv_2205_01599.exists_nontrivial_proper_subspace_ball_norm_sup_lp_real_two`: concrete
  non-vacuity witnesses on the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2`.

## Source correspondence

Anchored to M. Fabian, A. Ioffe, and J. P. Revalski, *A general scheme for separably reducible
properties*, `arXiv:2205.01599v1`:

- Section 2, Remark 2.2 (lines 228–231, closed separable linear subspaces via rational linear
  combinations): `Papers.arxiv_2205_01599.isRichSubspaceFamily_sup_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_sup_eq`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_inf_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_inf_eq`.
- Section 3, lines 295 & 318 (verification of `(A1.1)` for open balls with positive rational radii,
  and infinite-dimensional instantiation on `ℓ²(ℝ)`):
  `Papers.arxiv_2205_01599.exists_pos_rat_ball_sub_seq`,
  `Papers.arxiv_2205_01599.exists_pos_rat_ball_seq`,
  `Papers.arxiv_2205_01599.isRichFamily_ball_norm_sup_lp_real_two`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_ball_norm_sup_lp_real_two`,
  `Papers.arxiv_2205_01599.exists_nonempty_proper_subset_ball_norm_sup_lp_real_two`,
  `Papers.arxiv_2205_01599.exists_nontrivial_proper_subspace_ball_norm_sup_lp_real_two`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01599

open Filter Set TopologicalSpace
open scoped Topology

section NormedGeneralScheme

private lemma qSpanSet_iUnion_subset_of_monotone
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℕ → Set E} (hmono : Monotone C) (hq : ∀ i, qSpanSet (C i) ⊆ C (i + 1)) :
    qSpanSet (⋃ i, C i) ⊆ ⋃ i, C i := by
  classical
  intro y hy
  rw [qSpanSet_def] at hy
  obtain ⟨f, rfl⟩ := hy
  choose idx hidx using fun v : ⋃ i, C i ↦ Set.mem_iUnion.mp v.2
  let N : ℕ := f.support.sup idx
  have hsub : C N ⊆ ⋃ i, C i := Set.subset_iUnion C N
  have hsupp : (f.support : Set (⋃ i, C i)) ⊆ Set.range (Set.inclusion hsub) := by
    intro v hv
    have hv_mem : v.1 ∈ C N := hmono (Finset.le_sup (Finset.mem_coe.mp hv)) (hidx v)
    exact ⟨⟨v.1, hv_mem⟩, rfl⟩
  let g : C N →₀ ℚ := f.comapDomain (Set.inclusion hsub) (Set.inclusion_injective hsub).injOn
  have hg_map : g.mapDomain (Set.inclusion hsub) = f :=
    Finsupp.mapDomain_comapDomain (Set.inclusion hsub) (Set.inclusion_injective hsub) f hsupp
  have hg_mem : (g.sum fun x q ↦ (q : ℝ) • x.1) ∈ qSpanSet (C N) := by
    rw [qSpanSet_def]
    exact ⟨g, rfl⟩
  have hsum_eq : (f.sum fun v q ↦ (q : ℝ) • v.1) = g.sum fun x q ↦ (q : ℝ) • x.1 := by
    rw [← hg_map, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  dsimp only
  rw [hsum_eq]
  exact Set.mem_iUnion.mpr ⟨N + 1, hq N hg_mem⟩

/-- Linear-subspace separable reduction theorem on a real normed space `E` without global
nonemptiness of `G z`: if `P` is a metric space, `Q ⊆ P` is countable, `G : E × P → Set (Fin l → E)`
satisfies inner sequential approximation with parameters in `Q`, and
`Φ : (E × P) × (Fin l → E) → EReal` is sequentially continuous along `G z` with sequentially upper
semicontinuous restricted suprema, then the family of closed separable linear subspaces
`W : Submodule ℝ E` preserving both nonemptiness and `sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p))`
upon intersecting `G (x, p)` with `W^l` for all `x ∈ W` and `p ∈ P` is a rich subspace family. -/
public theorem isRichSubspaceFamily_sup_eq_of_general
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : E × P → Set (Fin l → E)}
    {Φ : (E × P) × (Fin l → E) → EReal}
    (hG_seq : ∀ (x : E) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → E,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : E × P), ∀ u ∈ G z, ∀ zSeq : ℕ → E × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_limsup : ∀ (z : E × P) (A : Set (Fin l → E)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → E × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z))) :
    IsRichSubspaceFamily {W : Submodule ℝ E |
      IsClosed (W : Set E) ∧ IsSeparable (W : Set E) ∧
      ∀ x ∈ W, ∀ p : P,
        ((G (x, p)).Nonempty →
          ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)).Nonempty) ∧
        sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sSup ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)))} := by
  have hset := isRichFamily_sup_eq_of_general hQ_cnt hG_seq hΦ_cont hΦ_limsup
  refine isRichSubspaceFamily_iff.mpr ⟨fun _ hW ↦ ⟨hW.1, hW.2.1⟩, ?_, ?_⟩
  · intro W₀ hW₀
    obtain ⟨C₀, hC₀_cnt, hW₀_sub⟩ := hW₀
    choose D hD_sub hD_cnt hD_ne hD_sup using
      fun z : E × P ↦ exists_countable_subset_sSup_eq (G z) (fun u ↦ Φ (z, u))
    let step : Set E → Set E := fun B ↦
      B ∪ qSpanSet B ∪ ⋃ x ∈ B, ⋃ p ∈ Q, ⋃ k : Fin l, (fun u : Fin l → E ↦ u k) '' D (x, p)
    let C : ℕ → Set E := Nat.rec C₀ (fun _ B ↦ step B)
    have hC_mono : Monotone C :=
      monotone_nat_of_le_succ fun i ↦ Set.subset_union_left.trans Set.subset_union_left
    have hC_q : ∀ i, qSpanSet (C i) ⊆ C (i + 1) :=
      fun _ ↦ Set.subset_union_right.trans Set.subset_union_left
    have hC_cnt : ∀ i, (C i).Countable := by
      intro i
      induction i with
      | zero => exact hC₀_cnt
      | succ i ih =>
        refine (ih.union (qSpanSet_countable ih)).union
          (ih.biUnion fun x _ ↦ hQ_cnt.biUnion fun p _ ↦ ?_)
        exact Set.countable_iUnion fun k ↦ (hD_cnt (x, p)).image _
    let U : Set E := ⋃ i, C i
    let W : Submodule ℝ E := (Submodule.span ℝ U).topologicalClosure
    have hW_coe : (W : Set E) = closure U := by
      refine Set.Subset.antisymm ?_ ?_
      · rw [← closure_qSpanSet U]
        exact closure_mono (qSpanSet_iUnion_subset_of_monotone hC_mono hC_q)
      · rw [Submodule.topologicalClosure_coe]
        exact closure_mono Submodule.subset_span
    have hW₀_le : W₀ ≤ W := by
      intro x hx
      have hx_cl : x ∈ closure U :=
        (closure_mono (Set.subset_iUnion C 0)) (hW₀_sub hx)
      rwa [← hW_coe] at hx_cl
    refine ⟨W, ⟨(Submodule.span ℝ U).isClosed_topologicalClosure,
      isSeparable_topologicalClosure_span (Set.countable_iUnion hC_cnt), ?_⟩, hW₀_le⟩
    intro x hxW p
    have hx_cl : x ∈ closure U := by
      rw [← hW_coe]
      exact hxW
    obtain ⟨xSeq, hxSeq_mem, hxSeq_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
    choose idx hidx using fun n ↦ Set.mem_iUnion.mp (hxSeq_mem n)
    refine nonemptiness_and_sSup_eq_of_seq hΦ_cont hΦ_limsup fun u hu ↦ ?_
    obtain ⟨pSeq, hpSeq_Q, hpSeq_lim, hev⟩ := hG_seq x p u hu xSeq hxSeq_lim
    refine ⟨fun n ↦ (xSeq n, pSeq n), fun n ↦ D (xSeq n, pSeq n),
      hxSeq_lim.prodMk_nhds hpSeq_lim, hev.mono fun n ⟨hu_n, hG_sub⟩ ↦ ?_⟩
    have hD_W : D (xSeq n, pSeq n) ⊆ Set.pi Set.univ fun _ : Fin l ↦ (W : Set E) := by
      intro v hv k _
      have hvk_step : v k ∈ C (idx n + 1) :=
        Set.mem_union_right _ <|
          Set.mem_biUnion (hidx n) <|
            Set.mem_biUnion (hpSeq_Q n) <|
              Set.mem_iUnion.mpr ⟨k, Set.mem_image_of_mem _ hv⟩
      have hvk_cl : v k ∈ closure U :=
        subset_closure (Set.mem_iUnion.mpr ⟨idx n + 1, hvk_step⟩)
      rwa [← hW_coe] at hvk_cl
    refine ⟨hu_n, Set.subset_inter hD_W ((hD_sub _).trans hG_sub), hD_ne _,
      (hD_sup (xSeq n, pSeq n)).le⟩
  · intro Wseq hmono hWseq
    have hcl_mem := hset.closure_iUnion_mem
      (fun a b hab ↦ (hmono hab : (Wseq a : Set E) ⊆ (Wseq b : Set E)))
      (fun n ↦ hWseq n)
    rw [← Submodule.coe_topologicalClosure_iSup_of_monotone hmono] at hcl_mem
    exact hcl_mem

/-- Linear-subspace separable reduction theorem on a real normed space `E`: if every `G z` is
nonempty, `G : E × P → Set (Fin l → E)` satisfies inner sequential approximation with parameters in
a countable set `Q ⊆ P`, and `Φ : (E × P) × (Fin l → E) → EReal` is sequentially continuous along
`G z` with sequentially upper semicontinuous restricted suprema, then the family of closed separable
linear subspaces `W : Submodule ℝ E` such that `W^l ∩ G (x, p)` is nonempty and attains the same
supremum of `Φ` as `G (x, p)` for all `x ∈ W` and `p ∈ P` is a rich subspace family. -/
public theorem isRichSubspaceFamily_sup_eq
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : E × P → Set (Fin l → E)}
    {Φ : (E × P) × (Fin l → E) → EReal}
    (hG_ne : ∀ z : E × P, (G z).Nonempty)
    (hG_seq : ∀ (x : E) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → E,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : E × P), ∀ u ∈ G z, ∀ zSeq : ℕ → E × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_limsup : ∀ (z : E × P) (A : Set (Fin l → E)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → E × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z))) :
    IsRichSubspaceFamily {W : Submodule ℝ E |
      IsClosed (W : Set E) ∧ IsSeparable (W : Set E) ∧
      ∀ x ∈ W, ∀ p : P,
        ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)).Nonempty ∧
        sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sSup ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)))} := by
  have hgen := isRichSubspaceFamily_sup_eq_of_general hQ_cnt hG_seq hΦ_cont hΦ_limsup
  convert hgen using 1
  ext W
  simp [hG_ne]

/-- Dual linear-subspace separable reduction theorem on a real normed space `E` for extended-real
infima without global nonemptiness of `G z`. -/
public theorem isRichSubspaceFamily_inf_eq_of_general
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : E × P → Set (Fin l → E)}
    {Φ : (E × P) × (Fin l → E) → EReal}
    (hG_seq : ∀ (x : E) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → E,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : E × P), ∀ u ∈ G z, ∀ zSeq : ℕ → E × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_liminf : ∀ (z : E × P) (A : Set (Fin l → E)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → E × P, Tendsto zSeq atTop (𝓝 z) →
      sInf ((fun u ↦ Φ (z, u)) '' (A ∩ G z)) ≤
        Filter.liminf (fun n ↦ sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop) :
    IsRichSubspaceFamily {W : Submodule ℝ E |
      IsClosed (W : Set E) ∧ IsSeparable (W : Set E) ∧
      ∀ x ∈ W, ∀ p : P,
        ((G (x, p)).Nonempty →
          ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)).Nonempty) ∧
        sInf ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sInf ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)))} := by
  have hsSup_neg : ∀ (g : (Fin l → E) → EReal) (S : Set (Fin l → E)),
      sSup ((fun u ↦ -g u) '' S) = -sInf (g '' S) := by
    intro g S
    refine le_antisymm (sSup_le ?_) (EReal.neg_le.mp (le_sInf ?_))
    · rintro _ ⟨u, hu, rfl⟩
      exact EReal.neg_le_neg_iff.mpr (sInf_le (Set.mem_image_of_mem g hu))
    · rintro _ ⟨u, hu, rfl⟩
      exact EReal.neg_le.mp (le_sSup (Set.mem_image_of_mem (fun v ↦ -g v) hu))
  have hsup := isRichSubspaceFamily_sup_eq_of_general (Φ := fun q ↦ -Φ q) hQ_cnt hG_seq
    (fun z u hu zSeq hz ↦ (hΦ_cont z u hu zSeq hz).neg)
    (fun z A hAG zSeq hz ↦ by
      have hlim : Filter.limsup (fun n ↦ -sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop =
          -Filter.liminf (fun n ↦ sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop :=
        EReal.limsup_neg
      simp only [hsSup_neg, hlim, EReal.neg_le_neg_iff]
      exact hΦ_liminf z A hAG zSeq hz)
  convert hsup using 1
  ext W
  simp only [Set.mem_ofPred_eq, hsSup_neg, neg_inj]

/-- Dual linear-subspace separable reduction theorem on a real normed space `E` for extended-real
infima when every `G z` is nonempty. -/
public theorem isRichSubspaceFamily_inf_eq
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : E × P → Set (Fin l → E)}
    {Φ : (E × P) × (Fin l → E) → EReal}
    (hG_ne : ∀ z : E × P, (G z).Nonempty)
    (hG_seq : ∀ (x : E) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → E,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : E × P), ∀ u ∈ G z, ∀ zSeq : ℕ → E × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_liminf : ∀ (z : E × P) (A : Set (Fin l → E)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → E × P, Tendsto zSeq atTop (𝓝 z) →
      sInf ((fun u ↦ Φ (z, u)) '' (A ∩ G z)) ≤
        Filter.liminf (fun n ↦ sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop) :
    IsRichSubspaceFamily {W : Submodule ℝ E |
      IsClosed (W : Set E) ∧ IsSeparable (W : Set E) ∧
      ∀ x ∈ W, ∀ p : P,
        ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)).Nonempty ∧
        sInf ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sInf ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ (W : Set E)) ∩ G (x, p)))} := by
  have hgen := isRichSubspaceFamily_inf_eq_of_general hQ_cnt hG_seq hΦ_cont hΦ_liminf
  convert hgen using 1
  ext W
  simp [hG_ne]

end NormedGeneralScheme

section BallApproximation

/-- Given a point `x` in a pseudometric space `X`, a positive radius `r > 0`, and a sequence
`xSeq → x`, there exists a sequence `rSeq` of positive rational radii converging to `⟨r, hr⟩` such
that `Metric.ball (xSeq n) (rSeq n).1 ⊆ Metric.ball x r` eventually and every point
`u ∈ Metric.ball x r` eventually belongs to `Metric.ball (xSeq n) (rSeq n).1`. -/
public theorem exists_pos_rat_ball_sub_seq
    {X : Type*} [PseudoMetricSpace X] {x : X} {r : ℝ} (hr : 0 < r)
    {xSeq : ℕ → X} (hx : Tendsto xSeq atTop (𝓝 x)) :
    ∃ rSeq : ℕ → {r : ℝ // 0 < r},
      (∀ n, ∃ q : ℚ, (q : ℝ) = (rSeq n).1) ∧
      Tendsto rSeq atTop (𝓝 ⟨r, hr⟩) ∧
      (∀ᶠ n in atTop, Metric.ball (xSeq n) (rSeq n).1 ⊆ Metric.ball x r) ∧
      ∀ u ∈ Metric.ball x r, ∀ᶠ n in atTop, u ∈ Metric.ball (xSeq n) (rSeq n).1 := by
  classical
  have hd_tend : Tendsto (fun n ↦ dist (xSeq n) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum_tend : Tendsto (fun n : ℕ ↦ dist (xSeq n) x + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using hd_tend.add hinv_tend
  have hgood_ev : ∀ᶠ n : ℕ in atTop, dist (xSeq n) x + 1 / ((n : ℝ) + 1) < r :=
    hsum_tend.eventually (gt_mem_nhds hr)
  have hex : ∀ n : ℕ, ∃ q : ℚ, 0 < (q : ℝ) ∧
      (dist (xSeq n) x + 1 / ((n : ℝ) + 1) < r →
        r - dist (xSeq n) x - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < r - dist (xSeq n) x) := by
    intro n
    by_cases hn : dist (xSeq n) x + 1 / ((n : ℝ) + 1) < r
    · have hlt : max 0 (r - dist (xSeq n) x - 1 / ((n : ℝ) + 1)) < r - dist (xSeq n) x := by
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        exact max_lt (by linarith) (by linarith)
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlt
      exact ⟨q, (le_max_left _ _).trans_lt hq_gt,
        fun _ ↦ ⟨(le_max_right _ _).trans_lt hq_gt, hq_lt⟩⟩
    · exact ⟨1, by norm_num, fun h ↦ (hn h).elim⟩
  choose q hq_pos hq_bounds using hex
  let rSeq : ℕ → {r : ℝ // 0 < r} := fun n ↦ ⟨(q n : ℝ), hq_pos n⟩
  have hr_tend : Tendsto (fun n ↦ (rSeq n).1) atTop (𝓝 r) := by
    have hlow : Tendsto (fun n : ℕ ↦ r - dist (xSeq n) x - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hd_tend).sub hinv_tend
    have hhigh : Tendsto (fun n : ℕ ↦ r - dist (xSeq n) x) atTop (𝓝 r) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hd_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (hgood_ev.mono fun n hn ↦ (hq_bounds n hn).1.le)
      (hgood_ev.mono fun n hn ↦ (hq_bounds n hn).2.le)
  refine ⟨rSeq, fun n ↦ ⟨q n, rfl⟩, tendsto_subtype_rng.mpr hr_tend, ?_, ?_⟩
  · refine hgood_ev.mono fun n hn v hv ↦ ?_
    rw [Metric.mem_ball] at hv ⊢
    have hqr := (hq_bounds n hn).2
    linarith [dist_triangle v (xSeq n) x]
  · intro u hu
    rw [Metric.mem_ball] at hu
    have hu_tend : Tendsto (fun n ↦ dist u (xSeq n)) atTop (𝓝 (dist u x)) :=
      (tendsto_const_nhds.dist hx)
    have hdiff_tend : Tendsto (fun n ↦ (rSeq n).1 - dist u (xSeq n)) atTop (𝓝 (r - dist u x)) :=
      hr_tend.sub hu_tend
    refine (hdiff_tend.eventually (lt_mem_nhds (sub_pos.mpr hu))).mono fun n hn ↦ ?_
    rw [Metric.mem_ball]
    linarith

/-- Given a point `x` in a pseudometric space `X`, a positive radius `r > 0`, a point
`u ∈ Metric.ball x r`, and a sequence `xSeq → x`, there exists a sequence `rSeq` of positive
rational radii converging to `⟨r, hr⟩` such that eventually `u ∈ Metric.ball (xSeq n) (rSeq n).1`
and `Metric.ball (xSeq n) (rSeq n).1 ⊆ Metric.ball x r`. -/
public theorem exists_pos_rat_ball_seq
    {X : Type*} [PseudoMetricSpace X] {x : X} {r : ℝ} (hr : 0 < r)
    {u : X} (hu : u ∈ Metric.ball x r) {xSeq : ℕ → X} (hx : Tendsto xSeq atTop (𝓝 x)) :
    ∃ rSeq : ℕ → {r : ℝ // 0 < r},
      (∀ n, ∃ q : ℚ, (q : ℝ) = (rSeq n).1) ∧
      Tendsto rSeq atTop (𝓝 ⟨r, hr⟩) ∧
      ∀ᶠ n in atTop, u ∈ Metric.ball (xSeq n) (rSeq n).1 ∧
        Metric.ball (xSeq n) (rSeq n).1 ⊆ Metric.ball x r := by
  obtain ⟨rSeq, hrat, htend, hsub, hmem⟩ := exists_pos_rat_ball_sub_seq hr hx
  exact ⟨rSeq, hrat, htend, (hmem u hu).and hsub⟩

end BallApproximation

section NonSeparableBallNormWitness

private lemma countable_pos_rat_subtype :
    ({r : {r : ℝ // 0 < r} | ∃ q : ℚ, (q : ℝ) = r.1}).Countable := by
  have heq : {r : {r : ℝ // 0 < r} | ∃ q : ℚ, (q : ℝ) = r.1} =
      Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
    ext r
    simp
  rw [heq]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective

/-- On the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2`, the family of closed separable
subsets `Y` such that for every `x ∈ Y` and every radius `r : {r : ℝ // 0 < r}` the intersection of
`Y^1` with `{u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}` is nonempty and attains
the full open-ball norm supremum `sSup ((fun u ↦ (‖u 0‖ : EReal)) '' ...)` is a rich family. -/
public theorem isRichFamily_ball_norm_sup_lp_real_two :
    IsRichFamily {Y : Set (lp (fun _ : ℝ ↦ ℝ) 2) |
      IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ r : {r : ℝ // 0 < r},
        ((Set.pi Set.univ fun _ : Fin 1 ↦ Y) ∩
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}).Nonempty ∧
        sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}) =
          sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
            ((Set.pi Set.univ fun _ : Fin 1 ↦ Y) ∩
              {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}))} := by
  refine isRichFamily_sup_eq
    (G := fun z ↦ {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball z.1 z.2.1})
    (Φ := fun q ↦ (‖q.2 0‖ : EReal))
    countable_pos_rat_subtype
    (fun z ↦ ⟨fun _ ↦ z.1, Metric.mem_ball_self z.2.2⟩)
    (fun x r u hu xSeq hx ↦ ?_)
    (fun _ _ _ _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ _ _ ↦ Filter.limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl))
  obtain ⟨rSeq, hrat, htend, hev⟩ :=
    exists_pos_rat_ball_seq r.2 (hu : u 0 ∈ Metric.ball x r.1) hx
  exact ⟨rSeq, hrat, htend, hev.mono fun n ⟨hu_n, hsub⟩ ↦ ⟨hu_n, fun v hv ↦ hsub hv⟩⟩

/-- On the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2`, the family of closed separable
linear subspaces `W` such that for every `x ∈ W` and every radius `r : {r : ℝ // 0 < r}` the
intersection of `W^1` with `{u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}` is
nonempty and attains the full open-ball norm supremum `sSup ((fun u ↦ (‖u 0‖ : EReal)) '' ...)` is a
rich subspace family. -/
public theorem isRichSubspaceFamily_ball_norm_sup_lp_real_two :
    IsRichSubspaceFamily {W : Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) 2) |
      IsClosed (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      IsSeparable (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      ∀ x ∈ W, ∀ r : {r : ℝ // 0 < r},
        ((Set.pi Set.univ fun _ : Fin 1 ↦ (W : Set (lp (fun _ : ℝ ↦ ℝ) 2))) ∩
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}).Nonempty ∧
        sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}) =
          sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
            ((Set.pi Set.univ fun _ : Fin 1 ↦ (W : Set (lp (fun _ : ℝ ↦ ℝ) 2))) ∩
              {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}))} := by
  refine isRichSubspaceFamily_sup_eq
    (G := fun z ↦ {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball z.1 z.2.1})
    (Φ := fun q ↦ (‖q.2 0‖ : EReal))
    countable_pos_rat_subtype
    (fun z ↦ ⟨fun _ ↦ z.1, Metric.mem_ball_self z.2.2⟩)
    (fun x r u hu xSeq hx ↦ ?_)
    (fun _ _ _ _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ _ _ ↦ Filter.limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl))
  obtain ⟨rSeq, hrat, htend, hev⟩ :=
    exists_pos_rat_ball_seq r.2 (hu : u 0 ∈ Metric.ball x r.1) hx
  exact ⟨rSeq, hrat, htend, hev.mono fun n ⟨hu_n, hsub⟩ ↦ ⟨hu_n, fun v hv ↦ hsub hv⟩⟩

/-- Concrete non-vacuity witness for `isRichFamily_sup_eq` on `lp (fun _ : ℝ ↦ ℝ) 2`: there exists a
nonempty proper closed separable subset `Y` of `lp (fun _ : ℝ ↦ ℝ) 2` preserving open-ball
nonemptiness and open-ball norm suprema around every `x ∈ Y`. -/
public theorem exists_nonempty_proper_subset_ball_norm_sup_lp_real_two :
    ∃ Y : Set (lp (fun _ : ℝ ↦ ℝ) 2), Y.Nonempty ∧ Y ≠ Set.univ ∧
      IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ r : {r : ℝ // 0 < r},
        ((Set.pi Set.univ fun _ : Fin 1 ↦ Y) ∩
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}).Nonempty ∧
        sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}) =
          sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
            ((Set.pi Set.univ fun _ : Fin 1 ↦ Y) ∩
              {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1})) := by
  have hrich := isRichFamily_ball_norm_sup_lp_real_two
  obtain ⟨Y, hY_mem, h0_sub⟩ := hrich.exists_superset
    (Set.finite_singleton (0 : lp (fun _ : ℝ ↦ ℝ) 2)).isSeparable
  exact ⟨Y, ⟨0, h0_sub (Set.mem_singleton 0)⟩,
    ne_univ_of_mem_isRichFamily_lp_real_two hrich hY_mem, hY_mem.1, hY_mem.2.1, hY_mem.2.2⟩

/-- Concrete non-vacuity witness for `isRichSubspaceFamily_sup_eq` on `lp (fun _ : ℝ ↦ ℝ) 2`: there
exists a nontrivial proper closed separable linear subspace `W` of `lp (fun _ : ℝ ↦ ℝ) 2`
(`W ≠ ⊥` and `W ≠ ⊤`) preserving open-ball nonemptiness and open-ball norm suprema around every
`x ∈ W`. -/
public theorem exists_nontrivial_proper_subspace_ball_norm_sup_lp_real_two :
    ∃ W : Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) 2), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      IsClosed (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      IsSeparable (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      ∀ x ∈ W, ∀ r : {r : ℝ // 0 < r},
        ((Set.pi Set.univ fun _ : Fin 1 ↦ (W : Set (lp (fun _ : ℝ ↦ ℝ) 2))) ∩
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}).Nonempty ∧
        sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
          {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1}) =
          sSup ((fun u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 ↦ (‖u 0‖ : EReal)) ''
            ((Set.pi Set.univ fun _ : Fin 1 ↦ (W : Set (lp (fun _ : ℝ ↦ ℝ) 2))) ∩
              {u : Fin 1 → lp (fun _ : ℝ ↦ ℝ) 2 | u 0 ∈ Metric.ball x r.1})) := by
  have hrich := isRichSubspaceFamily_ball_norm_sup_lp_real_two
  let e₀ : lp (fun _ : ℝ ↦ ℝ) 2 := lp.single 2 (0 : ℝ) (1 : ℝ)
  have hsep :
      IsSeparable
        ((Submodule.span ℝ ({e₀} : Set (lp (fun _ : ℝ ↦ ℝ) 2))) : Set (lp (fun _ : ℝ ↦ ℝ) 2)) :=
    (Set.finite_singleton e₀).isSeparable.span
  obtain ⟨W, hW_mem, he₀_le⟩ := hrich.exists_le hsep
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hval : e₀ 0 = 0 := by simp [h0]
    simp [e₀, lp.single_apply] at hval
  have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ he₀_ne <| by
    have he₀_W : e₀ ∈ W := he₀_le (Submodule.subset_span (Set.mem_singleton e₀))
    rwa [hbot, Submodule.mem_bot] at he₀_W
  exact ⟨W, hW_ne_bot, ne_top_of_mem_isRichSubspaceFamily_lp_real_two hrich hW_mem,
    hW_mem.1, hW_mem.2.1, hW_mem.2.2⟩

end NonSeparableBallNormWitness

end Papers.arxiv_2205_01599
