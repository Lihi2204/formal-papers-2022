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

public import PaperLib.Topology.UniformSpace.ExtendedRealCompression
public import Papers.arxiv_2205_01599.RichFamily

/-!
# General Separable Determinacy Scheme

This module formalizes the general separable reduction scheme for extended-real-valued suprema and
infima over set-valued constraint maps on metric spaces, together with uniform-convergence
sufficient conditions and one-variable specializations. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_01599.exists_countable_subset_sSup_eq`: countable subset selection
  preserving nonemptiness and the extended-real supremum `sSup (g '' S)`.
- `Papers.arxiv_2205_01599.limsup_sSup_le_of_eventually_le_add`,
  `Papers.arxiv_2205_01599.limsup_sSup_le_of_erealCompression_tendstoUniformlyOn`,
  `Papers.arxiv_2205_01599.limsup_sSup_coe_le_of_tendstoUniformlyOn`: sufficient conditions for
  sequential upper semicontinuity of parametrized suprema along converging sequences, under
  eventual `ε`-bounds or uniform convergence.
- `Papers.arxiv_2205_01599.nonemptiness_and_sSup_eq_of_seq`: sequential approximation criterion
  transferring nonemptiness and extended-real suprema from `G z` to `A ∩ G z`.
- `Papers.arxiv_2205_01599.isRichFamily_sup_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_sup_eq`: richness of the family of closed separable
  subsets `Y ⊆ X` preserving nonemptiness and `sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p))` upon
  restriction to `Y^l ∩ G (x, p)` for all `x ∈ Y` and `p ∈ P`.
- `Papers.arxiv_2205_01599.isRichFamily_inf_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_inf_eq`: dual rich-family theorems preserving
  extended-real infima `sInf` under sequential lower semicontinuity of parametrized infima.
- `Papers.arxiv_2205_01599.isRichFamily_sup_eq_one_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_sup_eq_one`,
  `Papers.arxiv_2205_01599.isRichFamily_inf_eq_one_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_inf_eq_one`: one-variable (`l = 1`) specializations
  with `Y ∩ G (x, p)` in place of `Y^l ∩ G (x, p)`.

## Source correspondence

Anchored to M. Fabian, A. Ioffe, and J. P. Revalski, *A general scheme for separably reducible
properties*, `arXiv:2205.01599v1`:

- Section 2, line 138 (uniform continuity on `A ∩ G(z)` implies `(A2.2)`):
  `Papers.arxiv_2205_01599.limsup_sSup_le_of_eventually_le_add`,
  `Papers.arxiv_2205_01599.limsup_sSup_le_of_erealCompression_tendstoUniformlyOn`,
  `Papers.arxiv_2205_01599.limsup_sSup_coe_le_of_tendstoUniformlyOn`.
- Section 2, lines 157–161 (countable witness set `D(z) ⊆ G(z)` preserving supremum):
  `Papers.arxiv_2205_01599.exists_countable_subset_sSup_eq`.
- Section 2, Theorem 2.1 (, lines 144–154):
  `Papers.arxiv_2205_01599.isRichFamily_sup_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_sup_eq`,
  `Papers.arxiv_2205_01599.isRichFamily_sup_eq_one_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_sup_eq_one`.
- Section 2, Theorem 2.3 (, lines 245–252):
  `Papers.arxiv_2205_01599.isRichFamily_inf_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_inf_eq`,
  `Papers.arxiv_2205_01599.isRichFamily_inf_eq_one_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_inf_eq_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01599

open Filter Set TopologicalSpace
open scoped Topology

section ERealHelpers

private lemma exists_rat_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ q : ℚ, a < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl _ hab).elim
    | coe y =>
      obtain ⟨q, hq⟩ := exists_rat_lt y
      exact ⟨q, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr hq⟩
    | top => exact ⟨(0 : ℚ), EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  | coe x =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe y =>
      obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hab)
      exact ⟨q, EReal.coe_lt_coe_iff.mpr hqx, EReal.coe_lt_coe_iff.mpr hqy⟩
    | top =>
      obtain ⟨q, hq⟩ := exists_rat_gt x
      exact ⟨q, EReal.coe_lt_coe_iff.mpr hq, EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hab).elim

private lemma exists_real_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn_ereal hab
  exact ⟨q, hq₁, hq₂⟩

private lemma sSup_image_neg_eq_neg_sInf {α : Type*} (g : α → EReal) (S : Set α) :
    sSup ((fun u ↦ -g u) '' S) = -sInf (g '' S) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.neg_le_neg_iff.mpr (sInf_le (Set.mem_image_of_mem g hu))
  · rw [EReal.neg_le]
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [EReal.neg_le]
    exact le_sSup (Set.mem_image_of_mem (fun v ↦ -g v) hu)

private lemma limsup_neg_eq_neg_liminf {β : Type*} (f : β → EReal) (F : Filter β) :
    Filter.limsup (fun n ↦ -f n) F = -Filter.liminf f F := by
  rw [Filter.limsup_eq, Filter.liminf_eq]
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg]
    refine sSup_le fun b hb ↦ ?_
    rw [EReal.le_neg]
    refine sInf_le ?_
    exact hb.mono fun n hn ↦ EReal.neg_le_neg_iff.mpr hn
  · refine le_sInf fun a ha ↦ ?_
    rw [EReal.neg_le]
    refine le_sSup (show ∀ᶠ n in F, -a ≤ f n from ?_)
    exact ha.mono fun n hn ↦ EReal.neg_le.mp hn

/-- Every subset `S` of a type `α` admits a countable subset `D ⊆ S` that is nonempty whenever `S`
is nonempty and attains the same extended-real supremum `sSup (g '' S) = sSup (g '' D)`. -/
public theorem exists_countable_subset_sSup_eq {α : Type*} (S : Set α) (g : α → EReal) :
    ∃ D ⊆ S, D.Countable ∧ (S.Nonempty → D.Nonempty) ∧ sSup (g '' S) = sSup (g '' D) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨∅, Set.Subset.rfl, Set.countable_empty, id, rfl⟩
  · let Qlt := {q : ℚ // ((q : ℝ) : EReal) < sSup (g '' S)}
    have hex : ∀ q : Qlt, ∃ u ∈ S, ((q.1 : ℝ) : EReal) < g u := fun q ↦ by
      obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := lt_sSup_iff.mp q.2
      exact ⟨u, hu, hqu⟩
    choose f hf_mem hf_lt using hex
    let D : Set α := insert u₀ (Set.range f)
    have hD_sub : D ⊆ S := Set.insert_subset hu₀ (Set.range_subset_iff.mpr hf_mem)
    refine ⟨D, hD_sub, (Set.countable_range f).insert u₀, fun _ ↦ Set.insert_nonempty _ _, ?_⟩
    refine le_antisymm ?_ (sSup_le_sSup (Set.image_mono hD_sub))
    by_contra! hlt
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn_ereal hlt
    let q' : Qlt := ⟨q, hq_lt⟩
    have hmem : f q' ∈ D := Set.mem_insert_of_mem u₀ (Set.mem_range_self q')
    have hle : g (f q') ≤ sSup (g '' D) := le_sSup (Set.mem_image_of_mem g hmem)
    exact lt_irrefl ((q : ℝ) : EReal) ((hf_lt q').trans (hle.trans_lt hq_gt))

end ERealHelpers

section LimsupSufficientConditions

/-- If for every `ε > 0` one eventually has `Φ (zSeq n, u) ≤ Φ (z, u) + ε` uniformly in `u ∈ S`,
then the sequential `limsup` of the suprema `sSup ((fun u ↦ Φ (zSeq n, u)) '' S)` is at most
`sSup ((fun u ↦ Φ (z, u)) '' S)`. -/
public theorem limsup_sSup_le_of_eventually_le_add
    {Z α : Type*} {Φ : Z × α → EReal} {z : Z} {S : Set α} {zSeq : ℕ → Z}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ S, Φ (zSeq n, u) ≤ Φ (z, u) + (ε : EReal)) :
    Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' S)) atTop ≤
      sSup ((fun u ↦ Φ (z, u)) '' S) := by
  generalize hM : sSup ((fun u ↦ Φ (z, u)) '' S) = M
  induction M using EReal.rec with
  | bot =>
    refine Filter.limsup_le_of_le (h := ?_)
    refine (h 1 zero_lt_one).mono fun n hn ↦ sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_bot : Φ (z, u) = ⊥ :=
      le_bot_iff.mp ((le_sSup (Set.mem_image_of_mem (fun v ↦ Φ (z, v)) hu)).trans_eq hM)
    simpa only [hu_bot, EReal.bot_add] using hn u hu
  | coe r =>
    by_contra! hlt
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_real_btwn_ereal hlt
    have hrs : r < s := EReal.coe_lt_coe_iff.mp hs_gt
    have hε : 0 < s - r := sub_pos.mpr hrs
    have hle : Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' S)) atTop ≤ (s : EReal) := by
      refine Filter.limsup_le_of_le (h := ?_)
      refine (h (s - r) hε).mono fun n hn ↦ sSup_le ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_le : Φ (z, u) ≤ (r : EReal) :=
        (le_sSup (Set.mem_image_of_mem (fun v ↦ Φ (z, v)) hu)).trans_eq hM
      calc
        Φ (zSeq n, u) ≤ Φ (z, u) + ((s - r : ℝ) : EReal) := hn u hu
        _ ≤ (r : EReal) + ((s - r : ℝ) : EReal) := add_le_add hu_le le_rfl
        _ = (s : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
    exact lt_irrefl (s : EReal) (hs_lt.trans_le hle)
  | top => exact le_top

/-- If `z' ↦ erealCompression (Φ (z', u))` converges to `erealCompression (Φ (z, u))` as `z' → z`
uniformly for `u ∈ S`, then along every sequence `zSeq → z` the `limsup` of the extended-real
suprema `sSup ((fun u ↦ Φ (zSeq n, u)) '' S)` is at most `sSup ((fun u ↦ Φ (z, u)) '' S)`. -/
public theorem limsup_sSup_le_of_erealCompression_tendstoUniformlyOn
    {Z α : Type*} [TopologicalSpace Z] {Φ : Z × α → EReal} {z : Z} {S : Set α} {zSeq : ℕ → Z}
    (hU : TendstoUniformlyOn (fun (z' : Z) (u : α) ↦ erealCompression (Φ (z', u)))
      (fun u ↦ erealCompression (Φ (z, u))) (𝓝 z) S)
    (hz : Tendsto zSeq atTop (𝓝 z)) :
    Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' S)) atTop ≤
      sSup ((fun u ↦ Φ (z, u)) '' S) := by
  set M : EReal := sSup ((fun u ↦ Φ (z, u)) '' S)
  by_contra! hlt
  obtain ⟨s, hs_gt, hs_lt⟩ := exists_real_btwn_ereal hlt
  have hε : 0 < erealCompression (s : EReal) - erealCompression M :=
    sub_pos.mpr (strictMono_erealCompression hs_gt)
  have hev := hz.eventually (Metric.tendstoUniformlyOn_iff.mp hU _ hε)
  have hle : Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' S)) atTop ≤ (s : EReal) := by
    refine Filter.limsup_le_of_le (h := ?_)
    refine hev.mono fun n hn ↦ sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    have hdist : |erealCompression (Φ (z, u)) - erealCompression (Φ (zSeq n, u))| <
        erealCompression (s : EReal) - erealCompression M := by
      simpa only [Real.dist_eq] using hn u hu
    have hM_le : erealCompression (Φ (z, u)) ≤ erealCompression M :=
      monotone_erealCompression (le_sSup (Set.mem_image_of_mem (fun v ↦ Φ (z, v)) hu))
    have hcomp_lt : erealCompression (Φ (zSeq n, u)) < erealCompression (s : EReal) := by
      linarith [(abs_lt.mp hdist).1]
    exact strictMono_erealCompression.le_iff_le.mp hcomp_lt.le
  exact lt_irrefl (s : EReal) (hs_lt.trans_le hle)

/-- If `z' ↦ Φ (z', u)` converges to `Φ (z, u)` as `z' → z` uniformly for `u ∈ S`, then along
every sequence `zSeq → z` the `limsup` of the extended-real suprema
`sSup ((fun u ↦ (Φ (zSeq n, u) : EReal)) '' S)` is at most
`sSup ((fun u ↦ (Φ (z, u) : EReal)) '' S)`. -/
public theorem limsup_sSup_coe_le_of_tendstoUniformlyOn
    {Z α : Type*} [TopologicalSpace Z] {Φ : Z × α → ℝ} {z : Z} {S : Set α} {zSeq : ℕ → Z}
    (hU : TendstoUniformlyOn (fun (z' : Z) (u : α) ↦ Φ (z', u)) (fun u ↦ Φ (z, u)) (𝓝 z) S)
    (hz : Tendsto zSeq atTop (𝓝 z)) :
    Filter.limsup (fun n ↦ sSup ((fun u ↦ (Φ (zSeq n, u) : EReal)) '' S)) atTop ≤
      sSup ((fun u ↦ (Φ (z, u) : EReal)) '' S) := by
  have hcomp :
      TendstoUniformlyOn (fun (z' : Z) (u : α) ↦ erealCompression ((Φ (z', u) : ℝ) : EReal))
        (fun u ↦ erealCompression ((Φ (z, u) : ℝ) : EReal)) (𝓝 z) S :=
    lipschitzWith_erealCompression_coe.uniformContinuous.comp_tendstoUniformlyOn hU
  exact limsup_sSup_le_of_erealCompression_tendstoUniformlyOn
    (Φ := fun q ↦ (Φ q : EReal)) hcomp hz

end LimsupSufficientConditions

section GeneralScheme

/-- Sequential inner-approximation criterion transferring nonemptiness and extended-real suprema
from `G z` to `A ∩ G z`. -/
public theorem nonemptiness_and_sSup_eq_of_seq
    {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {l : ℕ} {G : X × P → Set (Fin l → X)} {Φ : (X × P) × (Fin l → X) → EReal}
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_limsup : ∀ (z : X × P) (A : Set (Fin l → X)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z)))
    {z : X × P} {A : Set (Fin l → X)}
    (happrox : ∀ u ∈ G z, ∃ (zSeq : ℕ → X × P) (B : ℕ → Set (Fin l → X)),
      Tendsto zSeq atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, u ∈ G (zSeq n) ∧ B n ⊆ A ∩ G z ∧
        ((G (zSeq n)).Nonempty → (B n).Nonempty) ∧
        sSup ((fun v ↦ Φ (zSeq n, v)) '' G (zSeq n)) ≤
          sSup ((fun v ↦ Φ (zSeq n, v)) '' (B n))) :
    ((G z).Nonempty → (A ∩ G z).Nonempty) ∧
      sSup ((fun u ↦ Φ (z, u)) '' G z) = sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z)) := by
  have hne : (G z).Nonempty → (A ∩ G z).Nonempty := by
    rintro ⟨u, hu⟩
    obtain ⟨zSeq, B, _, hev⟩ := happrox u hu
    obtain ⟨n, hu_n, hB_sub, hB_ne, _⟩ := hev.exists
    exact (hB_ne ⟨u, hu_n⟩).mono hB_sub
  refine ⟨hne, le_antisymm ?_ (sSup_le_sSup (Set.image_mono Set.inter_subset_right))⟩
  by_contra! hlt
  obtain ⟨s₁, hs₁_gt, hs₁_lt⟩ := exists_real_btwn_ereal hlt
  obtain ⟨_, ⟨u, hu, rfl⟩, hs₁_u⟩ := lt_sSup_iff.mp hs₁_lt
  obtain ⟨s₂, hs₁₂, hs₂_u⟩ := exists_real_btwn_ereal hs₁_u
  obtain ⟨zSeq, B, hzSeq, hev⟩ := happrox u hu
  have hΦ_ev : ∀ᶠ n in atTop, (s₂ : EReal) < Φ (zSeq n, u) :=
    (hΦ_cont z u hu zSeq hzSeq).eventually (isOpen_Ioi.mem_nhds hs₂_u)
  have hs₂_ev : ∀ᶠ n in atTop, (s₂ : EReal) ≤ sSup ((fun v ↦ Φ (zSeq n, v)) '' (A ∩ G z)) := by
    refine (hΦ_ev.and hev).mono fun n ⟨hs₂_n, hu_n, hB_sub, _, hsup_le⟩ ↦ ?_
    calc
      (s₂ : EReal) ≤ Φ (zSeq n, u) := hs₂_n.le
      _ ≤ sSup ((fun v ↦ Φ (zSeq n, v)) '' G (zSeq n)) :=
        le_sSup (Set.mem_image_of_mem (fun v ↦ Φ (zSeq n, v)) hu_n)
      _ ≤ sSup ((fun v ↦ Φ (zSeq n, v)) '' (B n)) := hsup_le
      _ ≤ sSup ((fun v ↦ Φ (zSeq n, v)) '' (A ∩ G z)) :=
        sSup_le_sSup (Set.image_mono hB_sub)
  have hs₂_le : (s₂ : EReal) ≤ sSup ((fun v ↦ Φ (z, v)) '' (A ∩ G z)) :=
    (Filter.le_limsup_of_frequently_le hs₂_ev.frequently).trans
      (hΦ_limsup z A (hne ⟨u, hu⟩) zSeq hzSeq)
  exact lt_irrefl (s₁ : EReal) (hs₁₂.trans (hs₂_le.trans_lt hs₁_gt))

/-- General separable reduction theorem for extended-real suprema without global nonemptiness of
`G z`: given metric spaces `X` and `P`, a countable subset `Q ⊆ P`, a set-valued map
`G : X × P → Set (Fin l → X)`, and `Φ : (X × P) × (Fin l → X) → EReal` satisfying sequential inner
approximation by `Q`, sequential continuity along `G z`, and sequential upper semicontinuity of
restricted suprema, the family of closed separable subsets `Y ⊆ X` that preserve both nonemptiness
and `sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p))` upon intersecting `G (x, p)` with `Y^l` for all
`x ∈ Y` and `p ∈ P` is a rich family. -/
public theorem isRichFamily_sup_eq_of_general
    {X P : Type*} [MetricSpace X] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : X × P → Set (Fin l → X)}
    {Φ : (X × P) × (Fin l → X) → EReal}
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_limsup : ∀ (z : X × P) (A : Set (Fin l → X)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z))) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P,
        ((G (x, p)).Nonempty → ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)).Nonempty) ∧
        sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sSup ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)))} := by
  refine isRichFamily_iff.mpr ⟨fun _ hY ↦ ⟨hY.1, hY.2.1⟩, ?_, ?_⟩
  · intro Y₀ hY₀
    obtain ⟨C₀, hC₀_cnt, hY₀_sub⟩ := hY₀
    choose D hD_sub hD_cnt hD_ne hD_sup using
      fun z : X × P ↦ exists_countable_subset_sSup_eq (G z) (fun u ↦ Φ (z, u))
    let step : Set X → Set X := fun B ↦
      B ∪ ⋃ x ∈ B, ⋃ p ∈ Q, ⋃ k : Fin l, (fun u : Fin l → X ↦ u k) '' D (x, p)
    let C : ℕ → Set X := Nat.rec C₀ (fun _ B ↦ step B)
    have hC_cnt : ∀ i, (C i).Countable := by
      intro i
      induction i with
      | zero => exact hC₀_cnt
      | succ i ih =>
        refine ih.union (ih.biUnion fun x _ ↦ hQ_cnt.biUnion fun p _ ↦ ?_)
        exact Set.countable_iUnion fun k ↦ (hD_cnt (x, p)).image _
    let Y : Set X := closure (⋃ i, C i)
    have hY_sub : Y₀ ⊆ Y :=
      hY₀_sub.trans (closure_mono (Set.subset_iUnion C 0))
    refine ⟨Y, ⟨isClosed_closure, (Set.countable_iUnion hC_cnt).isSeparable.closure, ?_⟩, hY_sub⟩
    intro x hxY p
    obtain ⟨xSeq, hxSeq_mem, hxSeq_lim⟩ := mem_closure_iff_seq_limit.mp hxY
    choose idx hidx using fun n ↦ Set.mem_iUnion.mp (hxSeq_mem n)
    refine nonemptiness_and_sSup_eq_of_seq hΦ_cont hΦ_limsup fun u hu ↦ ?_
    obtain ⟨pSeq, hpSeq_Q, hpSeq_lim, hev⟩ := hG_seq x p u hu xSeq hxSeq_lim
    refine ⟨fun n ↦ (xSeq n, pSeq n), fun n ↦ D (xSeq n, pSeq n),
      hxSeq_lim.prodMk_nhds hpSeq_lim, hev.mono fun n ⟨hu_n, hG_sub⟩ ↦ ?_⟩
    have hD_Y : D (xSeq n, pSeq n) ⊆ Set.pi Set.univ fun _ : Fin l ↦ Y := by
      intro v hv k _
      have hvk_step : v k ∈ C (idx n + 1) :=
        Set.mem_union_right _ <|
          Set.mem_biUnion (hidx n) <|
            Set.mem_biUnion (hpSeq_Q n) <|
              Set.mem_iUnion.mpr ⟨k, Set.mem_image_of_mem _ hv⟩
      exact subset_closure (Set.mem_iUnion.mpr ⟨idx n + 1, hvk_step⟩)
    refine ⟨hu_n, Set.subset_inter hD_Y ((hD_sub _).trans hG_sub), hD_ne _,
      (hD_sup (xSeq n, pSeq n)).le⟩
  · intro Yseq hmono hYseq
    let Y : Set X := closure (⋃ i, Yseq i)
    refine ⟨isClosed_closure, (IsSeparable.iUnion fun i ↦ (hYseq i).2.1).closure, ?_⟩
    intro x hxY p
    obtain ⟨xSeq, hxSeq_mem, hxSeq_lim⟩ := mem_closure_iff_seq_limit.mp hxY
    choose idx hidx using fun n ↦ Set.mem_iUnion.mp (hxSeq_mem n)
    refine nonemptiness_and_sSup_eq_of_seq hΦ_cont hΦ_limsup fun u hu ↦ ?_
    obtain ⟨pSeq, _, hpSeq_lim, hev⟩ := hG_seq x p u hu xSeq hxSeq_lim
    refine ⟨fun n ↦ (xSeq n, pSeq n),
      fun n ↦ (Set.pi Set.univ fun _ : Fin l ↦ Yseq (idx n)) ∩ G (xSeq n, pSeq n),
      hxSeq_lim.prodMk_nhds hpSeq_lim, hev.mono fun n ⟨hu_n, hG_sub⟩ ↦ ?_⟩
    have hpi_sub :
        (Set.pi Set.univ fun _ : Fin l ↦ Yseq (idx n)) ⊆
          Set.pi Set.univ fun _ : Fin l ↦ Y :=
      fun v hv k hk ↦ subset_closure (Set.mem_iUnion.mpr ⟨idx n, hv k hk⟩)
    have hmem_idx := (hYseq (idx n)).2.2 (xSeq n) (hidx n) (pSeq n)
    exact ⟨hu_n, Set.inter_subset_inter hpi_sub hG_sub, hmem_idx.1, hmem_idx.2.le⟩

/-- Separable reduction theorem for extended-real suprema: if `X` and `P` are metric spaces,
`Q ⊆ P` is countable, every `G z` is nonempty, `G` admits inner sequential approximation with
parameters in `Q`, and `Φ : (X × P) × (Fin l → X) → EReal` is sequentially continuous along `G z`
with sequentially upper semicontinuous restricted suprema, then the family of closed separable
subsets `Y ⊆ X` such that `Y^l ∩ G (x, p)` is nonempty and attains the same supremum of `Φ` as
`G (x, p)` for all `x ∈ Y` and `p ∈ P` is a rich family. -/
public theorem isRichFamily_sup_eq
    {X P : Type*} [MetricSpace X] [MetricSpace P] {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : X × P → Set (Fin l → X)} {Φ : (X × P) × (Fin l → X) → EReal}
    (hG_ne : ∀ z : X × P, (G z).Nonempty)
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X, Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_limsup : ∀ (z : X × P) (A : Set (Fin l → X)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z))) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P,
        ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)).Nonempty ∧
        sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sSup ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)))} := by
  convert isRichFamily_sup_eq_of_general hQ_cnt hG_seq hΦ_cont hΦ_limsup using 1
  ext Y; simp [hG_ne]

/-- Dual separable reduction theorem for extended-real infima without global nonemptiness of `G z`:
under inner sequential approximation of `G` by `Q`, sequential continuity of `Φ` along `G z`, and
sequential lower semicontinuity of restricted infima, the family of closed separable subsets
`Y ⊆ X` preserving both nonemptiness and `sInf ((fun u ↦ Φ ((x, p), u)) '' G (x, p))` upon
intersecting `G (x, p)` with `Y^l` for all `x ∈ Y` and `p ∈ P` is a rich family. -/
public theorem isRichFamily_inf_eq_of_general
    {X P : Type*} [MetricSpace X] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : X × P → Set (Fin l → X)}
    {Φ : (X × P) × (Fin l → X) → EReal}
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_liminf : ∀ (z : X × P) (A : Set (Fin l → X)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      sInf ((fun u ↦ Φ (z, u)) '' (A ∩ G z)) ≤
        Filter.liminf (fun n ↦ sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P,
        ((G (x, p)).Nonempty → ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)).Nonempty) ∧
        sInf ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sInf ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)))} := by
  have hsup := isRichFamily_sup_eq_of_general (Φ := fun q ↦ -Φ q) hQ_cnt hG_seq
    (fun z u hu zSeq hz ↦ (hΦ_cont z u hu zSeq hz).neg)
    (fun z A hAG zSeq hz ↦ by
      simp only [sSup_image_neg_eq_neg_sInf, limsup_neg_eq_neg_liminf, EReal.neg_le_neg_iff]
      exact hΦ_liminf z A hAG zSeq hz)
  convert hsup using 1
  ext Y
  simp only [Set.mem_ofPred_eq, sSup_image_neg_eq_neg_sInf, neg_inj]

/-- Dual separable reduction theorem for extended-real infima: if every `G z` is nonempty, `G`
satisfies inner sequential approximation with parameters in a countable set `Q ⊆ P`, and
`Φ : (X × P) × (Fin l → X) → EReal` is sequentially continuous along `G z` with sequentially lower
semicontinuous restricted infima, then the family of closed separable subsets `Y ⊆ X` such that
`Y^l ∩ G (x, p)` is nonempty and attains the same infimum of `Φ` as `G (x, p)` for all `x ∈ Y` and
`p ∈ P` is a rich family. -/
public theorem isRichFamily_inf_eq
    {X P : Type*} [MetricSpace X] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : X × P → Set (Fin l → X)}
    {Φ : (X × P) × (Fin l → X) → EReal}
    (hG_ne : ∀ z : X × P, (G z).Nonempty)
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_liminf : ∀ (z : X × P) (A : Set (Fin l → X)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      sInf ((fun u ↦ Φ (z, u)) '' (A ∩ G z)) ≤
        Filter.liminf (fun n ↦ sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P,
        ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)).Nonempty ∧
        sInf ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sInf ((fun u ↦ Φ ((x, p), u)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ Y) ∩ G (x, p)))} := by
  have hgen := isRichFamily_inf_eq_of_general hQ_cnt hG_seq hΦ_cont hΦ_liminf
  convert hgen using 1
  ext Y
  simp [hG_ne]

private lemma image_finOne_preimage {X β : Type*} (f : X → β) (S : Set X) :
    (fun u : Fin 1 → X ↦ f (u 0)) '' {u : Fin 1 → X | u 0 ∈ S} = f '' S := by
  ext b
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u 0, hu, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun _ ↦ x, hx, rfl⟩

private lemma pi_finOne_inter_preimage {X : Type*} (Y S : Set X) :
    (Set.pi Set.univ fun _ : Fin 1 ↦ Y) ∩ {u : Fin 1 → X | u 0 ∈ S} =
      {u : Fin 1 → X | u 0 ∈ Y ∩ S} := by
  ext u
  simp [Fin.forall_fin_one]

/-- One-variable (`G : X × P → Set X`, `Φ : (X × P) × X → EReal`) separable reduction theorem for
extended-real suprema without global nonemptiness of `G z`. -/
public theorem isRichFamily_sup_eq_one_of_general
    {X P : Type*} [MetricSpace X] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {G : X × P → Set X}
    {Φ : (X × P) × X → EReal}
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_limsup : ∀ (z : X × P) (A : Set X), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z))) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P,
        ((G (x, p)).Nonempty → (Y ∩ G (x, p)).Nonempty) ∧
        sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sSup ((fun u ↦ Φ ((x, p), u)) '' (Y ∩ G (x, p)))} := by
  let G₁ : X × P → Set (Fin 1 → X) := fun z ↦ {u | u 0 ∈ G z}
  let Φ₁ : (X × P) × (Fin 1 → X) → EReal := fun q ↦ Φ (q.1, q.2 0)
  have hgen := isRichFamily_sup_eq_of_general (G := G₁) (Φ := Φ₁) hQ_cnt
    (fun x p u hu xSeq hx ↦ by
      obtain ⟨pSeq, hpQ, hp_lim, hev⟩ := hG_seq x p (u 0) hu xSeq hx
      exact ⟨pSeq, hpQ, hp_lim, hev.mono fun n ⟨hu_n, hsub⟩ ↦ ⟨hu_n, fun v hv ↦ hsub hv⟩⟩)
    (fun z u hu zSeq hz ↦ hΦ_cont z (u 0) hu zSeq hz)
    (fun z A₁ hA₁ zSeq hz ↦ by
      let A : Set X := (fun u : Fin 1 → X ↦ u 0) '' A₁
      have himg : ∀ z' : X × P,
          (fun u ↦ Φ₁ (z', u)) '' (A₁ ∩ G₁ z) = (fun v ↦ Φ (z', v)) '' (A ∩ G z) := by
        intro z'
        ext b
        refine ⟨?_, ?_⟩
        · rintro ⟨u, ⟨huA, huG⟩, rfl⟩
          exact ⟨u 0, ⟨⟨u, huA, rfl⟩, huG⟩, rfl⟩
        · rintro ⟨v, ⟨⟨u, huA, rfl⟩, huG⟩, rfl⟩
          exact ⟨u, ⟨huA, huG⟩, rfl⟩
      have hAG : (A ∩ G z).Nonempty := by
        obtain ⟨u, huA, huG⟩ := hA₁
        exact ⟨u 0, ⟨u, huA, rfl⟩, huG⟩
      simpa only [himg] using hΦ_limsup z A hAG zSeq hz)
  convert hgen using 1
  ext Y
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    forall_congr' fun p ↦ ?_
  have hne₁ : (G₁ (x, p)).Nonempty ↔ (G (x, p)).Nonempty :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, hv⟩⟩
  have hne₂ :
      ((Set.pi Set.univ fun _ : Fin 1 ↦ Y) ∩ G₁ (x, p)).Nonempty ↔ (Y ∩ G (x, p)).Nonempty := by
    rw [pi_finOne_inter_preimage]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, hv⟩⟩
  have hsup₁ :
      (fun u : Fin 1 → X ↦ Φ₁ ((x, p), u)) '' G₁ (x, p) =
        (fun v : X ↦ Φ ((x, p), v)) '' G (x, p) :=
    image_finOne_preimage (fun v ↦ Φ ((x, p), v)) (G (x, p))
  have hsup₂ :
      (fun u : Fin 1 → X ↦ Φ₁ ((x, p), u)) ''
          ((Set.pi Set.univ fun _ : Fin 1 ↦ Y) ∩ G₁ (x, p)) =
        (fun v : X ↦ Φ ((x, p), v)) '' (Y ∩ G (x, p)) := by
    rw [pi_finOne_inter_preimage]
    exact image_finOne_preimage (fun v ↦ Φ ((x, p), v)) (Y ∩ G (x, p))
  rw [hne₁, hne₂, hsup₁, hsup₂]

/-- One-variable (`G : X × P → Set X`, `Φ : (X × P) × X → EReal`) separable reduction theorem for
extended-real suprema when every `G z` is nonempty. -/
public theorem isRichFamily_sup_eq_one
    {X P : Type*} [MetricSpace X] [MetricSpace P] {Q : Set P} (hQ_cnt : Q.Countable)
    {G : X × P → Set X} {Φ : (X × P) × X → EReal} (hG_ne : ∀ z : X × P, (G z).Nonempty)
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X, Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_limsup : ∀ (z : X × P) (A : Set X), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u)) '' (A ∩ G z))) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P, (Y ∩ G (x, p)).Nonempty ∧
        sSup ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sSup ((fun u ↦ Φ ((x, p), u)) '' (Y ∩ G (x, p)))} := by
  convert isRichFamily_sup_eq_one_of_general hQ_cnt hG_seq hΦ_cont hΦ_limsup using 1
  ext Y; simp [hG_ne]

/-- One-variable (`G : X × P → Set X`, `Φ : (X × P) × X → EReal`) dual separable reduction theorem
for extended-real infima without global nonemptiness of `G z`. -/
public theorem isRichFamily_inf_eq_one_of_general
    {X P : Type*} [MetricSpace X] [MetricSpace P] {Q : Set P} (hQ_cnt : Q.Countable)
    {G : X × P → Set X} {Φ : (X × P) × X → EReal}
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X, Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_liminf : ∀ (z : X × P) (A : Set X), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      sInf ((fun u ↦ Φ (z, u)) '' (A ∩ G z)) ≤
        Filter.liminf (fun n ↦ sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P, ((G (x, p)).Nonempty → (Y ∩ G (x, p)).Nonempty) ∧
        sInf ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sInf ((fun u ↦ Φ ((x, p), u)) '' (Y ∩ G (x, p)))} := by
  have hsup := isRichFamily_sup_eq_one_of_general (Φ := fun q ↦ -Φ q) hQ_cnt hG_seq
    (fun z u hu zSeq hz ↦ (hΦ_cont z u hu zSeq hz).neg)
    (fun z A hAG zSeq hz ↦ by
      simp only [sSup_image_neg_eq_neg_sInf, limsup_neg_eq_neg_liminf, EReal.neg_le_neg_iff]
      exact hΦ_liminf z A hAG zSeq hz)
  convert hsup using 1
  ext Y; simp only [sSup_image_neg_eq_neg_sInf, neg_inj]

/-- One-variable (`G : X × P → Set X`, `Φ : (X × P) × X → EReal`) dual separable reduction theorem
for extended-real infima when every `G z` is nonempty. -/
public theorem isRichFamily_inf_eq_one
    {X P : Type*} [MetricSpace X] [MetricSpace P] {Q : Set P} (hQ_cnt : Q.Countable)
    {G : X × P → Set X} {Φ : (X × P) × X → EReal} (hG_ne : ∀ z : X × P, (G z).Nonempty)
    (hG_seq : ∀ (x : X) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X, Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hΦ_cont : ∀ (z : X × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u)) atTop (𝓝 (Φ (z, u))))
    (hΦ_liminf : ∀ (z : X × P) (A : Set X), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X × P, Tendsto zSeq atTop (𝓝 z) →
      sInf ((fun u ↦ Φ (z, u)) '' (A ∩ G z)) ≤
        Filter.liminf (fun n ↦ sInf ((fun u ↦ Φ (zSeq n, u)) '' (A ∩ G z))) atTop) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ p : P, (Y ∩ G (x, p)).Nonempty ∧
        sInf ((fun u ↦ Φ ((x, p), u)) '' G (x, p)) =
          sInf ((fun u ↦ Φ ((x, p), u)) '' (Y ∩ G (x, p)))} := by
  convert isRichFamily_inf_eq_one_of_general hQ_cnt hG_seq hΦ_cont hΦ_liminf using 1
  ext Y; simp [hG_ne]

end GeneralScheme

end Papers.arxiv_2205_01599
