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

/-!
# Product-Space Separable Determinacy Scheme

This module formalizes the Cartesian-product separable reduction scheme for extended-real and
real-valued suprema over set-valued constraint maps on `X₁ × P`, showing that under uniform
continuity in the second factor `X₂` (either in metric sense for real-valued objectives or on
`EReal` via uniform convergence of `erealCompression`) one obtains a rich family of closed
separable subsets of `X₁ × X₂` consisting exclusively of rectangular products `Y₁ ×ˢ Y₂`. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_01599.continuousAt_sSup_of_erealCompression_tendstoUniformlyOn`: continuity
  of `y' ↦ sSup ((fun u ↦ ψ u y') '' S)` at `y` whenever `erealCompression (ψ u y')` converges to
  `erealCompression (ψ u y)` uniformly on a superset `S₀ ⊇ S`.
- `Papers.arxiv_2205_01599.tendstoUniformlyOn_erealCompression_coe_of_lipschitz`: uniform
  convergence of `y' ↦ erealCompression (g u y' : EReal)` on `S` at `y` from a uniform Lipschitz
  bound `|g u y' - g u y| ≤ C * dist y' y`.
- `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq`: richness of the family of rectangular
  closed separable subsets `Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` preserving nonemptiness and
  `sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p))` upon intersecting `G (x, p)` with `Y₁^l` for all
  `x ∈ Y₁`, `y ∈ Y₂`, and `p ∈ P`.
- `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_real`: literal real-valued product-space
  separable reduction theorem under metric uniform continuity in `X₂`.
- `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_one_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_one`: one-variable (`l = 1`) product
  specializations with `Y₁ ∩ G (x, p)` in place of `Y₁^l ∩ G (x, p)`.
- `Papers.arxiv_2205_01599.ne_univ_of_mem_isRichFamily_prod_lp_real_two`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_ball_norm_sub_sup_lp_real_two`,
  `Papers.arxiv_2205_01599.exists_nonempty_proper_prod_ball_norm_sub_sup_lp_real_two`: concrete
  non-vacuity witnesses on the non-separable product Hilbert space
  `lp (fun _ : ℝ ↦ ℝ) 2 × lp (fun _ : ℝ ↦ ℝ) 2`.

## Source correspondence

Anchored to M. Fabian, A. Ioffe, and J. P. Revalski, *A general scheme for separably reducible
properties*, `arXiv:2205.01599v1`:

- Section 2, lines 254–274, Theorem 2.4:
  `Papers.arxiv_2205_01599.continuousAt_sSup_of_erealCompression_tendstoUniformlyOn`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_real`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_one_of_general`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_sup_eq_one`.
- Section 4, lines 428–430 (uniform continuity in the second variable from Lipschitz dependence):
  `Papers.arxiv_2205_01599.tendstoUniformlyOn_erealCompression_coe_of_lipschitz`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01599

open Filter Set TopologicalSpace
open scoped Topology

section UniformSupContinuity

private lemma erealCompression_sSup_le_add
    {α : Type*} {g₁ g₂ : α → EReal} {S : Set α} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ u ∈ S, erealCompression (g₁ u) ≤ erealCompression (g₂ u) + η) :
    erealCompression (sSup (g₁ '' S)) ≤ erealCompression (sSup (g₂ '' S)) + η := by
  let c : ℝ := erealCompression (sSup (g₂ '' S)) + η
  by_cases hc_top : 1 ≤ c
  · exact (erealCompression_mem_Icc (sSup (g₁ '' S))).2.trans hc_top
  · have hc_low : -1 ≤ c := by
      have hlow := (erealCompression_mem_Icc (sSup (g₂ '' S))).1
      linarith
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨hc_low, le_of_not_ge hc_top⟩
    let b : EReal := erealDecompression c
    have hb : erealCompression b = c := erealCompression_erealDecompression hc_mem
    have hsup_le : sSup (g₁ '' S) ≤ b := by
      refine sSup_le ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu₂ : erealCompression (g₂ u) ≤ erealCompression (sSup (g₂ '' S)) :=
        monotone_erealCompression (le_sSup (Set.mem_image_of_mem g₂ hu))
      have hu₁ : erealCompression (g₁ u) ≤ erealCompression b := by
        rw [hb]
        exact (h u hu).trans (add_le_add_left hu₂ η)
      exact strictMono_erealCompression.le_iff_le.mp hu₁
    simpa only [hb] using monotone_erealCompression hsup_le

/-- If `y' ↦ erealCompression (ψ u y')` converges to `erealCompression (ψ u y)` as `y' → y`
uniformly for `u ∈ S₀`, then for every subset `S ⊆ S₀` the extended-real supremum
`y' ↦ sSup ((fun u ↦ ψ u y') '' S)` is continuous at `y`. -/
public theorem continuousAt_sSup_of_erealCompression_tendstoUniformlyOn
    {X₂ α : Type*} [TopologicalSpace X₂] {ψ : α → X₂ → EReal} {y : X₂} {S₀ S : Set α}
    (hS : S ⊆ S₀)
    (hU : TendstoUniformlyOn (fun (y' : X₂) (u : α) ↦ erealCompression (ψ u y'))
      (fun u ↦ erealCompression (ψ u y)) (𝓝 y) S₀) :
    ContinuousAt (fun y' ↦ sSup ((fun u ↦ ψ u y') '' S)) y := by
  let f : X₂ → EReal := fun y' ↦ sSup ((fun u ↦ ψ u y') '' S)
  rw [EReal.isClosedEmbedding_erealCompression.isInducing.continuousAt_iff]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hU_S := hU.mono hS
  have hev := Metric.tendstoUniformlyOn_iff.mp hU_S (ε / 2) (half_pos hε)
  refine hev.mono fun y' hy' ↦ ?_
  have hle₁ : erealCompression (f y') ≤ erealCompression (f y) + ε / 2 := by
    refine erealCompression_sSup_le_add (half_pos hε).le fun u hu ↦ ?_
    have hd : |erealCompression (ψ u y) - erealCompression (ψ u y')| < ε / 2 := by
      simpa only [Real.dist_eq] using hy' u hu
    linarith [(abs_lt.mp hd).1]
  have hle₂ : erealCompression (f y) ≤ erealCompression (f y') + ε / 2 := by
    refine erealCompression_sSup_le_add (half_pos hε).le fun u hu ↦ ?_
    have hd : |erealCompression (ψ u y) - erealCompression (ψ u y')| < ε / 2 := by
      simpa only [Real.dist_eq] using hy' u hu
    linarith [(abs_lt.mp hd).2]
  rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If a family of real-valued functions `g : α → X₂ → ℝ` on a pseudometric space `X₂` satisfies a
uniform Lipschitz estimate `|g u y' - g u y| ≤ C * dist y' y` at `y` for all `u ∈ S`, then the
compressed family `y' ↦ erealCompression (g u y' : EReal)` converges to
`erealCompression (g u y : EReal)` as `y' → y` uniformly on `S`. -/
public theorem tendstoUniformlyOn_erealCompression_coe_of_lipschitz
    {X₂ α : Type*} [PseudoMetricSpace X₂] {g : α → X₂ → ℝ} {S : Set α} {y : X₂} {C : ℝ}
    (h : ∀ u ∈ S, ∀ y' : X₂, |g u y' - g u y| ≤ C * dist y' y) :
    TendstoUniformlyOn (fun (y' : X₂) (u : α) ↦ erealCompression (g u y' : EReal))
      (fun u ↦ erealCompression (g u y : EReal)) (𝓝 y) S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let K : ℝ := max C 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds y (div_pos hε hK_pos)) fun y' hy' u hu ↦ ?_
  rw [Metric.mem_ball] at hy'
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |erealCompression (g u y' : EReal) - erealCompression (g u y : EReal)|
        ≤ |g u y' - g u y| := abs_erealCompression_coe_sub_le (g u y') (g u y)
    _ ≤ C * dist y' y := h u hu y'
    _ ≤ K * dist y' y := mul_le_mul_of_nonneg_right (le_max_left C 1) dist_nonneg
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hy' hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

end UniformSupContinuity

section ProductScheme

private lemma extend_sup_eq_of_subset_closure
    {X₁ X₂ P : Type*} [MetricSpace X₂]
    {l : ℕ} {G : X₁ × P → Set (Fin l → X₁)}
    {Φ : (X₁ × P) × (Fin l → X₁) × X₂ → EReal}
    (hPhi_unif : ∀ (z : X₁ × P) (y : X₂),
      TendstoUniformlyOn (fun (y' : X₂) (u : Fin l → X₁) ↦ erealCompression (Φ (z, u, y')))
        (fun u ↦ erealCompression (Φ (z, u, y))) (𝓝 y) (G z))
    {Y₁ : Set X₁} {Y₂ D : Set X₂} (hD_ne : D.Nonempty) (hY₂_sub : Y₂ ⊆ closure D)
    (hD_eq : ∀ y₀ ∈ D, ∀ x ∈ Y₁, ∀ p : P,
      ((G (x, p)).Nonempty → ((Set.pi Set.univ fun _ : Fin l ↦ Y₁) ∩ G (x, p)).Nonempty) ∧
      sSup ((fun u ↦ Φ ((x, p), u, y₀)) '' G (x, p)) =
        sSup ((fun u ↦ Φ ((x, p), u, y₀)) ''
          ((Set.pi Set.univ fun _ : Fin l ↦ Y₁) ∩ G (x, p)))) :
    ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ p : P,
      ((G (x, p)).Nonempty → ((Set.pi Set.univ fun _ : Fin l ↦ Y₁) ∩ G (x, p)).Nonempty) ∧
      sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
        sSup ((fun u ↦ Φ ((x, p), u, y)) ''
          ((Set.pi Set.univ fun _ : Fin l ↦ Y₁) ∩ G (x, p))) := by
  intro x hx y hy p
  obtain ⟨y₀, hy₀⟩ := hD_ne
  refine ⟨(hD_eq y₀ hy₀ x hx p).1, ?_⟩
  obtain ⟨ySeq, hySeq_mem, hySeq_lim⟩ := mem_closure_iff_seq_limit.mp (hY₂_sub hy)
  let lhs : X₂ → EReal := fun y' ↦ sSup ((fun u ↦ Φ ((x, p), u, y')) '' G (x, p))
  let rhs : X₂ → EReal := fun y' ↦
    sSup ((fun u ↦ Φ ((x, p), u, y')) ''
      ((Set.pi Set.univ fun _ : Fin l ↦ Y₁) ∩ G (x, p)))
  have hcont_lhs : ContinuousAt lhs y :=
    continuousAt_sSup_of_erealCompression_tendstoUniformlyOn Set.Subset.rfl (hPhi_unif (x, p) y)
  have hcont_rhs : ContinuousAt rhs y :=
    continuousAt_sSup_of_erealCompression_tendstoUniformlyOn Set.inter_subset_right
      (hPhi_unif (x, p) y)
  have htend_lhs : Tendsto (fun n ↦ lhs (ySeq n)) atTop (𝓝 (lhs y)) :=
    hcont_lhs.tendsto.comp hySeq_lim
  have htend_rhs : Tendsto (fun n ↦ rhs (ySeq n)) atTop (𝓝 (rhs y)) :=
    hcont_rhs.tendsto.comp hySeq_lim
  have heq_seq : (fun n ↦ lhs (ySeq n)) = fun n ↦ rhs (ySeq n) :=
    funext fun n ↦ (hD_eq (ySeq n) (hySeq_mem n) x hx p).2
  rw [heq_seq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma iUnion_add_eq_iUnion {α : Type*} {F : ℕ → Set α} (hmono : Monotone F) (n₀ : ℕ) :
    (⋃ m, F (n₀ + m)) = ⋃ n, F n := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.iUnion_subset fun m ↦ Set.subset_iUnion F (n₀ + m)
  · exact Set.iUnion_subset fun n ↦
      (hmono (Nat.le_add_left n n₀)).trans (Set.subset_iUnion (fun m ↦ F (n₀ + m)) n)

/-- Product-space separable reduction theorem for extended-real suprema without global nonemptiness
of `G z`: given metric spaces `X₁`, `X₂`, and `P`, a countable subset `Q ⊆ P`, a set-valued map
`G : X₁ × P → Set (Fin l → X₁)` satisfying sequential inner approximation by `Q`, and
`Φ : (X₁ × P) × (Fin l → X₁) × X₂ → EReal` satisfying sequential continuity along `G z` and
sequential upper semicontinuity of restricted suprema for each fixed `y : X₂` together with
compressed uniform continuity in `y` on `G z`, the family of rectangular closed separable subsets
`Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` preserving both nonemptiness and
`sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p))` upon intersecting `G (x, p)` with `Y₁^l` for all
`x ∈ Y₁`, `y ∈ Y₂`, and `p ∈ P` is a rich family on `X₁ × X₂`. -/
public theorem isRichFamily_prod_sup_eq_of_general
    {X₁ X₂ P : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : X₁ × P → Set (Fin l → X₁)}
    {Φ : (X₁ × P) × (Fin l → X₁) × X₂ → EReal}
    (hG_seq : ∀ (x : X₁) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X₁,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hPhi_cont : ∀ (y : X₂) (z : X₁ × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X₁ × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u, y)) atTop (𝓝 (Φ (z, u, y))))
    (hPhi_limsup : ∀ (y : X₂) (z : X₁ × P) (A : Set (Fin l → X₁)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X₁ × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u, y)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u, y)) '' (A ∩ G z)))
    (hPhi_unif : ∀ (z : X₁ × P) (y : X₂),
      TendstoUniformlyOn (fun (y' : X₂) (u : Fin l → X₁) ↦ erealCompression (Φ (z, u, y')))
        (fun u ↦ erealCompression (Φ (z, u, y))) (𝓝 y) (G z)) :
    IsRichFamily {Y : Set (X₁ × X₂) |
      ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ IsSeparable Y₁ ∧ IsClosed Y₂ ∧ IsSeparable Y₂ ∧
        Y = Y₁ ×ˢ Y₂ ∧
        ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ p : P,
          ((G (x, p)).Nonempty →
            ((Set.pi Set.univ fun _ ↦ Y₁) ∩ G (x, p)).Nonempty) ∧
          sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
            sSup ((fun u ↦ Φ ((x, p), u, y)) ''
              ((Set.pi Set.univ fun _ ↦ Y₁) ∩ G (x, p)))} := by
  let ℛ_slice : X₂ → Set (Set X₁) := fun y ↦
    {A : Set X₁ | IsClosed A ∧ IsSeparable A ∧
      ∀ x ∈ A, ∀ p : P,
        ((G (x, p)).Nonempty → ((Set.pi Set.univ fun _ : Fin l ↦ A) ∩ G (x, p)).Nonempty) ∧
        sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
          sSup ((fun u ↦ Φ ((x, p), u, y)) ''
            ((Set.pi Set.univ fun _ : Fin l ↦ A) ∩ G (x, p)))}
  have hℛ_slice : ∀ y : X₂, IsRichFamily (ℛ_slice y) := fun y ↦
    isRichFamily_sup_eq_of_general (Φ := fun q ↦ Φ (q.1, q.2, y)) hQ_cnt hG_seq
      (hPhi_cont y) (hPhi_limsup y)
  have hempty_mem :
      ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ IsSeparable Y₁ ∧ IsClosed Y₂ ∧ IsSeparable Y₂ ∧
        (∅ : Set (X₁ × X₂)) = Y₁ ×ˢ Y₂ ∧
        ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ p : P,
          ((G (x, p)).Nonempty →
            ((Set.pi Set.univ fun _ : Fin l ↦ Y₁) ∩ G (x, p)).Nonempty) ∧
          sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
            sSup ((fun u ↦ Φ ((x, p), u, y)) ''
              ((Set.pi Set.univ fun _ : Fin l ↦ Y₁) ∩ G (x, p))) :=
    ⟨∅, ∅, isClosed_empty, Set.countable_empty.isSeparable, isClosed_empty,
      Set.countable_empty.isSeparable, Set.empty_prod.symm, fun _ hx ↦ False.elim hx⟩
  rw [isRichFamily_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro Y ⟨Y₁, Y₂, hY₁_cl, hY₁_sep, hY₂_cl, hY₂_sep, rfl, _⟩
    exact ⟨hY₁_cl.prod hY₂_cl, hY₁_sep.prod hY₂_sep⟩
  · intro Y₀ hY₀
    rcases Y₀.eq_empty_or_nonempty with rfl | ⟨⟨x₀, y₀⟩, hxy₀⟩
    · exact ⟨∅, hempty_mem, Set.Subset.rfl⟩
    · let Y₁₀ : Set X₁ := closure (Prod.fst '' Y₀)
      let Y₂ : Set X₂ := closure (Prod.snd '' Y₀)
      have hY₁₀_sep : IsSeparable Y₁₀ := (hY₀.image continuous_fst).closure
      have hY₂_sep : IsSeparable Y₂ := (hY₀.image continuous_snd).closure
      have ⟨C₂, hC₂_cnt, hY₂_sub_C₂⟩ := hY₂_sep
      let D : Set X₂ := insert y₀ C₂
      have hD_cnt : Countable D := (hC₂_cnt.insert y₀).to_subtype
      have hD_ne_sub : Nonempty D := ⟨⟨y₀, Set.mem_insert y₀ C₂⟩⟩
      have hY₂_sub_D : Y₂ ⊆ closure D :=
        hY₂_sub_C₂.trans (closure_mono (Set.subset_insert y₀ C₂))
      have hInter : IsRichFamily (⋂ d : D, ℛ_slice d.1) :=
        richFamily_iInter fun d : D ↦ hℛ_slice d.1
      obtain ⟨Y₁, hY₁_mem, hY₁₀_sub⟩ := hInter.exists_superset hY₁₀_sep
      have hY₁_d0 := Set.mem_iInter.mp hY₁_mem ⟨y₀, Set.mem_insert y₀ C₂⟩
      have hY₀_sub : Y₀ ⊆ Y₁ ×ˢ Y₂ := fun z hz ↦
        ⟨hY₁₀_sub (subset_closure (Set.mem_image_of_mem Prod.fst hz)),
          subset_closure (Set.mem_image_of_mem Prod.snd hz)⟩
      refine ⟨Y₁ ×ˢ Y₂, ⟨Y₁, Y₂, hY₁_d0.1, hY₁_d0.2.1, isClosed_closure, hY₂_sep, rfl, ?_⟩,
        hY₀_sub⟩
      refine extend_sup_eq_of_subset_closure hPhi_unif (Set.insert_nonempty y₀ C₂) hY₂_sub_D ?_
      intro d hd x hx p
      exact (Set.mem_iInter.mp hY₁_mem ⟨d, hd⟩).2.2 x hx p
  · intro W hW_mono hW
    by_cases hex : ∃ n₀, (W n₀).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hex
      let L : ℕ → Set X₁ := fun m ↦ Prod.fst '' W (n₀ + m)
      let M : ℕ → Set X₂ := fun m ↦ Prod.snd '' W (n₀ + m)
      have hL_mono : Monotone L := fun m₁ m₂ hm ↦
        Set.image_mono (hW_mono (Nat.add_le_add_left hm n₀))
      have hM_mono : Monotone M := fun m₁ m₂ hm ↦
        Set.image_mono (hW_mono (Nat.add_le_add_left hm n₀))
      have hLM : ∀ m : ℕ,
          (L m).Nonempty ∧ (M m).Nonempty ∧ IsClosed (L m) ∧ IsSeparable (L m) ∧
            IsClosed (M m) ∧ IsSeparable (M m) ∧ W (n₀ + m) = L m ×ˢ M m ∧
            ∀ x ∈ L m, ∀ y ∈ M m, ∀ p : P,
              ((G (x, p)).Nonempty →
                ((Set.pi Set.univ fun _ : Fin l ↦ L m) ∩ G (x, p)).Nonempty) ∧
              sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
                sSup ((fun u ↦ Φ ((x, p), u, y)) ''
                  ((Set.pi Set.univ fun _ : Fin l ↦ L m) ∩ G (x, p))) := by
        intro m
        have hWm_ne : (W (n₀ + m)).Nonempty := hn₀.mono (hW_mono (Nat.le_add_right n₀ m))
        obtain ⟨A, B, hA_cl, hA_sep, hB_cl, hB_sep, hEq, hprop⟩ := hW (n₀ + m)
        obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hWm_ne
        rw [hEq] at hab₀
        have hA_ne : A.Nonempty := ⟨a₀, hab₀.1⟩
        have hB_ne : B.Nonempty := ⟨b₀, hab₀.2⟩
        have hLA : L m = A := by
          dsimp [L]
          rw [hEq, Set.fst_image_prod A hB_ne]
        have hMB : M m = B := by
          dsimp [M]
          rw [hEq, Set.snd_image_prod hA_ne B]
        rw [hLA, hMB]
        exact ⟨hA_ne, hB_ne, hA_cl, hA_sep, hB_cl, hB_sep, hEq, hprop⟩
      let Y₁ : Set X₁ := closure (⋃ m, L m)
      let Y₂ : Set X₂ := closure (⋃ m, M m)
      have hUnion_W : (⋃ n, W n) = (⋃ m, L m) ×ˢ (⋃ m, M m) := by
        rw [← iUnion_add_eq_iUnion hW_mono n₀]
        ext ⟨x, y⟩
        simp only [Set.mem_iUnion, Set.mem_prod]
        refine ⟨?_, ?_⟩
        · rintro ⟨m, hm⟩
          rw [(hLM m).2.2.2.2.2.2.1] at hm
          exact ⟨⟨m, hm.1⟩, ⟨m, hm.2⟩⟩
        · rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
          refine ⟨max m₁ m₂, ?_⟩
          rw [(hLM (max m₁ m₂)).2.2.2.2.2.2.1]
          exact ⟨hL_mono (le_max_left m₁ m₂) hm₁, hM_mono (le_max_right m₁ m₂) hm₂⟩
      have hcl_eq : closure (⋃ n, W n) = Y₁ ×ˢ Y₂ := by
        rw [hUnion_W, closure_prod_eq]
      have hD_ne : (⋃ m, M m).Nonempty :=
        (hLM 0).2.1.mono (Set.subset_iUnion M 0)
      have hY₁_slice : ∀ y₀ ∈ ⋃ m, M m, Y₁ ∈ ℛ_slice y₀ := by
        intro y₀ hy₀
        obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hy₀
        have hY₁_shift : Y₁ = closure (⋃ k, L (m₀ + k)) := by
          dsimp [Y₁]
          rw [iUnion_add_eq_iUnion hL_mono m₀]
        rw [hY₁_shift]
        refine (hℛ_slice y₀).closure_iUnion_mem
          (fun k₁ k₂ hk ↦ hL_mono (Nat.add_le_add_left hk m₀)) fun k ↦ ?_
        have hy₀_mk : y₀ ∈ M (m₀ + k) := hM_mono (Nat.le_add_right m₀ k) hm₀
        have hmk := hLM (m₀ + k)
        exact ⟨hmk.2.2.1, hmk.2.2.2.1, fun x hx p ↦ hmk.2.2.2.2.2.2.2 x hx y₀ hy₀_mk p⟩
      refine ⟨Y₁, Y₂, isClosed_closure,
        (IsSeparable.iUnion fun m ↦ (hLM m).2.2.2.1).closure,
        isClosed_closure,
        (IsSeparable.iUnion fun m ↦ (hLM m).2.2.2.2.2.1).closure,
        hcl_eq, ?_⟩
      exact extend_sup_eq_of_subset_closure hPhi_unif hD_ne Set.Subset.rfl
        fun y₀ hy₀ x hx p ↦ (hY₁_slice y₀ hy₀).2.2 x hx p
    · push Not at hex
      have hUnion_empty : (⋃ n, W n) = ∅ := by
        simp [hex]
      rw [hUnion_empty, closure_empty]
      exact hempty_mem

/-- Product-space separable reduction theorem for extended-real suprema: if `X₁`, `X₂`, and `P` are
metric spaces, `Q ⊆ P` is countable, every `G z` is nonempty, `G : X₁ × P → Set (Fin l → X₁)`
admits inner sequential approximation with parameters in `Q`, and
`Φ : (X₁ × P) × (Fin l → X₁) × X₂ → EReal` satisfies sequential continuity along `G z` and
sequential upper semicontinuity of restricted suprema for each fixed `y : X₂` together with
compressed uniform continuity in `y` on `G z`, then the family of rectangular closed separable
subsets `Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` such that `Y₁^l ∩ G (x, p)` is nonempty and attains the same supremum
of `Φ` as `G (x, p)` for all `x ∈ Y₁`, `y ∈ Y₂`, and `p ∈ P` is a rich family on `X₁ × X₂`. -/
public theorem isRichFamily_prod_sup_eq
    {X₁ X₂ P : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : X₁ × P → Set (Fin l → X₁)}
    {Φ : (X₁ × P) × (Fin l → X₁) × X₂ → EReal}
    (hG_ne : ∀ z : X₁ × P, (G z).Nonempty)
    (hG_seq : ∀ (x : X₁) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X₁,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hPhi_cont : ∀ (y : X₂) (z : X₁ × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X₁ × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u, y)) atTop (𝓝 (Φ (z, u, y))))
    (hPhi_limsup : ∀ (y : X₂) (z : X₁ × P) (A : Set (Fin l → X₁)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X₁ × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u, y)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u, y)) '' (A ∩ G z)))
    (hPhi_unif : ∀ (z : X₁ × P) (y : X₂),
      TendstoUniformlyOn (fun (y' : X₂) (u : Fin l → X₁) ↦ erealCompression (Φ (z, u, y')))
        (fun u ↦ erealCompression (Φ (z, u, y))) (𝓝 y) (G z)) :
    IsRichFamily {Y : Set (X₁ × X₂) |
      ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ IsSeparable Y₁ ∧ IsClosed Y₂ ∧ IsSeparable Y₂ ∧
        Y = Y₁ ×ˢ Y₂ ∧
        ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ p : P,
          ((Set.pi Set.univ fun _ ↦ Y₁) ∩ G (x, p)).Nonempty ∧
          sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
            sSup ((fun u ↦ Φ ((x, p), u, y)) ''
              ((Set.pi Set.univ fun _ ↦ Y₁) ∩ G (x, p)))} := by
  convert isRichFamily_prod_sup_eq_of_general hQ_cnt hG_seq hPhi_cont hPhi_limsup hPhi_unif using 1
  ext Y
  simp [hG_ne]

/-- Real-valued product-space separable reduction theorem: if `X₁`, `X₂`, and `P` are metric
spaces, `Q ⊆ P` is countable, every `G z` is nonempty, `G : X₁ × P → Set (Fin l → X₁)` admits
inner sequential approximation with parameters in `Q`, and `Φ : (X₁ × P) × (Fin l → X₁) × X₂ → ℝ`
satisfies sequential continuity along `G z`, sequential upper semicontinuity of restricted
extended-real suprema for each fixed `y : X₂`, and uniform continuity in `y` on `G z`, then the
family of rectangular closed separable subsets `Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` such that
`Y₁^l ∩ G (x, p)` is nonempty and attains the same supremum of `(Φ ((x, p), ·, y) : EReal)` as
`G (x, p)` for all `x ∈ Y₁`, `y ∈ Y₂`, and `p ∈ P` is a rich family on `X₁ × X₂`. -/
public theorem isRichFamily_prod_sup_eq_real
    {X₁ X₂ P : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {l : ℕ} {G : X₁ × P → Set (Fin l → X₁)}
    {Φ : (X₁ × P) × (Fin l → X₁) × X₂ → ℝ}
    (hG_ne : ∀ z : X₁ × P, (G z).Nonempty)
    (hG_seq : ∀ (x : X₁) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X₁,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hPhi_cont : ∀ (y : X₂) (z : X₁ × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X₁ × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u, y)) atTop (𝓝 (Φ (z, u, y))))
    (hPhi_limsup : ∀ (y : X₂) (z : X₁ × P) (A : Set (Fin l → X₁)), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X₁ × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ (Φ (zSeq n, u, y) : EReal)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ (Φ (z, u, y) : EReal)) '' (A ∩ G z)))
    (hPhi_unif : ∀ (z : X₁ × P) (y : X₂),
      TendstoUniformlyOn (fun (y' : X₂) (u : Fin l → X₁) ↦ Φ (z, u, y'))
        (fun u ↦ Φ (z, u, y)) (𝓝 y) (G z)) :
    IsRichFamily {Y : Set (X₁ × X₂) |
      ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ IsSeparable Y₁ ∧ IsClosed Y₂ ∧ IsSeparable Y₂ ∧
        Y = Y₁ ×ˢ Y₂ ∧
        ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ p : P,
          ((Set.pi Set.univ fun _ ↦ Y₁) ∩ G (x, p)).Nonempty ∧
          sSup ((fun u ↦ (Φ ((x, p), u, y) : EReal)) '' G (x, p)) =
            sSup ((fun u ↦ (Φ ((x, p), u, y) : EReal)) ''
              ((Set.pi Set.univ fun _ ↦ Y₁) ∩ G (x, p)))} := by
  refine isRichFamily_prod_sup_eq (Φ := fun q ↦ (Φ q : EReal)) hQ_cnt hG_ne hG_seq
    (fun y z u hu zSeq hz ↦ continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hPhi_cont y z u hu zSeq hz))
    hPhi_limsup
    (fun z y ↦ lipschitzWith_erealCompression_coe.uniformContinuous.comp_tendstoUniformlyOn
      (hPhi_unif z y))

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

/-- One-variable (`G : X₁ × P → Set X₁`, `Φ : (X₁ × P) × X₁ × X₂ → EReal`) product-space separable
reduction theorem for extended-real suprema without global nonemptiness of `G z`. -/
public theorem isRichFamily_prod_sup_eq_one_of_general
    {X₁ X₂ P : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {G : X₁ × P → Set X₁}
    {Φ : (X₁ × P) × X₁ × X₂ → EReal}
    (hG_seq : ∀ (x : X₁) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X₁,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hPhi_cont : ∀ (y : X₂) (z : X₁ × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X₁ × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u, y)) atTop (𝓝 (Φ (z, u, y))))
    (hPhi_limsup : ∀ (y : X₂) (z : X₁ × P) (A : Set X₁), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X₁ × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u, y)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u, y)) '' (A ∩ G z)))
    (hPhi_unif : ∀ (z : X₁ × P) (y : X₂),
      TendstoUniformlyOn (fun (y' : X₂) (u : X₁) ↦ erealCompression (Φ (z, u, y')))
        (fun u ↦ erealCompression (Φ (z, u, y))) (𝓝 y) (G z)) :
    IsRichFamily {Y : Set (X₁ × X₂) |
      ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ IsSeparable Y₁ ∧ IsClosed Y₂ ∧ IsSeparable Y₂ ∧
        Y = Y₁ ×ˢ Y₂ ∧
        ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ p : P,
          ((G (x, p)).Nonempty → (Y₁ ∩ G (x, p)).Nonempty) ∧
          sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
            sSup ((fun u ↦ Φ ((x, p), u, y)) '' (Y₁ ∩ G (x, p)))} := by
  let G₁ : X₁ × P → Set (Fin 1 → X₁) := fun z ↦ {u | u 0 ∈ G z}
  let Φ₁ : (X₁ × P) × (Fin 1 → X₁) × X₂ → EReal := fun q ↦ Φ (q.1, q.2.1 0, q.2.2)
  have hgen := isRichFamily_prod_sup_eq_of_general (G := G₁) (Φ := Φ₁) hQ_cnt
    (fun x p u hu xSeq hx ↦ by
      obtain ⟨pSeq, hpQ, hp_lim, hev⟩ := hG_seq x p (u 0) hu xSeq hx
      exact ⟨pSeq, hpQ, hp_lim, hev.mono fun n ⟨hu_n, hsub⟩ ↦ ⟨hu_n, fun v hv ↦ hsub hv⟩⟩)
    (fun y z u hu zSeq hz ↦ hPhi_cont y z (u 0) hu zSeq hz)
    (fun y z A₁ hA₁ zSeq hz ↦ by
      let A : Set X₁ := (fun u : Fin 1 → X₁ ↦ u 0) '' A₁
      have himg : ∀ z' : X₁ × P,
          (fun u ↦ Φ₁ (z', u, y)) '' (A₁ ∩ G₁ z) = (fun v ↦ Φ (z', v, y)) '' (A ∩ G z) := by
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
      simpa only [himg] using hPhi_limsup y z A hAG zSeq hz)
    (fun z y ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact (Metric.tendstoUniformlyOn_iff.mp (hPhi_unif z y) ε hε).mono
        fun y' hy' u hu ↦ hy' (u 0) hu)
  convert hgen using 1
  ext Y
  refine exists_congr fun Y₁ ↦ exists_congr fun Y₂ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
          forall₂_congr fun y _ ↦ forall_congr' fun p ↦ ?_
  have hne₁ : (G₁ (x, p)).Nonempty ↔ (G (x, p)).Nonempty :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, hv⟩⟩
  have hne₂ :
      ((Set.pi Set.univ fun _ : Fin 1 ↦ Y₁) ∩ G₁ (x, p)).Nonempty ↔ (Y₁ ∩ G (x, p)).Nonempty := by
    rw [pi_finOne_inter_preimage]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, hv⟩⟩
  have hsup₁ :
      (fun u : Fin 1 → X₁ ↦ Φ₁ ((x, p), u, y)) '' G₁ (x, p) =
        (fun v : X₁ ↦ Φ ((x, p), v, y)) '' G (x, p) :=
    image_finOne_preimage (fun v ↦ Φ ((x, p), v, y)) (G (x, p))
  have hsup₂ :
      (fun u : Fin 1 → X₁ ↦ Φ₁ ((x, p), u, y)) ''
          ((Set.pi Set.univ fun _ : Fin 1 ↦ Y₁) ∩ G₁ (x, p)) =
        (fun v : X₁ ↦ Φ ((x, p), v, y)) '' (Y₁ ∩ G (x, p)) := by
    rw [pi_finOne_inter_preimage]
    exact image_finOne_preimage (fun v ↦ Φ ((x, p), v, y)) (Y₁ ∩ G (x, p))
  rw [hne₁, hne₂, hsup₁, hsup₂]

/-- One-variable (`G : X₁ × P → Set X₁`, `Φ : (X₁ × P) × X₁ × X₂ → EReal`) product-space separable
reduction theorem for extended-real suprema when every `G z` is nonempty. -/
public theorem isRichFamily_prod_sup_eq_one
    {X₁ X₂ P : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace P]
    {Q : Set P} (hQ_cnt : Q.Countable)
    {G : X₁ × P → Set X₁}
    {Φ : (X₁ × P) × X₁ × X₂ → EReal}
    (hG_ne : ∀ z : X₁ × P, (G z).Nonempty)
    (hG_seq : ∀ (x : X₁) (p : P), ∀ u ∈ G (x, p), ∀ xSeq : ℕ → X₁,
      Tendsto xSeq atTop (𝓝 x) →
      ∃ pSeq : ℕ → P, (∀ n, pSeq n ∈ Q) ∧ Tendsto pSeq atTop (𝓝 p) ∧
        ∀ᶠ n in atTop, u ∈ G (xSeq n, pSeq n) ∧ G (xSeq n, pSeq n) ⊆ G (x, p))
    (hPhi_cont : ∀ (y : X₂) (z : X₁ × P), ∀ u ∈ G z, ∀ zSeq : ℕ → X₁ × P,
      Tendsto zSeq atTop (𝓝 z) →
      Tendsto (fun n ↦ Φ (zSeq n, u, y)) atTop (𝓝 (Φ (z, u, y))))
    (hPhi_limsup : ∀ (y : X₂) (z : X₁ × P) (A : Set X₁), (A ∩ G z).Nonempty →
      ∀ zSeq : ℕ → X₁ × P, Tendsto zSeq atTop (𝓝 z) →
      Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u, y)) '' (A ∩ G z))) atTop ≤
        sSup ((fun u ↦ Φ (z, u, y)) '' (A ∩ G z)))
    (hPhi_unif : ∀ (z : X₁ × P) (y : X₂),
      TendstoUniformlyOn (fun (y' : X₂) (u : X₁) ↦ erealCompression (Φ (z, u, y')))
        (fun u ↦ erealCompression (Φ (z, u, y))) (𝓝 y) (G z)) :
    IsRichFamily {Y : Set (X₁ × X₂) |
      ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ IsSeparable Y₁ ∧ IsClosed Y₂ ∧ IsSeparable Y₂ ∧
        Y = Y₁ ×ˢ Y₂ ∧
        ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ p : P,
          (Y₁ ∩ G (x, p)).Nonempty ∧
          sSup ((fun u ↦ Φ ((x, p), u, y)) '' G (x, p)) =
            sSup ((fun u ↦ Φ ((x, p), u, y)) '' (Y₁ ∩ G (x, p)))} := by
  convert isRichFamily_prod_sup_eq_one_of_general hQ_cnt hG_seq hPhi_cont hPhi_limsup hPhi_unif
    using 1
  ext Y
  simp [hG_ne]

end ProductScheme

section NonSeparableProductWitness

private lemma countable_pos_rat_subtype :
    ({r : {r : ℝ // 0 < r} | ∃ q : ℚ, (q : ℝ) = r.1}).Countable := by
  have heq : {r : {r : ℝ // 0 < r} | ∃ q : ℚ, (q : ℝ) = r.1} =
      Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
    ext r
    simp
  rw [heq]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective

/-- On the non-separable product Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2 × lp (fun _ : ℝ ↦ ℝ) 2`,
every member of any rich family of closed separable subsets is a proper subset of `Set.univ`. -/
public theorem ne_univ_of_mem_isRichFamily_prod_lp_real_two
    {ℛ : Set (Set (lp (α := ℝ) (fun _ ↦ ℝ) 2 × lp (α := ℝ) (fun _ ↦ ℝ) 2))}
    (hℛ : IsRichFamily ℛ)
    {Y : Set (lp (α := ℝ) (fun _ ↦ ℝ) 2 × lp (α := ℝ) (fun _ ↦ ℝ) 2)} (hY : Y ∈ ℛ) :
    Y ≠ Set.univ := by
  rintro rfl
  have hsep_fst : IsSeparable (Set.univ : Set (lp (fun _ : ℝ ↦ ℝ) 2)) := by
    have himg :
        Prod.fst '' (Set.univ : Set (lp (fun _ : ℝ ↦ ℝ) 2 × lp (α := ℝ) (fun _ ↦ ℝ) 2)) =
          Set.univ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x, 0), trivial, rfl⟩⟩
    rw [← himg]
    exact (hℛ.isSeparable hY).image continuous_fst
  exact not_separableSpace_lp_real_two (isSeparable_univ_iff.mp hsep_fst)

/-- On the non-separable product Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2 × lp (fun _ : ℝ ↦ ℝ) 2`, the
family of rectangular closed separable subsets `Y₁ ×ˢ Y₂` such that for every `x ∈ Y₁`, `y ∈ Y₂`,
and positive radius `r : {r : ℝ // 0 < r}` the intersection `Y₁ ∩ Metric.ball x r.1` is nonempty
and attains the full open-ball distance supremum
`sSup ((fun u ↦ (‖u - y‖ : EReal)) '' Metric.ball x r.1)` is a rich family. -/
public theorem isRichFamily_prod_ball_norm_sub_sup_lp_real_two :
    IsRichFamily
      {Y : Set (lp (α := ℝ) (fun _ ↦ ℝ) 2 × lp (α := ℝ) (fun _ ↦ ℝ) 2) |
        ∃ (Y₁ Y₂ : Set (lp (α := ℝ) (fun _ ↦ ℝ) 2)),
          IsClosed Y₁ ∧ IsSeparable Y₁ ∧
          IsClosed Y₂ ∧ IsSeparable Y₂ ∧
          Y = Y₁ ×ˢ Y₂ ∧
          ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ r : {r : ℝ // 0 < r},
            (Y₁ ∩ Metric.ball x r.1).Nonempty ∧
            sSup ((fun u : lp (α := ℝ) (fun _ ↦ ℝ) 2 ↦ (‖u - y‖ : EReal)) ''
              Metric.ball x r.1) =
              sSup ((fun u : lp (α := ℝ) (fun _ ↦ ℝ) 2 ↦ (‖u - y‖ : EReal)) ''
                (Y₁ ∩ Metric.ball x r.1))} := by
  refine isRichFamily_prod_sup_eq_one
    (G := fun z ↦ Metric.ball z.1 z.2.1)
    (Φ := fun q ↦ (‖q.2.1 - q.2.2‖ : EReal))
    countable_pos_rat_subtype
    (fun z ↦ ⟨z.1, Metric.mem_ball_self z.2.2⟩)
    (fun x r u hu xSeq hx ↦ by
      have hdist_lim : Tendsto (fun n ↦ dist (xSeq n) x) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hx
      let hi : ℕ → ℝ := fun n ↦ max (r.1 * (3 / 4)) (r.1 - dist (xSeq n) x)
      let lo : ℕ → ℝ := fun n ↦ max (r.1 / 2) (hi n - 1 / (n + 1 : ℝ))
      have hlo_lt_hi : ∀ n, lo n < hi n := fun n ↦
        max_lt (lt_of_lt_of_le (by linarith [r.2]) (le_max_left _ _))
          (sub_lt_self _ (by positivity))
      choose q hq_lo hq_hi using fun n ↦ exists_rat_btwn (hlo_lt_hi n)
      have hq_pos : ∀ n, 0 < (q n : ℝ) := fun n ↦
        lt_of_lt_of_le (lt_of_lt_of_le (half_pos r.2) (le_max_left _ _)) (hq_lo n).le
      let pSeq : ℕ → {r : ℝ // 0 < r} := fun n ↦ ⟨q n, hq_pos n⟩
      have hhi_lim : Tendsto hi atTop (𝓝 r.1) := by
        have h1 : Tendsto (fun n ↦ r.1 - dist (xSeq n) x) atTop (𝓝 (r.1 - 0)) :=
          tendsto_const_nhds.sub hdist_lim
        simpa [hi, max_eq_right (by linarith [r.2] : r.1 * (3 / 4) ≤ r.1)] using
          (tendsto_const_nhds (x := r.1 * (3 / 4))).max h1
      have hlo_lim : Tendsto lo atTop (𝓝 r.1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto (fun n ↦ hi n - 1 / (n + 1 : ℝ)) atTop (𝓝 (r.1 - 0)) :=
          hhi_lim.sub hinv
        simpa [lo, max_eq_right (by linarith [r.2] : r.1 / 2 ≤ r.1)] using
          (tendsto_const_nhds (x := r.1 / 2)).max h1
      have hp_val_lim : Tendsto (fun n ↦ (pSeq n).1) atTop (𝓝 r.1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim
          (fun n ↦ (hq_lo n).le) (fun n ↦ (hq_hi n).le)
      have hev_hi : ∀ᶠ n in atTop, hi n = r.1 - dist (xSeq n) x := by
        refine (hdist_lim.eventually (gt_mem_nhds (by linarith [r.2] : (0 : ℝ) < r.1 / 4))).mono
          fun n hn ↦ max_eq_right (by linarith)
      have hev_mem : ∀ᶠ n in atTop, u ∈ Metric.ball (xSeq n) (pSeq n).1 := by
        have hlim_lt : Tendsto (fun n ↦ dist u x + dist (xSeq n) x) atTop (𝓝 (dist u x + 0)) :=
          tendsto_const_nhds.add hdist_lim
        have hlt : dist u x + 0 < r.1 := by
          simpa using Metric.mem_ball.mp hu
        refine (hlim_lt.eventually_lt hp_val_lim hlt).mono fun n hn ↦ ?_
        rw [Metric.mem_ball]
        exact (dist_triangle u x (xSeq n)).trans_lt (by simpa [dist_comm] using hn)
      refine ⟨pSeq, fun n ↦ ⟨q n, rfl⟩, tendsto_subtype_rng.mpr hp_val_lim,
        (hev_mem.and hev_hi).mono fun n ⟨hu_n, hhi_n⟩ ↦ ⟨hu_n, fun v hv ↦ ?_⟩⟩
      rw [Metric.mem_ball] at hv ⊢
      have hqn : (pSeq n).1 < r.1 - dist (xSeq n) x := hhi_n ▸ hq_hi n
      linarith [dist_triangle v (xSeq n) x])
    (fun _ _ _ _ _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ _ _ _ ↦ Filter.limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl))
    (fun z y ↦ ?_)
  refine tendstoUniformlyOn_erealCompression_coe_of_lipschitz
    (C := 1) fun u _ y' ↦ ?_
  calc
    |‖u - y'‖ - ‖u - y‖| ≤ ‖(u - y') - (u - y)‖ := abs_norm_sub_norm_le (u - y') (u - y)
    _ = ‖y - y'‖ := by rw [sub_sub_sub_cancel_left]
    _ = dist y' y := by rw [dist_comm, dist_eq_norm]
    _ = 1 * dist y' y := (one_mul _).symm

/-- Concrete non-vacuity witness for `isRichFamily_prod_sup_eq_one` on
`lp (fun _ : ℝ ↦ ℝ) 2 × lp (fun _ : ℝ ↦ ℝ) 2`: there exist nonempty proper closed separable subsets
`Y₁, Y₂` of `lp (fun _ : ℝ ↦ ℝ) 2` (`Y₁ ≠ Set.univ`, `Y₂ ≠ Set.univ`, and `Y₁ ×ˢ Y₂ ≠ Set.univ`)
such that for all `x ∈ Y₁`, `y ∈ Y₂`, and `r : {r : ℝ // 0 < r}` the intersection
`Y₁ ∩ Metric.ball x r.1` is nonempty and preserves the supremum of `u ↦ (‖u - y‖ : EReal)` over
`Metric.ball x r.1`. -/
public theorem exists_nonempty_proper_prod_ball_norm_sub_sup_lp_real_two :
    ∃ (Y₁ Y₂ : Set (lp (α := ℝ) (fun _ ↦ ℝ) 2)),
      Y₁.Nonempty ∧ Y₂.Nonempty ∧
      Y₁ ≠ Set.univ ∧ Y₂ ≠ Set.univ ∧ Y₁ ×ˢ Y₂ ≠ Set.univ ∧
      IsClosed Y₁ ∧ IsSeparable Y₁ ∧
      IsClosed Y₂ ∧ IsSeparable Y₂ ∧
      ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ r : {r : ℝ // 0 < r},
        (Y₁ ∩ Metric.ball x r.1).Nonempty ∧
        sSup ((fun u : lp (α := ℝ) (fun _ ↦ ℝ) 2 ↦ (‖u - y‖ : EReal)) '' Metric.ball x r.1) =
          sSup ((fun u : lp (α := ℝ) (fun _ ↦ ℝ) 2 ↦ (‖u - y‖ : EReal)) ''
            (Y₁ ∩ Metric.ball x r.1)) := by
  have hrich := isRichFamily_prod_ball_norm_sub_sup_lp_real_two
  obtain ⟨Y, hY_mem, h0_sub⟩ := hrich.exists_superset
    (Set.finite_singleton
      ((0, 0) : lp (α := ℝ) (fun _ ↦ ℝ) 2 × lp (α := ℝ) (fun _ ↦ ℝ) 2)).isSeparable
  have hY_ne_univ : Y ≠ Set.univ := ne_univ_of_mem_isRichFamily_prod_lp_real_two hrich hY_mem
  obtain ⟨Y₁, Y₂, hY₁_cl, hY₁_sep, hY₂_cl, hY₂_sep, rfl, hprop⟩ := hY_mem
  have h00 : ((0, 0) : lp (α := ℝ) (fun _ ↦ ℝ) 2 × lp (α := ℝ) (fun _ ↦ ℝ) 2) ∈ Y₁ ×ˢ Y₂ :=
    h0_sub (Set.mem_singleton (0, 0))
  have hY₁_ne_univ : Y₁ ≠ Set.univ := fun h ↦ by
    rw [h] at hY₁_sep
    exact not_separableSpace_lp_real_two (isSeparable_univ_iff.mp hY₁_sep)
  have hY₂_ne_univ : Y₂ ≠ Set.univ := fun h ↦ by
    rw [h] at hY₂_sep
    exact not_separableSpace_lp_real_two (isSeparable_univ_iff.mp hY₂_sep)
  exact ⟨Y₁, Y₂, ⟨0, h00.1⟩, ⟨0, h00.2⟩, hY₁_ne_univ, hY₂_ne_univ, hY_ne_univ,
    hY₁_cl, hY₁_sep, hY₂_cl, hY₂_sep, hprop⟩

end NonSeparableProductWitness

end Papers.arxiv_2205_01599
