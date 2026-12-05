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

public import Papers.arxiv_2205_01599.ProductScheme
public import Papers.arxiv_2205_01599.TorusSlope

/-!
# Separable Reducibility of Partial Slopes on Cartesian Products

This module formalizes the separable reducibility of partial descending slopes with respect to the
first variable for functions on a Cartesian product `X₁ × X₂` of metric spaces that are Lipschitz
in the second variable. Applying the Cartesian-product separable reduction scheme to open-annulus
difference quotients on `X₁`, we construct a rich family of rectangular closed separable subsets
`Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` preserving all open-annulus difference-quotient suprema in the first variable
and consequently preserving the partial descending slope `TauCeti.descendingSlope (f (·, y)) x`
upon restriction to `Y₁ ×ˢ Y₂`, both for general extended-real functions avoiding `⊥` and for
real-valued functions, together with a concrete infinite-dimensional non-separable witness on
`lp (fun _ : ℝ ↦ ℝ) 2 × lp (fun _ : ℝ ↦ ℝ) 2`.

## Main declarations

- `Papers.arxiv_2205_01599.isRichFamily_prod_torus_sup_eq_ereal`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_torus_sup_eq`: richness of the family of rectangular
  closed separable subsets `Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` preserving nonemptiness and open-annulus
  difference-quotient suprema in `X₁` for all `x ∈ Y₁`, `y ∈ Y₂`, and `0 < r < s`, under Lipschitz
  dependence in `X₂` for extended-real functions avoiding `⊥` and for real-valued functions.
- `Papers.arxiv_2205_01599.exists_richFamily_prod_descendingSlope_ereal`,
  `Papers.arxiv_2205_01599.exists_richFamily_prod_descendingSlope`: separable reducibility of the
  partial descending slope `TauCeti.descendingSlope (fun u ↦ f (u, y)) x` on `X₁ × X₂` by a rich
  family of rectangular closed separable subsets `Y₁ ×ˢ Y₂`, in extended-real generality and in
  literal real-valued form.
- `Papers.arxiv_2205_01599.exists_proper_prod_descendingSlope_lp_real_two`: concrete non-vacuity
  witness on the non-separable product Hilbert space
  `lp (fun _ : ℝ ↦ ℝ) 2 × lp (fun _ : ℝ ↦ ℝ) 2` for `f (x, y) = ‖x - y‖`, exhibiting nonempty
  proper closed separable subsets `Y₁, Y₂` containing `0` and `lp.single 2 0 1` on which the
  restricted partial slope equals `0` at `(0, 0)`, `1` at `(lp.single 2 0 1, 0)`, and agrees
  everywhere with the ambient partial slope.

## Source correspondence

Anchored to M. Fabian, A. Ioffe, and J. P. Revalski, *A general scheme for separably reducible
properties*, `arXiv:2205.01599v1`:

- Section 4, proof of Theorem 4.3 (`main.tex`, lines 425–434, rectangular rich family preserving
  partial open-annulus difference-quotient suprema):
  `Papers.arxiv_2205_01599.isRichFamily_prod_torus_sup_eq_ereal`,
  `Papers.arxiv_2205_01599.isRichFamily_prod_torus_sup_eq`.
- Section 4, Theorem 4.3 and proof (`main.tex`, lines 415–436, separable reducibility of partial
  descending slopes on `X₁ × X₂`):
  `Papers.arxiv_2205_01599.exists_richFamily_prod_descendingSlope_ereal`,
  `Papers.arxiv_2205_01599.exists_richFamily_prod_descendingSlope`,
  `Papers.arxiv_2205_01599.exists_proper_prod_descendingSlope_lp_real_two`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01599

open Filter Set
open scoped ENNReal NNReal Topology

section NumeratorHelpers

private lemma toENNReal_sub_ne_top_of_ne_bot (t : ℝ) {v : EReal} (hv : v ≠ ⊥) :
    ((t : EReal) - v).toENNReal ≠ ⊤ := by
  induction v using EReal.rec with
  | bot => exact (hv rfl).elim
  | coe c =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_ne_top
  | top =>
    rw [EReal.sub_top, EReal.toENNReal_bot]
    exact ENNReal.zero_ne_top

private lemma coe_ennreal_sub_div_ofReal_eq_coe
    (t : ℝ) {v : EReal} (hv : v ≠ ⊥) {d : ℝ} (hd : 0 < d) :
    ((((t : EReal) - v).toENNReal / ENNReal.ofReal d : ℝ≥0∞) : EReal) =
      ((((t : EReal) - v).toENNReal.toReal / d : ℝ) : EReal) := by
  let a : ℝ := ((t : EReal) - v).toENNReal.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hfin : ((t : EReal) - v).toENNReal ≠ ⊤ := toENNReal_sub_ne_top_of_ne_bot t hv
  have hnum : ((t : EReal) - v).toENNReal = ENNReal.ofReal a := (ENNReal.ofReal_toReal hfin).symm
  change ((((t : EReal) - v).toENNReal / ENNReal.ofReal d : ℝ≥0∞) : EReal) = ((a / d : ℝ) : EReal)
  rw [hnum, ← ENNReal.ofReal_div_of_pos hd, EReal.coe_ennreal_ofReal,
    max_eq_left (div_nonneg ha hd.le)]

private lemma abs_toReal_toENNReal_sub_le_of_add_le
    (t : ℝ) {v₁ v₂ : EReal} (hv₁ : v₁ ≠ ⊥) (hv₂ : v₂ ≠ ⊥) {c : ℝ} (hc : 0 ≤ c)
    (h₁₂ : v₁ ≤ v₂ + (c : EReal)) (h₂₁ : v₂ ≤ v₁ + (c : EReal)) :
    |((t : EReal) - v₁).toENNReal.toReal - ((t : EReal) - v₂).toENNReal.toReal| ≤ c := by
  induction v₁ using EReal.rec with
  | bot => exact (hv₁ rfl).elim
  | coe r₁ =>
    induction v₂ using EReal.rec with
    | bot => exact (hv₂ rfl).elim
    | coe r₂ =>
      have hr₁₂ : r₁ ≤ r₂ + c := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h₁₂
        exact h₁₂
      have hr₂₁ : r₂ ≤ r₁ + c := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h₂₁
        exact h₂₁
      simp only [← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [ENNReal.toReal_ofReal' (r := t - r₁), ENNReal.toReal_ofReal' (r := t - r₂)]
      rcases le_total (t - r₁) 0 with h₁ | h₁ <;> rcases le_total (t - r₂) 0 with h₂ | h₂
      · simpa [max_eq_right h₁, max_eq_right h₂] using hc
      · rw [max_eq_right h₁, max_eq_left h₂, zero_sub, abs_neg, abs_of_nonneg h₂]
        linarith
      · rw [max_eq_left h₁, max_eq_right h₂, sub_zero, abs_of_nonneg h₁]
        linarith
      · rw [max_eq_left h₁, max_eq_left h₂, abs_le]
        exact ⟨by linarith, by linarith⟩
    | top =>
      rw [← EReal.coe_add] at h₂₁
      exact (EReal.coe_ne_top _ (top_unique h₂₁)).elim
  | top =>
    induction v₂ using EReal.rec with
    | bot => exact (hv₂ rfl).elim
    | coe r₂ =>
      rw [← EReal.coe_add] at h₁₂
      exact (EReal.coe_ne_top _ (top_unique h₁₂)).elim
    | top =>
      simpa [EReal.sub_top] using hc

private lemma coe_ennreal_biSup_eq_sSup_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    (ψ : α → ℝ≥0∞) :
    ((⨆ u ∈ S, ψ u : ℝ≥0∞) : EReal) = sSup ((fun u ↦ (ψ u : EReal)) '' S) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u₀, hu₀⟩ := hS
    have h0 : (0 : EReal) ≤ sSup ((fun u ↦ (ψ u : EReal)) '' S) :=
      (EReal.coe_ennreal_nonneg (ψ u₀)).trans
        (le_sSup (Set.mem_image_of_mem (fun u ↦ (ψ u : EReal)) hu₀))
    lift sSup ((fun u ↦ (ψ u : EReal)) '' S) to ℝ≥0∞ using h0 with m hm
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup₂_le fun u hu ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mp ?_
    rw [hm]
    exact le_sSup (Set.mem_image_of_mem (fun v ↦ (ψ v : EReal)) hu)
  · refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_biSup ψ hu)

end NumeratorHelpers

section ProductSlope

/-- For metric spaces `X₁` and `X₂` and an extended-real function `f : X₁ × X₂ → EReal` avoiding
`⊥` that satisfies a one-sided Lipschitz bound
`f (x, y') ≤ f (x, y'') + ((k * dist y' y'' : ℝ) : EReal)` in its second variable uniformly in
`x : X₁`, the rectangular closed separable subsets `Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` such that for every
`x ∈ Y₁`, `y ∈ Y₂`, and `0 < r < s` the intersection `Y₁ ∩ torus x r s` is nonempty whenever
`torus x r s` is nonempty and preserves the open-annulus difference-quotient supremum of
`u ↦ ((t : EReal) - f (u, y)).toENNReal / ENNReal.ofReal (dist x u)` for all `t : ℝ` form a rich
family on `X₁ × X₂`. -/
public theorem isRichFamily_prod_torus_sup_eq_ereal
    {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {f : X₁ × X₂ → EReal} (hf : ∀ p, f p ≠ ⊥) {k : ℝ}
    (hlip : ∀ (x : X₁) (y' y'' : X₂),
      f (x, y') ≤ f (x, y'') + ((k * dist y' y'' : ℝ) : EReal)) :
    TopologicalSpace.IsRichFamily
      {Y : Set (X₁ × X₂) |
        ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
          IsClosed Y₁ ∧ TopologicalSpace.IsSeparable Y₁ ∧
          IsClosed Y₂ ∧ TopologicalSpace.IsSeparable Y₂ ∧
          Y = Y₁ ×ˢ Y₂ ∧
          ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ (t r s : ℝ), 0 < r → r < s →
            ((torus x r s).Nonempty → (Y₁ ∩ torus x r s).Nonempty) ∧
            (⨆ u ∈ torus x r s,
              ((t : EReal) - f (u, y)).toENNReal / ENNReal.ofReal (dist x u)) =
            (⨆ u ∈ Y₁ ∩ torus x r s,
              ((t : EReal) - f (u, y)).toENNReal / ENNReal.ofReal (dist x u))} := by
  let P := {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2}
  let G : X₁ × P → Set X₁ := fun z ↦ torus z.1 z.2.1.2.1 z.2.1.2.2
  let Φ : (X₁ × P) × X₁ × X₂ → EReal := fun q ↦
    ((((q.1.2.1.1 : EReal) - f (q.2.1, q.2.2)).toENNReal /
      ENNReal.ofReal (dist q.1.1 q.2.1) : ℝ≥0∞) : EReal)
  have hPhi_unif : ∀ (z : X₁ × P) (y : X₂),
      TendstoUniformlyOn (fun (y' : X₂) (u : X₁) ↦ erealCompression (Φ (z, u, y')))
        (fun u ↦ erealCompression (Φ (z, u, y))) (𝓝 y) (G z) := by
    intro z y
    let x : X₁ := z.1
    let t : ℝ := z.2.1.1
    let r : ℝ := z.2.1.2.1
    have hr : 0 < r := z.2.2.1
    let g : X₁ → X₂ → ℝ := fun u y' ↦
      ((t : EReal) - f (u, y')).toENNReal.toReal / dist x u
    have hEq : ∀ u ∈ G z, ∀ y' : X₂, Φ (z, u, y') = (g u y' : EReal) := by
      intro u hu y'
      have hd_pos : 0 < dist x u := hr.trans (mem_torus_iff.mp hu).1
      exact coe_ennreal_sub_div_ofReal_eq_coe t (hf (u, y')) hd_pos
    have hunif_g : TendstoUniformlyOn
        (fun (y' : X₂) (u : X₁) ↦ erealCompression (g u y' : EReal))
        (fun u ↦ erealCompression (g u y : EReal)) (𝓝 y) (G z) := by
      refine tendstoUniformlyOn_erealCompression_coe_of_lipschitz
        (C := max k 0 / r) fun u hu y' ↦ ?_
      have hu_tor := mem_torus_iff.mp hu
      have hd_pos : 0 < dist x u := hr.trans hu_tor.1
      let K : ℝ := max k 0
      have hK_nonneg : 0 ≤ K := le_max_right k 0
      have hk_le : k * dist y' y ≤ K * dist y' y :=
        mul_le_mul_of_nonneg_right (le_max_left k 0) dist_nonneg
      have h₁₂ : f (u, y') ≤ f (u, y) + ((K * dist y' y : ℝ) : EReal) :=
        (hlip u y' y).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hk_le))
      have h₂₁ : f (u, y) ≤ f (u, y') + ((K * dist y' y : ℝ) : EReal) := by
        have hk_le' : k * dist y y' ≤ K * dist y' y := by
          rw [dist_comm]
          exact hk_le
        exact (hlip u y y').trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hk_le'))
      have hnum : |((t : EReal) - f (u, y')).toENNReal.toReal -
          ((t : EReal) - f (u, y)).toENNReal.toReal| ≤ K * dist y' y :=
        abs_toReal_toENNReal_sub_le_of_add_le t (hf (u, y')) (hf (u, y))
          (mul_nonneg hK_nonneg dist_nonneg) h₁₂ h₂₁
      dsimp only [g]
      calc
        |((t : EReal) - f (u, y')).toENNReal.toReal / dist x u -
            ((t : EReal) - f (u, y)).toENNReal.toReal / dist x u|
            = |(((t : EReal) - f (u, y')).toENNReal.toReal -
                ((t : EReal) - f (u, y)).toENNReal.toReal) / dist x u| := by
              rw [← sub_div]
        _ = |((t : EReal) - f (u, y')).toENNReal.toReal -
              ((t : EReal) - f (u, y)).toENNReal.toReal| / dist x u := by
              rw [abs_div, abs_of_pos hd_pos]
        _ ≤ (K * dist y' y) / dist x u :=
              div_le_div_of_nonneg_right hnum hd_pos.le
        _ ≤ (K * dist y' y) / r :=
              div_le_div_of_nonneg_left (mul_nonneg hK_nonneg dist_nonneg) hr hu_tor.1.le
        _ = (K / r) * dist y' y := by ring
    rw [Metric.tendstoUniformlyOn_iff] at hunif_g ⊢
    intro ε hε
    refine (hunif_g ε hε).mono fun y' hy' u hu ↦ ?_
    rw [hEq u hu y, hEq u hu y']
    exact hy' u hu
  have hgen := isRichFamily_prod_sup_eq_one_of_general
    (G := G) (Φ := Φ) countable_rat_torusParam
    (fun _ p _ hu _ hx ↦ exists_rat_torus_seq p hu hx)
    (fun y z _ hu _ hz ↦ tendsto_torus_sub_div_dist (fun v ↦ hf (v, y)) z hu hz)
    (fun y z A hAG _ hz ↦ limsup_sSup_torus_sub_div_dist_le (fun v ↦ hf (v, y)) z A hAG hz)
    hPhi_unif
  convert hgen using 1
  ext Y
  refine exists_congr fun Y₁ ↦ exists_congr fun Y₂ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
          forall₂_congr fun y _ ↦ ?_
  constructor
  · intro h p
    obtain ⟨hne, hsup⟩ := h p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
    refine ⟨hne, ?_⟩
    rcases (G (x, p)).eq_empty_or_nonempty with hG_emp | hG_ne
    · simp [hG_emp]
    · have hYG_ne : (Y₁ ∩ G (x, p)).Nonempty := hne hG_ne
      let ψ : X₁ → ℝ≥0∞ := fun u ↦
        ((p.1.1 : EReal) - f (u, y)).toENNReal / ENNReal.ofReal (dist x u)
      have h1 := coe_ennreal_biSup_eq_sSup_image hG_ne ψ
      have h2 := coe_ennreal_biSup_eq_sSup_image hYG_ne ψ
      exact (h1.symm.trans (congrArg ((↑) : ℝ≥0∞ → EReal) hsup)).trans h2
  · intro h t r s hr hrs
    let p : P := ⟨(t, r, s), hr, hrs⟩
    obtain ⟨hne, hsup⟩ := h p
    refine ⟨hne, ?_⟩
    rcases (torus x r s).eq_empty_or_nonempty with hT_emp | hT_ne
    · simp [hT_emp]
    · have hYT_ne : (Y₁ ∩ torus x r s).Nonempty := hne hT_ne
      let ψ : X₁ → ℝ≥0∞ := fun u ↦
        ((t : EReal) - f (u, y)).toENNReal / ENNReal.ofReal (dist x u)
      have h1 := coe_ennreal_biSup_eq_sSup_image hT_ne ψ
      have h2 := coe_ennreal_biSup_eq_sSup_image hYT_ne ψ
      exact EReal.coe_ennreal_eq_coe_ennreal_iff.mp ((h1.trans hsup).trans h2.symm)

/-- Real-valued specialization: if `f : X₁ × X₂ → ℝ` on a product of metric spaces is uniformly
Lipschitz in its second variable (`|f (x, y') - f (x, y'')| ≤ k * dist y' y''` for some `k > 0`),
then the rectangular closed separable subsets `Y₁ ×ˢ Y₂ ⊆ X₁ × X₂` preserving nonemptiness and the
open-annulus difference-quotient supremum of
`u ↦ ENNReal.ofReal (t - f (u, y)) / ENNReal.ofReal (dist x u)` for all `x ∈ Y₁`, `y ∈ Y₂`,
`t : ℝ`, and `0 < r < s` form a rich family on `X₁ × X₂`. -/
public theorem isRichFamily_prod_torus_sup_eq
    {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {f : X₁ × X₂ → ℝ}
    (hlip : ∃ k : ℝ, 0 < k ∧ ∀ (x : X₁) (y' y'' : X₂),
      |f (x, y') - f (x, y'')| ≤ k * dist y' y'') :
    TopologicalSpace.IsRichFamily
      {Y : Set (X₁ × X₂) |
        ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
          IsClosed Y₁ ∧ TopologicalSpace.IsSeparable Y₁ ∧
          IsClosed Y₂ ∧ TopologicalSpace.IsSeparable Y₂ ∧
          Y = Y₁ ×ˢ Y₂ ∧
          ∀ x ∈ Y₁, ∀ y ∈ Y₂, ∀ (t r s : ℝ), 0 < r → r < s →
            ((torus x r s).Nonempty → (Y₁ ∩ torus x r s).Nonempty) ∧
            (⨆ u ∈ torus x r s,
              ENNReal.ofReal (t - f (u, y)) / ENNReal.ofReal (dist x u)) =
            (⨆ u ∈ Y₁ ∩ torus x r s,
              ENNReal.ofReal (t - f (u, y)) / ENNReal.ofReal (dist x u))} := by
  obtain ⟨k, _, hlip_k⟩ := hlip
  have hlip_ereal : ∀ (x : X₁) (y' y'' : X₂),
      (f (x, y') : EReal) ≤ (f (x, y'') : EReal) + ((k * dist y' y'' : ℝ) : EReal) := by
    intro x y' y''
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [le_abs_self (f (x, y') - f (x, y'')), hlip_k x y' y'']
  convert isRichFamily_prod_torus_sup_eq_ereal
    (f := fun p ↦ (f p : EReal)) (fun p ↦ EReal.coe_ne_bot (f p)) hlip_ereal using 1
  ext Y
  simp only [← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- Extended-real separable reducibility of partial descending slopes on Cartesian products: for
metric spaces `X₁` and `X₂` and `f : X₁ × X₂ → EReal` avoiding `⊥` with
`f (x, y') ≤ f (x, y'') + ((k * dist y' y'' : ℝ) : EReal)` for all `x, y', y''`, there exists a
rich family `ℛ` of closed separable subsets of `X₁ × X₂` consisting of rectangular products
`Y₁ ×ˢ Y₂` of closed separable subsets such that for every `Y₁ ×ˢ Y₂ ∈ ℛ` and every `(x : Y₁)`
and `(y : Y₂)`, the partial descending slope of `u ↦ f (u, y.1)` at `x.1` coincides with the
partial descending slope of `(Y₁ ×ˢ Y₂).domRestrict f` at `(x, y)`. -/
public theorem exists_richFamily_prod_descendingSlope_ereal
    {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {f : X₁ × X₂ → EReal} (hf : ∀ p, f p ≠ ⊥) {k : ℝ}
    (hlip : ∀ (x : X₁) (y' y'' : X₂),
      f (x, y') ≤ f (x, y'') + ((k * dist y' y'' : ℝ) : EReal)) :
    ∃ ℛ : Set (Set (X₁ × X₂)),
      TopologicalSpace.IsRichFamily ℛ ∧
      (∀ Y ∈ ℛ, ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ TopologicalSpace.IsSeparable Y₁ ∧
        IsClosed Y₂ ∧ TopologicalSpace.IsSeparable Y₂ ∧ Y = Y₁ ×ˢ Y₂) ∧
      ∀ (Y₁ : Set X₁) (Y₂ : Set X₂), Y₁ ×ˢ Y₂ ∈ ℛ →
        ∀ (x : Y₁) (y : Y₂),
          TauCeti.descendingSlope (fun u : X₁ ↦ f (u, y.1)) x.1 =
            TauCeti.descendingSlope
              (fun u : Y₁ ↦ (Y₁ ×ˢ Y₂).domRestrict f ⟨(u.1, y.1), ⟨u.2, y.2⟩⟩) x := by
  refine ⟨_, isRichFamily_prod_torus_sup_eq_ereal hf hlip, ?_, ?_⟩
  · rintro Y ⟨Y₁, Y₂, hY₁_cl, hY₁_sep, hY₂_cl, hY₂_sep, hEq, _⟩
    exact ⟨Y₁, Y₂, hY₁_cl, hY₁_sep, hY₂_cl, hY₂_sep, hEq⟩
  · intro Y₁ Y₂ hmem x y
    obtain ⟨Y₁', Y₂', _, _, _, _, hprod_eq, htor⟩ := hmem
    have hxy_mem' : (x.1, y.1) ∈ Y₁' ×ˢ Y₂' := hprod_eq ▸ ⟨x.2, y.2⟩
    have hY₂_ne : Y₂.Nonempty := ⟨y.1, y.2⟩
    have hY₂'_ne : Y₂'.Nonempty := ⟨y.1, hxy_mem'.2⟩
    have hY₁_eq : Y₁ = Y₁' := by
      calc
        Y₁ = Prod.fst '' (Y₁ ×ˢ Y₂) := (Set.fst_image_prod Y₁ hY₂_ne).symm
        _ = Prod.fst '' (Y₁' ×ˢ Y₂') := by rw [hprod_eq]
        _ = Y₁' := Set.fst_image_prod Y₁' hY₂'_ne
    subst hY₁_eq
    exact descendingSlope_eq_restrict_of_torus_sup_eq
      (f := fun u : X₁ ↦ f (u, y.1)) (fun u ↦ hf (u, y.1)) x
      (fun t r s hr hrs ↦ (htor x.1 x.2 y.1 hxy_mem'.2 t r s hr hrs).2)

/-- Separable reducibility of partial descending slopes on Cartesian products: if `X₁` and `X₂` are
metric spaces and `f : X₁ × X₂ → ℝ` is Lipschitz in its second variable uniformly in `x : X₁`
(`|f (x, y') - f (x, y'')| ≤ k * dist y' y''` for some `k > 0`), then there exists a rich family
`ℛ` of closed separable subsets of `X₁ × X₂` consisting of rectangular products `Y₁ ×ˢ Y₂` of
closed separable subsets such that for every `Y₁ ×ˢ Y₂ ∈ ℛ` and every `(x : Y₁)` and `(y : Y₂)`,
the partial descending slope of `u ↦ (f (u, y.1) : EReal)` at `x.1` equals the partial descending
slope of `((Y₁ ×ˢ Y₂).domRestrict f · : EReal)` at `(x, y)`. -/
public theorem exists_richFamily_prod_descendingSlope
    {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {f : X₁ × X₂ → ℝ}
    (hlip : ∃ k : ℝ, 0 < k ∧ ∀ (x : X₁) (y' y'' : X₂),
      |f (x, y') - f (x, y'')| ≤ k * dist y' y'') :
    ∃ ℛ : Set (Set (X₁ × X₂)),
      TopologicalSpace.IsRichFamily ℛ ∧
      (∀ Y ∈ ℛ, ∃ (Y₁ : Set X₁) (Y₂ : Set X₂),
        IsClosed Y₁ ∧ TopologicalSpace.IsSeparable Y₁ ∧
        IsClosed Y₂ ∧ TopologicalSpace.IsSeparable Y₂ ∧ Y = Y₁ ×ˢ Y₂) ∧
      ∀ (Y₁ : Set X₁) (Y₂ : Set X₂), Y₁ ×ˢ Y₂ ∈ ℛ →
        ∀ (x : Y₁) (y : Y₂),
          TauCeti.descendingSlope (fun u : X₁ ↦ (f (u, y.1) : EReal)) x.1 =
            TauCeti.descendingSlope
              (fun u : Y₁ ↦ ((Y₁ ×ˢ Y₂).domRestrict f ⟨(u.1, y.1), ⟨u.2, y.2⟩⟩ : EReal)) x := by
  obtain ⟨k, _, hlip_k⟩ := hlip
  have hlip_ereal : ∀ (x : X₁) (y' y'' : X₂),
      (f (x, y') : EReal) ≤ (f (x, y'') : EReal) + ((k * dist y' y'' : ℝ) : EReal) := by
    intro x y' y''
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [le_abs_self (f (x, y') - f (x, y'')), hlip_k x y' y'']
  exact exists_richFamily_prod_descendingSlope_ereal
    (f := fun p ↦ (f p : EReal)) (fun p ↦ EReal.coe_ne_bot (f p)) hlip_ereal

end ProductSlope

section NonSeparableProductSlopeWitness

/-- Concrete infinite-dimensional non-separable witness on
`lp (fun _ : ℝ ↦ ℝ) 2 × lp (fun _ : ℝ ↦ ℝ) 2`: for `f (x, y) = ‖x - y‖`, there exist nonempty
proper closed separable subsets `Y₁, Y₂ ⊆ lp (fun _ : ℝ ↦ ℝ) 2` (`Y₁ ≠ Set.univ`, `Y₂ ≠ Set.univ`,
and `Y₁ ×ˢ Y₂ ≠ Set.univ`) both containing `0` and `e₀ := lp.single 2 0 1` on which the restricted
partial descending slope equals `0` at `(0, 0)`, equals `1` at `(e₀, 0)`, and agrees with the
ambient partial descending slope at every `(x, y) ∈ Y₁ ×ˢ Y₂`. -/
public theorem exists_proper_prod_descendingSlope_lp_real_two :
    let E : Type := lp (fun _ : ℝ ↦ ℝ) 2
    let f : E × E → ℝ := fun p ↦ ‖p.1 - p.2‖
    let e₀ : E := lp.single 2 (0 : ℝ) (1 : ℝ)
    ∃ (Y₁ Y₂ : Set E),
      Y₁.Nonempty ∧ Y₂.Nonempty ∧
      IsClosed Y₁ ∧ TopologicalSpace.IsSeparable Y₁ ∧ Y₁ ≠ Set.univ ∧
      IsClosed Y₂ ∧ TopologicalSpace.IsSeparable Y₂ ∧ Y₂ ≠ Set.univ ∧
      Y₁ ×ˢ Y₂ ≠ Set.univ ∧ e₀ ∈ Y₂ ∧
      ∃ (h0₁ : (0 : E) ∈ Y₁) (he₀₁ : e₀ ∈ Y₁) (h0₂ : (0 : E) ∈ Y₂),
        TauCeti.descendingSlope
          (fun u : Y₁ ↦ ((Y₁ ×ˢ Y₂).domRestrict f ⟨(u.1, 0), ⟨u.2, h0₂⟩⟩ : EReal))
          ⟨0, h0₁⟩ = 0 ∧
        TauCeti.descendingSlope
          (fun u : Y₁ ↦ ((Y₁ ×ˢ Y₂).domRestrict f ⟨(u.1, 0), ⟨u.2, h0₂⟩⟩ : EReal))
          ⟨e₀, he₀₁⟩ = 1 ∧
        ∀ (x : Y₁) (y : Y₂),
          TauCeti.descendingSlope (fun u : E ↦ (f (u, y.1) : EReal)) x.1 =
            TauCeti.descendingSlope
              (fun u : Y₁ ↦ ((Y₁ ×ˢ Y₂).domRestrict f ⟨(u.1, y.1), ⟨u.2, y.2⟩⟩ : EReal)) x := by
  let E : Type := lp (fun _ : ℝ ↦ ℝ) 2
  let f : E × E → ℝ := fun p ↦ ‖p.1 - p.2‖
  let e₀ : E := lp.single 2 (0 : ℝ) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℝ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) (0 : ℝ) (1 : ℝ),
      norm_one]
  have hlip : ∃ k : ℝ, 0 < k ∧ ∀ (x : E) (y' y'' : E),
      |f (x, y') - f (x, y'')| ≤ k * dist y' y'' := by
    refine ⟨1, zero_lt_one, fun x y' y'' ↦ ?_⟩
    dsimp only [f]
    calc
      |‖x - y'‖ - ‖x - y''‖| ≤ ‖(x - y') - (x - y'')‖ := abs_norm_sub_norm_le (x - y') (x - y'')
      _ = ‖y'' - y'‖ := by rw [sub_sub_sub_cancel_left]
      _ = dist y' y'' := by rw [dist_comm, dist_eq_norm]
      _ = 1 * dist y' y'' := (one_mul _).symm
  obtain ⟨ℛ, hrich, hrect, hslope⟩ := exists_richFamily_prod_descendingSlope hlip
  let S₀ : Set (E × E) := {(0, 0), (e₀, e₀)}
  have hS₀_sep : TopologicalSpace.IsSeparable S₀ :=
    ((Set.finite_singleton ((e₀, e₀) : E × E)).insert (0, 0)).isSeparable
  obtain ⟨Y, hY_mem, hS₀_sub⟩ := hrich.exists_superset hS₀_sep
  have hY_ne_univ : Y ≠ Set.univ := ne_univ_of_mem_isRichFamily_prod_lp_real_two hrich hY_mem
  obtain ⟨Y₁, Y₂, hY₁_cl, hY₁_sep, hY₂_cl, hY₂_sep, rfl⟩ := hrect Y hY_mem
  have hY₁_ne_univ : Y₁ ≠ Set.univ := fun h ↦ by
    rw [h] at hY₁_sep
    exact not_separableSpace_lp_real_two (TopologicalSpace.isSeparable_univ_iff.mp hY₁_sep)
  have hY₂_ne_univ : Y₂ ≠ Set.univ := fun h ↦ by
    rw [h] at hY₂_sep
    exact not_separableSpace_lp_real_two (TopologicalSpace.isSeparable_univ_iff.mp hY₂_sep)
  have h00 : ((0 : E), (0 : E)) ∈ Y₁ ×ˢ Y₂ := hS₀_sub (Set.mem_insert (0, 0) _)
  have hee : (e₀, e₀) ∈ Y₁ ×ˢ Y₂ :=
    hS₀_sub (Set.mem_insert_of_mem (0, 0) (Set.mem_singleton _))
  have hslope0 : TauCeti.descendingSlope (fun u : E ↦ (f (u, 0) : EReal)) 0 = 0 := by
    have hmin : IsLocalMin (fun u : E ↦ (f (u, 0) : EReal)) 0 :=
      Eventually.of_forall fun u ↦ by
        dsimp only [f]
        rw [sub_zero, sub_zero, norm_zero, EReal.coe_zero]
        exact EReal.coe_nonneg.mpr (norm_nonneg u)
    exact hmin.descendingSlope_eq_zero
  have hslope_e₀ : TauCeti.descendingSlope (fun u : E ↦ (f (u, 0) : EReal)) e₀ = 1 := by
    refine le_antisymm ?_ ?_
    · have hlip_u : LipschitzWith 1 (fun u : E ↦ f (u, 0)) :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by
          dsimp only [f]
          rw [NNReal.coe_one, one_mul, sub_zero, sub_zero, Real.dist_eq, dist_eq_norm]
          exact abs_norm_sub_norm_le u v
      simpa using hlip_u.descendingSlope_le e₀
    · let ray : ℝ → E := fun t ↦ (1 - t) • e₀
      have hray_cont : Continuous ray :=
        (continuous_const.sub continuous_id).smul continuous_const
      have hray_tend : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝[≠] e₀) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ray ?_ ?_
        · simpa only [ray, sub_zero, one_smul] using
            (hray_cont.tendsto 0).mono_left nhdsWithin_le_nhds
        · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) h_mem ↦ ?_
          have h_eq : ray t = e₀ := Set.mem_singleton_iff.mp h_mem
          have hnorm_diff : ‖e₀ - ray t‖ = 0 := by rw [h_eq, sub_self, norm_zero]
          have hcalc : ‖e₀ - ray t‖ = t := by
            have hsub : e₀ - ray t = t • e₀ := by
              dsimp [ray]
              rw [sub_smul, one_smul, sub_sub_cancel]
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he₀_norm, mul_one]
          linarith
      refine TauCeti.le_descendingSlope_of_tendsto hray_tend
        (f := fun _ : ℝ ↦ (1 : ℝ≥0∞)) tendsto_const_nhds ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_lt1 : t < 1 := ht.2
      have hray_norm : ‖ray t‖ = 1 - t := by
        dsimp [ray]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he₀_norm, mul_one]
      have hsub_e₀ : ‖e₀ - ray t‖ = t := by
        have hsub : e₀ - ray t = t • e₀ := by
          dsimp [ray]
          rw [sub_smul, one_smul, sub_sub_cancel]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
      dsimp only [f]
      rw [sub_zero, sub_zero, he₀_norm, hray_norm, ← EReal.coe_sub, EReal.real_coe_toENNReal,
        show (1 : ℝ) - (1 - t) = t by ring, edist_dist, dist_eq_norm, hsub_e₀,
        ENNReal.div_self (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top]
  refine ⟨Y₁, Y₂, ⟨0, h00.1⟩, ⟨0, h00.2⟩, hY₁_cl, hY₁_sep, hY₁_ne_univ,
    hY₂_cl, hY₂_sep, hY₂_ne_univ, hY_ne_univ, hee.2, h00.1, hee.1, h00.2, ?_, ?_,
    hslope Y₁ Y₂ hY_mem⟩
  · rw [← hslope Y₁ Y₂ hY_mem ⟨0, h00.1⟩ ⟨0, h00.2⟩]
    exact hslope0
  · rw [← hslope Y₁ Y₂ hY_mem ⟨e₀, hee.1⟩ ⟨0, h00.2⟩]
    exact hslope_e₀

end NonSeparableProductSlopeWitness

end Papers.arxiv_2205_01599
