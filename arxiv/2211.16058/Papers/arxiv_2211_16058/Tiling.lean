module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.Periodization

/-!
# Translational Tiling of the Real Line and Integers

Foundational translational tiling predicates, additive-circle periodization bridges, vector and
integer proportionality criteria, integrable and nonnegative level proportionality (`propA2_1`), and
canonical box-convolution and small-support witnesses for Etkind & Lev, *Functions tiling
simultaneously with two arithmetic progressions*.

## Main declarations

- Real & integer translational tiling predicates:
  `Papers.arxiv_2211_16058.TilesReal`, `Papers.arxiv_2211_16058.TilesProgReal`,
  `Papers.arxiv_2211_16058.SimultaneousTile`, `Papers.arxiv_2211_16058.TilesInt`,
  `Papers.arxiv_2211_16058.SimultaneousIntTile`.
- Additive-circle periodization & support-projection bridges:
  `Papers.arxiv_2211_16058.tilesProgReal_iff_automorphize`,
  `Papers.arxiv_2211_16058.tilesProgReal_iff_automorphize_of_support_measure_ne_top`,
  `Papers.arxiv_2211_16058.tilesProgReal_iff_automorphize_of_integrable`,
  `Papers.arxiv_2211_16058.TilesProgReal.integral_eq`,
  `Papers.arxiv_2211_16058.TilesProgReal.volume_coe_image_support_eq`,
  `Papers.arxiv_2211_16058.TilesProgReal.volume_compl_coe_image_support_eq_zero`,
  `Papers.arxiv_2211_16058.SimultaneousTile.le_volume_support`.
- Vector & natural-number proportionality:
  `Papers.arxiv_2211_16058.IsProportionalVec`, `Papers.arxiv_2211_16058.IsNatProportional`,
  `Papers.arxiv_2211_16058.isProportionalVec_iff_mul_eq`,
  `Papers.arxiv_2211_16058.isNatProportional_iff_exists_pos_coprime`.
- Nonnegative & $L^1$ level proportionality:
  `Papers.arxiv_2211_16058.IsNonnegComplex`, `Papers.arxiv_2211_16058.propA2_1`,
  `Papers.arxiv_2211_16058.propA2_1_real`.
- Canonical witnesses:
  `Papers.arxiv_2211_16058.boxConv`, `Papers.arxiv_2211_16058.boxConv_eq_integral_indicator`,
  `Papers.arxiv_2211_16058.simultaneousTile_boxConv`,
  `Papers.arxiv_2211_16058.exists_simultaneousTile_zero_measure_support_pos_le`.

## Source correspondence

- : `Papers.arxiv_2211_16058.TilesReal`
- : `Papers.arxiv_2211_16058.TilesProgReal`,
  `Papers.arxiv_2211_16058.SimultaneousTile`
- : `Papers.arxiv_2211_16058.tilesProgReal_iff_automorphize`,
  `Papers.arxiv_2211_16058.tilesProgReal_iff_automorphize_of_support_measure_ne_top`,
  `Papers.arxiv_2211_16058.tilesProgReal_iff_automorphize_of_integrable`
- : `Papers.arxiv_2211_16058.TilesProgReal.volume_coe_image_support_eq`,
  `Papers.arxiv_2211_16058.TilesProgReal.volume_compl_coe_image_support_eq_zero`
- : `Papers.arxiv_2211_16058.TilesInt`
- : `Papers.arxiv_2211_16058.SimultaneousIntTile`
- : `Papers.arxiv_2211_16058.propA2_1`,
  `Papers.arxiv_2211_16058.propA2_1_real`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_16058

section RealTiling

/-- A function `f : ℝ → ℂ` tiles `ℝ` at level `w` with translation set `Λ` if the series
`∑' l : Λ, f (x - l)` converges absolutely and sums to `w` for Lebesgue almost every `x : ℝ`. -/
def TilesReal (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) : Prop :=
  ∀ᵐ x ∂volume, Summable (fun l : Λ ↦ ‖f (x - l)‖) ∧ (∑' l : Λ, f (x - l)) = w

theorem tilesReal_def (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) :
    TilesReal f Λ w =
      (∀ᵐ x ∂volume, Summable (fun l : Λ ↦ ‖f (x - l)‖) ∧ (∑' l : Λ, f (x - l)) = w) :=
  rfl

@[simp, grind =]
theorem tilesReal_iff {f : ℝ → ℂ} {Λ : Set ℝ} {w : ℂ} :
    TilesReal f Λ w ↔
      ∀ᵐ x ∂volume, Summable (fun l : Λ ↦ ‖f (x - l)‖) ∧ (∑' l : Λ, f (x - l)) = w :=
  Iff.rfl

/-- Since `ℂ` is finite-dimensional over `ℝ`, unconditional summability of `l ↦ f (x - l)` is
equivalent to absolute summability `Summable (fun l : Λ ↦ ‖f (x - l)‖)`. -/
theorem tilesReal_iff_summable {f : ℝ → ℂ} {Λ : Set ℝ} {w : ℂ} :
    TilesReal f Λ w ↔
      ∀ᵐ x ∂volume, Summable (fun l : Λ ↦ f (x - l)) ∧ (∑' l : Λ, f (x - l)) = w := by
  simp only [tilesReal_iff, summable_norm_iff]

/-- Modifying `f` on a Lebesgue null set preserves `TilesReal f Λ w` for any countable `Λ`. -/
theorem TilesReal.congr_ae {f g : ℝ → ℂ} {Λ : Set ℝ} {w : ℂ} (hΛ : Λ.Countable)
    (h : TilesReal f Λ w) (hfg : f =ᵐ[volume] g) : TilesReal g Λ w := by
  have : Countable Λ := hΛ.to_subtype
  have hall : ∀ᵐ x ∂volume, ∀ l : Λ, f (x - l) = g (x - l) := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_sub_right volume (l : ℝ)).quasiMeasurePreserving.ae hfg
  rw [tilesReal_iff] at h ⊢
  filter_upwards [h, hall] with x ⟨hsum, htsum⟩ hxeq
  refine ⟨hsum.congr fun l ↦ congrArg (‖·‖) (hxeq l), ?_⟩
  rw [← htsum]
  exact tsum_congr fun l ↦ (hxeq l).symm

/-- A function `f : ℝ → ℂ` tiles `ℝ` along the arithmetic progression `αℤ` at level `p` if
`∑' k : ℤ, f (x - k * α)` converges absolutely and sums to `p` almost everywhere. -/
def TilesProgReal (f : ℝ → ℂ) (α : ℝ) (p : ℂ) : Prop :=
  ∀ᵐ x ∂volume, Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) ∧ (∑' k : ℤ, f (x - k * α)) = p

theorem tilesProgReal_def (f : ℝ → ℂ) (α : ℝ) (p : ℂ) :
    TilesProgReal f α p =
      (∀ᵐ x ∂volume, Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) ∧ (∑' k : ℤ, f (x - k * α)) = p) :=
  rfl

@[simp, grind =]
theorem tilesProgReal_iff {f : ℝ → ℂ} {α : ℝ} {p : ℂ} :
    TilesProgReal f α p ↔
      ∀ᵐ x ∂volume, Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) ∧ (∑' k : ℤ, f (x - k * α)) = p :=
  Iff.rfl

/-- Characterization of `TilesProgReal` using `Summable (fun k : ℤ ↦ f (x - k * α))`. -/
theorem tilesProgReal_iff_summable {f : ℝ → ℂ} {α : ℝ} {p : ℂ} :
    TilesProgReal f α p ↔
      ∀ᵐ x ∂volume, Summable (fun k : ℤ ↦ f (x - k * α)) ∧ (∑' k : ℤ, f (x - k * α)) = p := by
  simp only [tilesProgReal_iff, summable_norm_iff]

/-- When `α ≠ 0`, tiling along the `ℤ`-indexed progression `k * α` is equivalent to `TilesReal`
with respect to the subgroup `(AddSubgroup.zmultiples α : Set ℝ)`. -/
theorem tilesProgReal_iff_tilesReal_zmultiples {f : ℝ → ℂ} {α : ℝ} (hα : α ≠ 0) {p : ℂ} :
    TilesProgReal f α p ↔ TilesReal f (AddSubgroup.zmultiples α : Set ℝ) p := by
  let e : ℤ ≃ (AddSubgroup.zmultiples α : Set ℝ) :=
    (AddSubgroup.zmultiplesEquivInt hα).symm.toEquiv
  have he (k : ℤ) : ((e k : (AddSubgroup.zmultiples α : Set ℝ)) : ℝ) = (k : ℝ) * α := by
    simp [e, zsmul_eq_mul]
  rw [tilesProgReal_iff, tilesReal_iff]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  have hsum_eq :
      Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) ↔
        Summable (fun l : (AddSubgroup.zmultiples α : Set ℝ) ↦ ‖f (x - l)‖) := by
    rw [← e.summable_iff]
    exact summable_congr fun k ↦ by simp [he]
  have htsum_eq :
      (∑' k : ℤ, f (x - k * α)) = ∑' l : (AddSubgroup.zmultiples α : Set ℝ), f (x - l) := by
    rw [← e.tsum_eq]
    exact tsum_congr fun k ↦ by simp [he]
  rw [hsum_eq, htsum_eq]

theorem TilesProgReal.ae_summable_norm {f : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) : ∀ᵐ x ∂volume, Summable fun k : ℤ ↦ ‖f (x - k * α)‖ :=
  (tilesProgReal_iff.mp h).mono fun _ hx ↦ hx.1

theorem TilesProgReal.ae_summable {f : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) : ∀ᵐ x ∂volume, Summable fun k : ℤ ↦ f (x - k * α) :=
  (tilesProgReal_iff_summable.mp h).mono fun _ hx ↦ hx.1

theorem TilesProgReal.ae_tsum_eq {f : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) : ∀ᵐ x ∂volume, (∑' k : ℤ, f (x - k * α)) = p :=
  (tilesProgReal_iff.mp h).mono fun _ hx ↦ hx.2

/-- Modifying `f` on a Lebesgue null set preserves `TilesProgReal f α p`. -/
theorem TilesProgReal.congr_ae {f g : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) (hfg : f =ᵐ[volume] g) : TilesProgReal g α p := by
  have hall : ∀ᵐ x ∂volume, ∀ k : ℤ, f (x - k * α) = g (x - k * α) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_sub_right volume ((k : ℝ) * α)).quasiMeasurePreserving.ae hfg
  rw [tilesProgReal_iff] at h ⊢
  filter_upwards [h, hall] with x ⟨hsum, htsum⟩ hxeq
  refine ⟨hsum.congr fun k ↦ congrArg (‖·‖) (hxeq k), ?_⟩
  rw [← htsum]
  exact tsum_congr fun k ↦ (hxeq k).symm

/-- Almost-everywhere congruence equivalence for `TilesProgReal`. -/
theorem tilesProgReal_congr_ae {f g : ℝ → ℂ} {α : ℝ} {p : ℂ} (hfg : f =ᵐ[volume] g) :
    TilesProgReal f α p ↔ TilesProgReal g α p :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

/-- The zero function tiles `ℝ` along `αℤ` at level `0`. -/
theorem TilesProgReal.zero (α : ℝ) : TilesProgReal 0 α 0 := by
  rw [tilesProgReal_iff]
  exact Eventually.of_forall fun _ ↦ ⟨by simp, tsum_zero⟩

/-- Scaling `f` by a complex scalar `c` scales the tiling level by `c`. -/
theorem TilesProgReal.smul {f : ℝ → ℂ} {α : ℝ} {p : ℂ} (h : TilesProgReal f α p) (c : ℂ) :
    TilesProgReal (c • f) α (c * p) := by
  rw [tilesProgReal_iff] at h ⊢
  filter_upwards [h] with x ⟨hsum, htsum⟩
  refine ⟨?_, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using hsum.mul_left ‖c‖
  · simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, htsum]

/-- Negating the step `α` leaves `TilesProgReal` unchanged. -/
theorem tilesProgReal_neg_step {f : ℝ → ℂ} {α : ℝ} {p : ℂ} :
    TilesProgReal f (-α) p ↔ TilesProgReal f α p := by
  rw [tilesProgReal_iff, tilesProgReal_iff]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  have hsum_eq :
      Summable (fun k : ℤ ↦ ‖f (x - k * (-α))‖) ↔ Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) := by
    rw [← (Equiv.neg ℤ).summable_iff]
    exact summable_congr fun k ↦ by simp [sub_eq_add_neg]
  have htsum_eq : (∑' k : ℤ, f (x - k * (-α))) = ∑' k : ℤ, f (x - k * α) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun k ↦ by simp [sub_eq_add_neg]
  rw [hsum_eq, htsum_eq]

/-- Translating the argument of `f` by `-x₀` preserves `TilesProgReal`. -/
theorem TilesProgReal.comp_sub_right {f : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) (x₀ : ℝ) :
    TilesProgReal (fun x ↦ f (x - x₀)) α p := by
  rw [tilesProgReal_iff] at h ⊢
  have hshift := (measurePreserving_sub_right volume x₀).quasiMeasurePreserving.ae h
  filter_upwards [hshift] with x hx
  have heq : ∀ k : ℤ, x - (k : ℝ) * α - x₀ = (x - x₀) - (k : ℝ) * α := fun _ ↦ by ring
  simpa only [heq] using hx

/-- Translating the argument of `f` by `+ x₀` preserves `TilesProgReal`. -/
theorem TilesProgReal.comp_add_right {f : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) (x₀ : ℝ) :
    TilesProgReal (fun x ↦ f (x + x₀)) α p := by
  simpa only [sub_neg_eq_add] using h.comp_sub_right (-x₀)

theorem tilesProgReal_comp_sub_right_iff {f : ℝ → ℂ} {α : ℝ} {p : ℂ} (x₀ : ℝ) :
    TilesProgReal (fun x ↦ f (x - x₀)) α p ↔ TilesProgReal f α p :=
  ⟨fun h ↦ by simpa using h.comp_add_right x₀, fun h ↦ h.comp_sub_right x₀⟩

theorem tilesProgReal_comp_add_right_iff {f : ℝ → ℂ} {α : ℝ} {p : ℂ} (x₀ : ℝ) :
    TilesProgReal (fun x ↦ f (x + x₀)) α p ↔ TilesProgReal f α p :=
  ⟨fun h ↦ by simpa using h.comp_sub_right x₀, fun h ↦ h.comp_add_right x₀⟩

/-- Dilating the variable by `r⁻¹` for `r ≠ 0` rescales the step `α` to `r * α` without changing
the tiling level `p`. -/
theorem TilesProgReal.comp_inv_mul {f : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) {r : ℝ} (hr : r ≠ 0) :
    TilesProgReal (fun x ↦ f (r⁻¹ * x)) (r * α) p := by
  rw [tilesProgReal_iff] at h ⊢
  have hqm : QuasiMeasurePreserving (fun x : ℝ ↦ r⁻¹ * x) volume volume := by
    simpa only [smul_eq_mul] using
      (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) (inv_ne_zero hr))
  filter_upwards [hqm.ae h] with x hx
  have heq : ∀ k : ℤ, r⁻¹ * (x - (k : ℝ) * (r * α)) = r⁻¹ * x - (k : ℝ) * α := fun k ↦ by
    field_simp [hr]
  simpa only [heq] using hx

/-- Dilating the variable by `r` for `r ≠ 0` rescales the step `α` to `r⁻¹ * α`. -/
theorem TilesProgReal.comp_mul {f : ℝ → ℂ} {α : ℝ} {p : ℂ}
    (h : TilesProgReal f α p) {r : ℝ} (hr : r ≠ 0) :
    TilesProgReal (fun x ↦ f (r * x)) (r⁻¹ * α) p := by
  simpa only [inv_inv] using h.comp_inv_mul (inv_ne_zero hr)

theorem tilesProgReal_comp_inv_mul_iff {f : ℝ → ℂ} {α : ℝ} {p : ℂ} {r : ℝ} (hr : r ≠ 0) :
    TilesProgReal (fun x ↦ f (r⁻¹ * x)) (r * α) p ↔ TilesProgReal f α p :=
  ⟨fun h ↦ by simpa [hr] using h.comp_mul hr, fun h ↦ h.comp_inv_mul hr⟩

end RealTiling

section CirclePeriodization

/-- Periodization equivalence: `f` tiles along `αℤ` at level `p` if and only if the translate
series converges absolutely a.e. and `QuotientAddGroup.automorphize f = p` a.e. on `AddCircle α`. -/
theorem tilesProgReal_iff_automorphize {f : ℝ → ℂ} {α : ℝ} [Fact (0 < α)] {p : ℂ} :
    TilesProgReal f α p ↔
      (∀ᵐ x ∂volume, Summable (fun k : ℤ ↦ ‖f (x - k * α)‖)) ∧
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f =ᵐ[volume]
          Function.const (AddCircle α) p := by
  rw [tilesProgReal_iff, eventually_and]
  refine and_congr_right fun _ ↦ ?_
  have hcoe : (∀ᵐ x : ℝ, (∑' k : ℤ, f (x - k * α)) = p) ↔
      ∀ᵐ x : ℝ, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f
        (x : AddCircle α) = p := by
    refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
    rw [AddCircle.automorphize_coe_eq_tsum_sub_mul]
  rw [hcoe]
  exact AddCircle.ae_coe_iff (p := α) (P := fun θ ↦
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f θ = p)

/-- Finite-measure-support periodization equivalence: when `volume (Function.support f) ≠ ⊤`,
absolute summability holds a.e. automatically, so `TilesProgReal f α p` holds if and only if
`QuotientAddGroup.automorphize f = p` a.e. on `AddCircle α`. -/
theorem tilesProgReal_iff_automorphize_of_support_measure_ne_top {f : ℝ → ℂ} {α : ℝ}
    [Fact (0 < α)] {p : ℂ} (hsupp : volume (Function.support f) ≠ ⊤) :
    TilesProgReal f α p ↔
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f =ᵐ[volume]
        Function.const (AddCircle α) p := by
  rw [tilesProgReal_iff_automorphize]
  have hae : ∀ᵐ x ∂volume, Summable (fun k : ℤ ↦ ‖f (x - k * α)‖) := by
    filter_upwards [AddCircle.ae_coe_iff.mpr
      (AddCircle.ae_summable_norm_sub_mul_of_support_measure_ne_top (p := α) hsupp)] with x hx
    exact hx x rfl
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hae, h⟩⟩

/-- Integrable periodization equivalence: when `Integrable f volume`, absolute summability holds
a.e. automatically, so `TilesProgReal f α p` holds if and only if
`QuotientAddGroup.automorphize f = p` a.e. on `AddCircle α`. -/
theorem tilesProgReal_iff_automorphize_of_integrable {f : ℝ → ℂ} {α : ℝ} [Fact (0 < α)] {p : ℂ}
    (hf : Integrable f volume) :
    TilesProgReal f α p ↔
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f =ᵐ[volume]
        Function.const (AddCircle α) p := by
  rw [tilesProgReal_iff_automorphize]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨AddCircle.ae_real_summable_norm_sub_mul hf, h⟩⟩

/-- For an integrable function `f : ℝ → ℂ` tiling `ℝ` along `αℤ` at level `p` with `0 < α`,
its Bochner integral is `p * α`. -/
theorem TilesProgReal.integral_eq {f : ℝ → ℂ} {α : ℝ} [hp : Fact (0 < α)] {p : ℂ}
    (hf : Integrable f volume) (htile : TilesProgReal f α p) :
    ∫ x : ℝ, f x = p * (α : ℂ) := by
  have hae := (tilesProgReal_iff_automorphize_of_integrable hf).mp htile
  rw [← AddCircle.integral_automorphize_eq (p := α) hf, integral_congr_ae hae]
  have hconst : (∫ _ : AddCircle α, p) = p * (α : ℂ) := by
    rw [integral_const, measureReal_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal hp.out.le, Complex.real_smul, mul_comm]
  exact hconst

/-- If `f : ℝ → ℂ` tiles along `αℤ` at a nonzero level `p`, then the complement of the
projection of `Function.support f` onto `AddCircle α` has circle measure `0`. -/
theorem TilesProgReal.volume_compl_coe_image_support_eq_zero {f : ℝ → ℂ} {α : ℝ} [Fact (0 < α)]
    {p : ℂ} (hp0 : p ≠ 0) (htile : TilesProgReal f α p) :
    volume (((↑) : ℝ → AddCircle α) '' Function.support f)ᶜ = 0 := by
  rw [← AddCircle.volume_preimage_coe_eq_zero_iff (T := α)]
  refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp htile.ae_tsum_eq)
  have hnot : ∀ k : ℤ, f (x - k * α) = 0 := by
    intro k
    by_contra hne
    apply hx
    refine ⟨x - k * α, hne, ?_⟩
    rw [QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [zsmul_eq_mul]⟩
  simp [hnot, hp0.symm]

/-- If `f : ℝ → ℂ` is measurable and tiles along `αℤ` at a nonzero level `p`, then the projection
of `Function.support f` onto `AddCircle α` has full circle measure `ENNReal.ofReal α`. -/
theorem TilesProgReal.volume_coe_image_support_eq {f : ℝ → ℂ} {α : ℝ} [Fact (0 < α)] {p : ℂ}
    (hf : Measurable f) (hp0 : p ≠ 0) (htile : TilesProgReal f α p) :
    volume (((↑) : ℝ → AddCircle α) '' Function.support f) = ENNReal.ofReal α := by
  let S : Set (AddCircle α) := ((↑) : ℝ → AddCircle α) '' Function.support f
  have hS_meas : MeasurableSet S :=
    AddCircle.measurableSet_coe_image (hf (measurableSet_singleton (0 : ℂ)).compl)
  have hcompl : volume Sᶜ = 0 := htile.volume_compl_coe_image_support_eq_zero hp0
  have huniv := measure_add_measure_compl hS_meas (μ := (volume : Measure (AddCircle α)))
  rw [hcompl, add_zero, AddCircle.measure_univ] at huniv
  exact huniv

/-- Basic support-measure lower bound for a single progression tiling: if `0 < α`, `f` is
measurable, `p ≠ 0`, and `TilesProgReal f α p`, then
`ENNReal.ofReal α ≤ volume (Function.support f)`. -/
theorem TilesProgReal.le_volume_support {f : ℝ → ℂ} {α : ℝ} (hα : 0 < α) {p : ℂ}
    (hf : Measurable f) (hp0 : p ≠ 0) (htile : TilesProgReal f α p) :
    ENNReal.ofReal α ≤ volume (Function.support f) := by
  have : Fact (0 < α) := ⟨hα⟩
  calc
    ENNReal.ofReal α = volume (((↑) : ℝ → AddCircle α) '' Function.support f) :=
      (htile.volume_coe_image_support_eq hf hp0).symm
    _ ≤ volume (Function.support f) := AddCircle.measure_coe_image_le (Function.support f)

end CirclePeriodization

section SimultaneousTiling

/-- Simultaneous tiling of `ℝ` by two arithmetic progressions `αℤ` and `βℤ` at levels `p` and `q`,
meaning `TilesProgReal f α p` and `TilesProgReal f β q`. -/
def SimultaneousTile (f : ℝ → ℂ) (α β : ℝ) (p q : ℂ) : Prop :=
  TilesProgReal f α p ∧ TilesProgReal f β q

theorem simultaneousTile_def (f : ℝ → ℂ) (α β : ℝ) (p q : ℂ) :
    SimultaneousTile f α β p q = (TilesProgReal f α p ∧ TilesProgReal f β q) :=
  rfl

@[simp, grind =]
theorem simultaneousTile_iff {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ} :
    SimultaneousTile f α β p q ↔ TilesProgReal f α p ∧ TilesProgReal f β q :=
  Iff.rfl

theorem SimultaneousTile.left {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) : TilesProgReal f α p :=
  h.1

theorem SimultaneousTile.right {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) : TilesProgReal f β q :=
  h.2

theorem SimultaneousTile.symm {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) : SimultaneousTile f β α q p :=
  ⟨h.2, h.1⟩

theorem SimultaneousTile.congr_ae {f g : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) (hfg : f =ᵐ[volume] g) :
    SimultaneousTile g α β p q :=
  ⟨h.1.congr_ae hfg, h.2.congr_ae hfg⟩

theorem simultaneousTile_congr_ae {f g : ℝ → ℂ} {α β : ℝ} {p q : ℂ} (hfg : f =ᵐ[volume] g) :
    SimultaneousTile f α β p q ↔ SimultaneousTile g α β p q :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

theorem SimultaneousTile.zero (α β : ℝ) : SimultaneousTile 0 α β 0 0 :=
  ⟨TilesProgReal.zero α, TilesProgReal.zero β⟩

theorem SimultaneousTile.smul {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) (c : ℂ) :
    SimultaneousTile (c • f) α β (c * p) (c * q) :=
  ⟨h.1.smul c, h.2.smul c⟩

theorem SimultaneousTile.comp_sub_right {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) (x₀ : ℝ) :
    SimultaneousTile (fun x ↦ f (x - x₀)) α β p q :=
  ⟨h.1.comp_sub_right x₀, h.2.comp_sub_right x₀⟩

theorem SimultaneousTile.comp_add_right {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) (x₀ : ℝ) :
    SimultaneousTile (fun x ↦ f (x + x₀)) α β p q :=
  ⟨h.1.comp_add_right x₀, h.2.comp_add_right x₀⟩

theorem SimultaneousTile.comp_inv_mul {f : ℝ → ℂ} {α β : ℝ} {p q : ℂ}
    (h : SimultaneousTile f α β p q) {r : ℝ} (hr : 0 < r) :
    SimultaneousTile (fun x ↦ f (r⁻¹ * x)) (r * α) (r * β) p q :=
  ⟨h.1.comp_inv_mul hr.ne', h.2.comp_inv_mul hr.ne'⟩

theorem simultaneousTile_iff_automorphize_of_support_measure_ne_top {f : ℝ → ℂ} {α β : ℝ}
    [Fact (0 < α)] [Fact (0 < β)] {p q : ℂ} (hsupp : volume (Function.support f) ≠ ⊤) :
    SimultaneousTile f α β p q ↔
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f =ᵐ[volume]
          Function.const (AddCircle α) p ∧
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) f =ᵐ[volume]
          Function.const (AddCircle β) q := by
  rw [simultaneousTile_iff, tilesProgReal_iff_automorphize_of_support_measure_ne_top hsupp,
    tilesProgReal_iff_automorphize_of_support_measure_ne_top hsupp]

/-- Basic support-measure lower bound: if `0 < α`, `0 < β`, `f` is measurable, `p ≠ 0`, `q ≠ 0`,
and `SimultaneousTile f α β p q`, then `ENNReal.ofReal (max α β) ≤ volume (Function.support f)`. -/
theorem SimultaneousTile.le_volume_support {f : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p q : ℂ} (hf : Measurable f) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (h : SimultaneousTile f α β p q) :
    ENNReal.ofReal (max α β) ≤ volume (Function.support f) := by
  rcases le_total α β with hle | hle
  · rw [max_eq_right hle]
    exact h.2.le_volume_support hβ hf hq0
  · rw [max_eq_left hle]
    exact h.1.le_volume_support hα hf hp0

end SimultaneousTiling

section IntegerTiling

/-- A function `g : ℤ → ℂ` tiles `ℤ` at level `w` with translation set `Λ : Set ℤ` if
`∑' l : Λ, g (t - l)` converges absolutely and sums to `w` for every `t : ℤ`. -/
def TilesInt (g : ℤ → ℂ) (Λ : Set ℤ) (w : ℂ) : Prop :=
  ∀ t : ℤ, Summable (fun l : Λ ↦ ‖g (t - l)‖) ∧ (∑' l : Λ, g (t - l)) = w

theorem tilesInt_def (g : ℤ → ℂ) (Λ : Set ℤ) (w : ℂ) :
    TilesInt g Λ w =
      (∀ t : ℤ, Summable (fun l : Λ ↦ ‖g (t - l)‖) ∧ (∑' l : Λ, g (t - l)) = w) :=
  rfl

@[simp, grind =]
theorem tilesInt_iff {g : ℤ → ℂ} {Λ : Set ℤ} {w : ℂ} :
    TilesInt g Λ w ↔
      ∀ t : ℤ, Summable (fun l : Λ ↦ ‖g (t - l)‖) ∧ (∑' l : Λ, g (t - l)) = w :=
  Iff.rfl

theorem tilesInt_iff_summable {g : ℤ → ℂ} {Λ : Set ℤ} {w : ℂ} :
    TilesInt g Λ w ↔
      ∀ t : ℤ, Summable (fun l : Λ ↦ g (t - l)) ∧ (∑' l : Λ, g (t - l)) = w := by
  simp only [tilesInt_iff, summable_norm_iff]

/-- Simultaneous tiling of `ℤ` by two arithmetic progressions `nℤ` and `mℤ` at levels `p` and `q`,
requiring pointwise absolute summability and constant translate sums `p` and `q` on `ℤ`. -/
def SimultaneousIntTile (g : ℤ → ℂ) (n m : ℕ) (p q : ℂ) : Prop :=
  (∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (n : ℤ))‖) ∧ (∑' k : ℤ, g (t - k * (n : ℤ))) = p) ∧
    (∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (m : ℤ))‖) ∧ (∑' k : ℤ, g (t - k * (m : ℤ))) = q)

theorem simultaneousIntTile_def (g : ℤ → ℂ) (n m : ℕ) (p q : ℂ) :
    SimultaneousIntTile g n m p q =
      ((∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (n : ℤ))‖) ∧
          (∑' k : ℤ, g (t - k * (n : ℤ))) = p) ∧
        (∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (m : ℤ))‖) ∧
          (∑' k : ℤ, g (t - k * (m : ℤ))) = q)) :=
  rfl

@[simp, grind =]
theorem simultaneousIntTile_iff {g : ℤ → ℂ} {n m : ℕ} {p q : ℂ} :
    SimultaneousIntTile g n m p q ↔
      (∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (n : ℤ))‖) ∧
          (∑' k : ℤ, g (t - k * (n : ℤ))) = p) ∧
        (∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (m : ℤ))‖) ∧
          (∑' k : ℤ, g (t - k * (m : ℤ))) = q) :=
  Iff.rfl

private theorem tilesProgInt_iff_tilesInt_zmultiples {g : ℤ → ℂ} {n : ℕ} (hn : 0 < n) {p : ℂ} :
    (∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (n : ℤ))‖) ∧ (∑' k : ℤ, g (t - k * (n : ℤ))) = p) ↔
      TilesInt g (AddSubgroup.zmultiples (n : ℤ) : Set ℤ) p := by
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let e : ℤ ≃ (AddSubgroup.zmultiples (n : ℤ) : Set ℤ) :=
    (AddSubgroup.zmultiplesEquivInt hn0).symm.toEquiv
  have he (k : ℤ) :
      ((e k : (AddSubgroup.zmultiples (n : ℤ) : Set ℤ)) : ℤ) = k * (n : ℤ) := by
    simp [e]
  rw [tilesInt_iff]
  refine forall_congr' fun t ↦ ?_
  have hsum_eq :
      Summable (fun k : ℤ ↦ ‖g (t - k * (n : ℤ))‖) ↔
        Summable (fun l : (AddSubgroup.zmultiples (n : ℤ) : Set ℤ) ↦ ‖g (t - l)‖) := by
    rw [← e.summable_iff]
    exact summable_congr fun k ↦ by simp [he]
  have htsum_eq :
      (∑' k : ℤ, g (t - k * (n : ℤ))) =
        ∑' l : (AddSubgroup.zmultiples (n : ℤ) : Set ℤ), g (t - l) := by
    rw [← e.tsum_eq]
    exact tsum_congr fun k ↦ by simp [he]
  rw [hsum_eq, htsum_eq]

/-- When `0 < n` and `0 < m`, `SimultaneousIntTile` is equivalent to tiling `ℤ` simultaneously
with the subgroups `AddSubgroup.zmultiples (n : ℤ)` and `AddSubgroup.zmultiples (m : ℤ)`. -/
theorem simultaneousIntTile_iff_tilesInt {g : ℤ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p q : ℂ} :
    SimultaneousIntTile g n m p q ↔
      TilesInt g (AddSubgroup.zmultiples (n : ℤ) : Set ℤ) p ∧
        TilesInt g (AddSubgroup.zmultiples (m : ℤ) : Set ℤ) q := by
  rw [simultaneousIntTile_iff, tilesProgInt_iff_tilesInt_zmultiples hn,
    tilesProgInt_iff_tilesInt_zmultiples hm]

theorem SimultaneousIntTile.symm {g : ℤ → ℂ} {n m : ℕ} {p q : ℂ}
    (h : SimultaneousIntTile g n m p q) : SimultaneousIntTile g m n q p :=
  ⟨h.2, h.1⟩

theorem SimultaneousIntTile.smul {g : ℤ → ℂ} {n m : ℕ} {p q : ℂ}
    (h : SimultaneousIntTile g n m p q) (c : ℂ) :
    SimultaneousIntTile (c • g) n m (c * p) (c * q) := by
  rw [simultaneousIntTile_iff] at h ⊢
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using (h.1 t).1.mul_left ‖c‖
    · simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, (h.1 t).2]
  · refine ⟨?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using (h.2 t).1.mul_left ‖c‖
    · simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, (h.2 t).2]

theorem SimultaneousIntTile.comp_sub_right {g : ℤ → ℂ} {n m : ℕ} {p q : ℂ}
    (h : SimultaneousIntTile g n m p q) (t₀ : ℤ) :
    SimultaneousIntTile (fun t ↦ g (t - t₀)) n m p q := by
  rw [simultaneousIntTile_iff] at h ⊢
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have heq : ∀ k : ℤ, t - k * (n : ℤ) - t₀ = (t - t₀) - k * (n : ℤ) := fun _ ↦ by ring
    simpa only [heq] using h.1 (t - t₀)
  · have heq : ∀ k : ℤ, t - k * (m : ℤ) - t₀ = (t - t₀) - k * (m : ℤ) := fun _ ↦ by ring
    simpa only [heq] using h.2 (t - t₀)

theorem SimultaneousIntTile.comp_add_right {g : ℤ → ℂ} {n m : ℕ} {p q : ℂ}
    (h : SimultaneousIntTile g n m p q) (t₀ : ℤ) :
    SimultaneousIntTile (fun t ↦ g (t + t₀)) n m p q := by
  simpa only [sub_neg_eq_add] using h.comp_sub_right (-t₀)

end IntegerTiling

section Proportionality

/-- A vector `u : ℂ × ℂ` is proportional to `v : ℂ × ℂ` if `u = c • v` for some `c : ℂ`. -/
def IsProportionalVec (u v : ℂ × ℂ) : Prop :=
  ∃ c : ℂ, u = c • v

theorem isProportionalVec_def (u v : ℂ × ℂ) :
    IsProportionalVec u v = (∃ c : ℂ, u = c • v) :=
  rfl

@[simp, grind =]
theorem isProportionalVec_iff {u v : ℂ × ℂ} :
    IsProportionalVec u v ↔ ∃ c : ℂ, u = c • v :=
  Iff.rfl

theorem isProportionalVec_zero_left (v : ℂ × ℂ) : IsProportionalVec 0 v :=
  ⟨0, by simp⟩

/-- Cross-product characterization of vector proportionality when `v ≠ 0`. -/
theorem isProportionalVec_iff_mul_eq {u v : ℂ × ℂ} (hv : v ≠ 0) :
    IsProportionalVec u v ↔ u.1 * v.2 = u.2 * v.1 := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  constructor
  · rintro ⟨c, hc⟩
    have h1 : u₁ = c * v₁ := congrArg Prod.fst hc
    have h2 : u₂ = c * v₂ := congrArg Prod.snd hc
    rw [h1, h2]
    ring
  · intro hmul
    by_cases hv₁ : v₁ = 0
    · have hv₂ : v₂ ≠ 0 := fun hv₂0 ↦ hv (Prod.ext hv₁ hv₂0)
      have hu₁ : u₁ = 0 := by
        rw [hv₁, mul_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right hv₂
      refine ⟨u₂ / v₂, Prod.ext ?_ ?_⟩
      · simp [hu₁, hv₁]
      · simp [div_mul_cancel₀ _ hv₂]
    · refine ⟨u₁ / v₁, Prod.ext ?_ ?_⟩
      · simp [div_mul_cancel₀ _ hv₁]
      · change u₂ = (u₁ / v₁) * v₂
        rw [div_mul_eq_mul_div, hmul, mul_div_cancel_right₀ _ hv₁]

/-- Proportionality of `(p, q)` to `((β : ℂ), (α : ℂ))` when `α ≠ 0`. -/
theorem isProportionalVec_real_pair_iff {p q : ℂ} {α β : ℝ} (hα : α ≠ 0) :
    IsProportionalVec (p, q) ((β : ℂ), (α : ℂ)) ↔ p * (α : ℂ) = q * (β : ℂ) :=
  isProportionalVec_iff_mul_eq fun h ↦ hα (Complex.ofReal_eq_zero.mp (congrArg Prod.snd h))

/-- A pair `(p, q) : ℂ × ℂ` is naturally proportional if it is proportional to `(n, m)` for some
nonnegative integers `n, m : ℕ`. -/
def IsNatProportional (p q : ℂ) : Prop :=
  ∃ n m : ℕ, IsProportionalVec (p, q) ((n : ℂ), (m : ℂ))

theorem isNatProportional_def (p q : ℂ) :
    IsNatProportional p q = ∃ n m : ℕ, IsProportionalVec (p, q) ((n : ℂ), (m : ℂ)) :=
  rfl

@[simp, grind =]
theorem isNatProportional_iff {p q : ℂ} :
    IsNatProportional p q ↔ ∃ n m : ℕ, IsProportionalVec (p, q) ((n : ℂ), (m : ℂ)) :=
  Iff.rfl

theorem isNatProportional_zero_left (q : ℂ) : IsNatProportional 0 q :=
  ⟨0, 1, q, by simp⟩

theorem isNatProportional_zero_right (p : ℂ) : IsNatProportional p 0 :=
  ⟨1, 0, p, by simp⟩

/-- Cross-multiplication characterization of `IsNatProportional p q` when `p ≠ 0` and `q ≠ 0`. -/
theorem isNatProportional_iff_exists_pos_mul_eq {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsNatProportional p q ↔ ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ (m : ℂ) * p = (n : ℂ) * q := by
  constructor
  · rintro ⟨n, m, c, hc⟩
    have hp_eq : p = c * (n : ℂ) := congrArg Prod.fst hc
    have hq_eq : q = c * (m : ℂ) := congrArg Prod.snd hc
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hp (by simp [hp_eq, h0])
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hq (by simp [hq_eq, h0])
    refine ⟨n, m, hn, hm, ?_⟩
    rw [hp_eq, hq_eq]
    ring
  · rintro ⟨n, m, -, hm, hmul⟩
    refine ⟨n, m, q / (m : ℂ), Prod.ext ?_ ?_⟩
    · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp only [Prod.smul_fst, smul_eq_mul]
      rw [mul_comm, mul_div_assoc', ← hmul, mul_div_cancel_left₀ _ hm0]
    · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp [div_mul_cancel₀ _ hm0]

/-- Coprime scaling characterization of `IsNatProportional p q` when `p ≠ 0` and `q ≠ 0`. -/
theorem isNatProportional_iff_exists_pos_coprime {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsNatProportional p q ↔
      ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Nat.Coprime n m ∧ ∃ c : ℂ, c ≠ 0 ∧
        p = c * (n : ℂ) ∧ q = c * (m : ℂ) := by
  rw [isNatProportional_iff_exists_pos_mul_eq hp hq]
  constructor
  · rintro ⟨n, m, hn, hm, hmul⟩
    let d : ℕ := Nat.gcd n m
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hn
    have hcop : Nat.Coprime (n / d) (m / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hn_div : d * (n / d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
    have hm_div : d * (m / d) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
    have hn'_pos : 0 < n / d := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by simpa [h0] using hn_div.symm)
    have hm'_pos : 0 < m / d := Nat.pos_of_ne_zero fun h0 ↦ hm.ne' (by simpa [h0] using hm_div.symm)
    let c : ℂ := q / ((m / d : ℕ) : ℂ)
    have hm'_ne : ((m / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
    have hc_ne : c ≠ 0 := div_ne_zero hq hm'_ne
    have hmul' : ((m / d : ℕ) : ℂ) * p = ((n / d : ℕ) : ℂ) * q := by
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      apply mul_left_cancel₀ hd0
      have h1 : (d : ℂ) * (((m / d : ℕ) : ℂ) * p) = (m : ℂ) * p := by
        rw [← mul_assoc]
        congr 1
        exact_mod_cast hm_div
      have h2 : (d : ℂ) * (((n / d : ℕ) : ℂ) * q) = (n : ℂ) * q := by
        rw [← mul_assoc]
        congr 1
        exact_mod_cast hn_div
      rw [h1, h2, hmul]
    refine ⟨n / d, m / d, hn'_pos, hm'_pos, hcop, c, hc_ne, ?_, ?_⟩
    · simp only [c]
      rw [div_mul_eq_mul_div, mul_comm q, ← hmul', mul_div_cancel_left₀ _ hm'_ne]
    · simp [c, div_mul_cancel₀ _ hm'_ne]
  · rintro ⟨n, m, hn, hm, -, c, -, hp_eq, hq_eq⟩
    refine ⟨n, m, hn, hm, ?_⟩
    rw [hp_eq, hq_eq]
    ring

end Proportionality

section PropA21

/-- A complex-valued function `f : ℝ → ℂ` is pointwise nonnegative if it takes real nonnegative
values everywhere. -/
def IsNonnegComplex (f : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, 0 ≤ (f x).re ∧ (f x).im = 0

theorem isNonnegComplex_def (f : ℝ → ℂ) :
    IsNonnegComplex f = ∀ x : ℝ, 0 ≤ (f x).re ∧ (f x).im = 0 :=
  rfl

@[simp, grind =]
theorem isNonnegComplex_iff {f : ℝ → ℂ} :
    IsNonnegComplex f ↔ ∀ x : ℝ, 0 ≤ (f x).re ∧ (f x).im = 0 :=
  Iff.rfl

/-- A measurable nonnegative complex function `f : ℝ → ℂ` tiling along `αℤ` at level `p` (with
`0 < α`) is automatically Lebesgue integrable with `∫ x, f x = p * α`. -/
theorem TilesProgReal.integrable_and_integral_eq_of_isNonnegComplex {f : ℝ → ℂ} {α : ℝ}
    (hα : 0 < α) {p : ℂ} (hf_meas : Measurable f) (hf_nn : IsNonnegComplex f)
    (htile : TilesProgReal f α p) :
    Integrable f volume ∧ ∫ x : ℝ, f x = p * (α : ℂ) := by
  have : Fact (0 < α) := ⟨hα⟩
  let g : ℝ → ℝ := fun x ↦ (f x).re
  have hg_meas : Measurable g := Complex.continuous_re.measurable.comp hf_meas
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ (hf_nn x).1
  have hf_eq_coe : f = fun x ↦ (g x : ℂ) := funext fun x ↦
    Complex.ext (by simp [g]) ((hf_nn x).2.trans (by simp))
  have hsummable_tsum := (tilesProgReal_iff_summable.mp htile).exists
  rcases hsummable_tsum with ⟨x₀, hx₀_sum, hx₀_tsum⟩
  have hg_x₀_sum : Summable fun k : ℤ ↦ g (x₀ - k * α) := by
    simpa [g] using Complex.reCLM.summable hx₀_sum
  have hp_re : p.re = ∑' k : ℤ, g (x₀ - k * α) := by
    rw [← hx₀_tsum]
    simpa [g] using Complex.reCLM.map_tsum hx₀_sum
  have hp_im : p.im = 0 := by
    rw [← hx₀_tsum]
    have him := Complex.imCLM.map_tsum hx₀_sum
    have h0 : (fun k : ℤ ↦ (f (x₀ - k * α)).im) = 0 := funext fun k ↦ (hf_nn _).2
    have him' : (∑' k : ℤ, f (x₀ - k * α)).im = ∑' k : ℤ, (f (x₀ - k * α)).im := by
      simpa using him
    have h0' : (∑' k : ℤ, (f (x₀ - k * α)).im) = 0 := by
      simp_rw [fun k : ℤ ↦ (hf_nn (x₀ - k * α)).2, tsum_zero]
    exact him'.trans h0'
  have hp_nonneg : 0 ≤ p.re := hp_re ▸ tsum_nonneg fun k ↦ hg_nn _
  have hp_coe : (p.re : ℂ) = p := Complex.ext rfl hp_im.symm
  let fn : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  have hfn_meas : Measurable fn := hg_meas.ennreal_ofReal
  have hae_sum_g : ∀ᵐ x : ℝ, Summable fun k : ℤ ↦ g (x + k * α) := by
    filter_upwards [htile.ae_summable] with x hx
    have hneg := (Equiv.neg ℤ).summable_iff.mpr hx
    have hre := Complex.reCLM.summable hneg
    refine hre.congr fun k ↦ ?_
    simp [g, sub_eq_add_neg]
  have hae_tsum_g : ∀ᵐ x : ℝ, (∑' k : ℤ, g (x + k * α)) = p.re := by
    filter_upwards [htile.ae_tsum_eq, htile.ae_summable] with x htsum hsum
    have hre : (∑' k : ℤ, f (x - k * α)).re = ∑' k : ℤ, g (x - k * α) := by
      simpa [g] using Complex.reCLM.map_tsum hsum
    have hneg := (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ g (x - k * α))
    rw [← htsum, hre, ← hneg]
    exact tsum_congr fun k ↦ by simp [g, sub_eq_add_neg]
  have hauto_fn :
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) fn =ᵐ[volume]
        fun _ : AddCircle α ↦ ENNReal.ofReal p.re := by
    refine (AddCircle.ae_coe_iff (p := α) (P := fun θ ↦
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) fn θ =
        ENNReal.ofReal p.re)).mp ?_
    filter_upwards [hae_sum_g, hae_tsum_g] with x hx_sum hx_tsum
    rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn _) hx_sum, hx_tsum]
  have hlint_f : (∫⁻ x : ℝ, ‖f x‖ₑ) = ENNReal.ofReal (p.re * α) := by
    have hnorm_eq : (fun x : ℝ ↦ ‖f x‖ₑ) = fn := by
      ext x
      rw [hf_eq_coe, eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg (hg_nn x)]
      simp [fn, ENNReal.ofReal_eq_coe_nnreal (hg_nn x)]
    rw [hnorm_eq, ← AddCircle.lintegral_automorphize_eq (p := α) hfn_meas.aemeasurable,
      lintegral_congr_ae hauto_fn, lintegral_const, AddCircle.measure_univ,
      ENNReal.ofReal_mul hp_nonneg]
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hlint_f]
    exact ENNReal.ofReal_lt_top
  refine ⟨hf_int, htile.integral_eq hf_int⟩

/-- **Integrable or nonnegative level proportionality (`propA2.1`)**: if `α, β > 0` and a
measurable function `f : ℝ → ℂ` is either Lebesgue integrable or pointwise nonnegative and satisfies
`SimultaneousTile f α β p q`, then `(p, q)` is proportional to `(β, α)`, i.e. `p * α = q * β`. -/
theorem propA2_1 {f : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p q : ℂ}
    (hf_meas : Measurable f) (hf_hyp : Integrable f volume ∨ IsNonnegComplex f)
    (htile : SimultaneousTile f α β p q) :
    IsProportionalVec (p, q) ((β : ℂ), (α : ℂ)) := by
  have : Fact (0 < α) := ⟨hα⟩
  have : Fact (0 < β) := ⟨hβ⟩
  rw [isProportionalVec_real_pair_iff hα.ne']
  rcases hf_hyp with hf_int | hf_nn
  · rw [← htile.1.integral_eq hf_int, ← htile.2.integral_eq hf_int]
  · have h1 := htile.1.integrable_and_integral_eq_of_isNonnegComplex hα hf_meas hf_nn
    have h2 := htile.2.integrable_and_integral_eq_of_isNonnegComplex hβ hf_meas hf_nn
    rw [← h1.2, ← h2.2]

/-- Real-valued integrable or nonnegative level proportionality (`propA2.1`) for a measurable
function `f : ℝ → ℝ`. -/
theorem propA2_1_real {f : ℝ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p q : ℝ}
    (hf_meas : Measurable f) (hf_hyp : Integrable f volume ∨ (∀ x, 0 ≤ f x))
    (htile : SimultaneousTile (fun x ↦ (f x : ℂ)) α β (p : ℂ) (q : ℂ)) :
    p * α = q * β := by
  have hf_c_meas : Measurable (fun x ↦ (f x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hf_meas
  have hf_c_hyp :
      Integrable (fun x ↦ (f x : ℂ)) volume ∨ IsNonnegComplex (fun x ↦ (f x : ℂ)) := by
    rcases hf_hyp with hint | hnn
    · exact Or.inl hint.ofReal
    · exact Or.inr fun x ↦ ⟨by simpa using hnn x, by simp⟩
  have hprop := propA2_1 hα hβ hf_c_meas hf_c_hyp htile
  rw [isProportionalVec_real_pair_iff hα.ne'] at hprop
  exact_mod_cast hprop

end PropA21

section Witnesses

/-- Canonical continuous piecewise-linear convolution `(𝟏_{[0,α)} * 𝟏_{[0,β)})(x)` of two half-open
interval indicators, defined explicitly as `(volume (Ioo 0 α ∩ Ioo (x - β) x)).toReal : ℂ`. -/
noncomputable def boxConv (α β x : ℝ) : ℂ :=
  ((volume (Ioo 0 α ∩ Ioo (x - β) x)).toReal : ℂ)

theorem boxConv_def (α β x : ℝ) :
    boxConv α β x = ((volume (Ioo 0 α ∩ Ioo (x - β) x)).toReal : ℂ) :=
  rfl

@[simp, grind =]
theorem boxConv_apply (α β x : ℝ) :
    boxConv α β x = ((volume (Ioo 0 α ∩ Ioo (x - β) x)).toReal : ℂ) :=
  rfl

/-- Integral representation of `boxConv α β x` as `∫ y : ℝ, 𝟏_{[0,α)}(y) * 𝟏_{[0,β)}(x - y)`. -/
theorem boxConv_eq_integral_indicator (α β x : ℝ) :
    boxConv α β x =
      ∫ y : ℝ, (Ico 0 α).indicator (fun _ ↦ (1 : ℂ)) y *
        (Ico 0 β).indicator (fun _ ↦ (1 : ℂ)) (x - y) := by
  let A : Set ℝ := Ico 0 α ∩ {y : ℝ | x - y ∈ Ico 0 β}
  have hind :
      (fun y : ℝ ↦ (Ico 0 α).indicator (fun _ ↦ (1 : ℂ)) y *
          (Ico 0 β).indicator (fun _ ↦ (1 : ℂ)) (x - y)) =
        A.indicator (fun _ ↦ (1 : ℂ)) := by
    ext y
    by_cases hy1 : y ∈ Ico 0 α <;> by_cases hy2 : x - y ∈ Ico 0 β
    · have hyA : y ∈ A := ⟨hy1, hy2⟩
      rw [indicator_of_mem hy1, indicator_of_mem hy2, indicator_of_mem hyA, mul_one]
    · have hyA : y ∉ A := fun h : y ∈ A ↦ hy2 h.2
      rw [indicator_of_mem hy1, indicator_of_notMem hy2, indicator_of_notMem hyA, mul_zero]
    · have hyA : y ∉ A := fun h : y ∈ A ↦ hy1 h.1
      rw [indicator_of_notMem hy1, indicator_of_notMem hyA, zero_mul]
    · have hyA : y ∉ A := fun h : y ∈ A ↦ hy1 h.1
      rw [indicator_of_notMem hy1, indicator_of_notMem hyA, zero_mul]
  have hvol_eq : volume A = volume (Ioo 0 α ∩ Ioo (x - β) x) := by
    have hsub : A = Ico 0 α ∩ Ioc (x - β) x := by
      ext y
      simp only [A, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_Ioc]
      exact and_congr_right'
        ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    have hdiff1 : A \ (Ioo 0 α ∩ Ioo (x - β) x) ⊆ ({0, x} : Set ℝ) := by
      intro y ⟨hyA, hyIoo⟩
      rw [hsub] at hyA
      rcases eq_or_lt_of_le hyA.1.1 with rfl | h0y
      · simp
      · rcases eq_or_lt_of_le hyA.2.2 with rfl | hyx
        · simp
        · exact False.elim (hyIoo ⟨⟨h0y, hyA.1.2⟩, ⟨hyA.2.1, hyx⟩⟩)
    have hdiff2 : (Ioo 0 α ∩ Ioo (x - β) x) \ A = ∅ := by
      rw [sdiff_eq_empty, hsub]
      exact inter_subset_inter Ioo_subset_Ico_self Ioo_subset_Ioc_self
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null hdiff1 ?_
      exact ((finite_singleton x).insert (0 : ℝ)).countable.measure_zero volume
    · simp [hdiff2]
  have hmeas_set : MeasurableSet A :=
    measurableSet_Ico.inter
      (measurableSet_Ico.preimage (continuous_const.sub continuous_id).measurable)
  rw [hind, integral_indicator hmeas_set, setIntegral_const, measureReal_def,
    hvol_eq, Complex.real_smul, mul_one, boxConv_apply]

/-- Explicit piecewise formula for the real overlap length in `boxConv α β x`. -/
theorem boxConv_eq_max (α β x : ℝ) :
    boxConv α β x = ((max (0 : ℝ) (min α x - max 0 (x - β)) : ℝ) : ℂ) := by
  rw [boxConv_apply, Ioo_inter_Ioo, Real.volume_Ioo]
  by_cases hlt : max 0 (x - β) < min α x
  · have hpos : 0 < min α x - max 0 (x - β) := sub_pos.mpr hlt
    rw [ENNReal.toReal_ofReal hpos.le, max_eq_right hpos.le]
  · have hnonpos : min α x - max 0 (x - β) ≤ 0 := sub_nonpos.mpr (le_of_not_gt hlt)
    rw [ENNReal.ofReal_of_nonpos hnonpos, ENNReal.toReal_zero, max_eq_left hnonpos]

/-- `boxConv α β` is continuous on `ℝ` for any `α, β : ℝ`. -/
theorem continuous_boxConv (α β : ℝ) :
    Continuous (boxConv α β) := by
  have heq : boxConv α β = fun x ↦ ((max (0 : ℝ) (min α x - max 0 (x - β)) : ℝ) : ℂ) :=
    funext (boxConv_eq_max α β)
  rw [heq]
  fun_prop

/-- `boxConv α β` vanishes outside `(0, α + β)`. -/
theorem support_boxConv_subset_Ioo (α β : ℝ) :
    Function.support (boxConv α β) ⊆ Ioo 0 (α + β) := by
  intro x hx
  rw [Function.mem_support, boxConv_eq_max α β, ne_eq, Complex.ofReal_eq_zero] at hx
  have hpos : 0 < min α x - max 0 (x - β) := by
    by_contra hle
    exact hx (max_eq_left (not_lt.mp hle))
  have hlt : max 0 (x - β) < min α x := sub_pos.mp hpos
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_right _ _))
  have hxb : x - β < α := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
  exact ⟨hx0, by linarith⟩

/-- Exact open-interval support of `boxConv α β`: `Function.support (boxConv α β) = Ioo 0 (α + β)`
for `α, β > 0`. -/
theorem support_boxConv_eq_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Function.support (boxConv α β) = Ioo 0 (α + β) := by
  refine Subset.antisymm (support_boxConv_subset_Ioo α β) fun x hx ↦ ?_
  rw [Function.mem_support, boxConv_eq_max α β, ne_eq, Complex.ofReal_eq_zero]
  have hlt : max 0 (x - β) < min α x :=
    max_lt (lt_min hα hx.1) (lt_min (by linarith [hx.2]) (by linarith [hβ]))
  have hpos : 0 < min α x - max 0 (x - β) := sub_pos.mpr hlt
  rw [max_eq_right hpos.le]
  exact hpos.ne'

/-- `boxConv α β` has compact topological support `[0, α + β]`. -/
theorem hasCompactSupport_boxConv (α β : ℝ) :
    HasCompactSupport (boxConv α β) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := α + β)) ?_
  exact (support_boxConv_subset_Ioo α β).trans Ioo_subset_Icc_self

/-- `boxConv α β` is pointwise nonnegative as a complex function. -/
theorem isNonnegComplex_boxConv (α β : ℝ) : IsNonnegComplex (boxConv α β) := by
  intro x
  simp [boxConv_apply, ENNReal.toReal_nonneg]

/-- `boxConv α β x = boxConv β α x` for all `α, β, x : ℝ`. -/
theorem boxConv_comm (α β x : ℝ) :
    boxConv α β x = boxConv β α x := by
  rw [boxConv_eq_max α β, boxConv_eq_max β α]
  congr 2
  rw [min_def α x, min_def β x, max_def 0 (x - β), max_def 0 (x - α)]
  split_ifs <;> linarith

/-- For `α, β > 0`, `boxConv α β` tiles `ℝ` along `αℤ` at level `β`. -/
theorem tilesProgReal_boxConv_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    TilesProgReal (boxConv α β) α (β : ℂ) := by
  rw [tilesProgReal_iff]
  refine Eventually.of_forall fun x ↦ ?_
  have hsupp_fin : (Function.support fun k : ℤ ↦ boxConv α β (x - k * α)).Finite := by
    let a : ℤ := ⌊(x - (α + β)) / α⌋
    let b : ℤ := ⌈x / α⌉
    refine (finite_Icc a b).subset fun k hk ↦ ?_
    have hmem := support_boxConv_subset_Ioo α β hk
    refine ⟨?_, ?_⟩
    · have hlt : x - (α + β) < (k : ℝ) * α := by linarith [hmem.2]
      have hdiv : (x - (α + β)) / α < k := (div_lt_iff₀ hα).mpr hlt
      exact le_of_lt (Int.floor_lt.mpr (by exact_mod_cast hdiv))
    · have hlt : (k : ℝ) * α < x := by linarith [hmem.1]
      have hdiv : (k : ℝ) < x / α := (lt_div_iff₀ hα).mpr hlt
      exact le_of_lt (Int.lt_ceil.mpr hdiv)
  let F : Finset ℤ := hsupp_fin.toFinset
  refine ⟨summable_of_ne_finset_zero (s := F) fun k hk ↦ ?_, ?_⟩
  · have hk0 : boxConv α β (x - k * α) = 0 := by
      simpa only [F, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
    rw [hk0, norm_zero]
  · let S : ℤ → Set ℝ := fun k ↦ Ioo ((k : ℝ) * α) (((k : ℝ) + 1) * α) ∩ Ioo (x - β) x
    have hterm : ∀ k : ℤ, boxConv α β (x - k * α) = ((volume (S k)).toReal : ℂ) := by
      intro k
      rw [boxConv_apply]
      congr 2
      have hmp : MeasurePreserving (fun y : ℝ ↦ y + (k : ℝ) * α) volume volume :=
        measurePreserving_add_right volume ((k : ℝ) * α)
      have hpre : (fun y : ℝ ↦ y + (k : ℝ) * α) ⁻¹' S k =
          Ioo 0 α ∩ Ioo ((x - k * α) - β) (x - k * α) := by
        ext y
        simp only [S, mem_preimage, mem_inter_iff, mem_Ioo]
        constructor <;> intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
      rw [← hpre, hmp.measure_preimage
        ((measurableSet_Ioo.inter measurableSet_Ioo).nullMeasurableSet)]
    rw [tsum_eq_sum (s := F) fun k hk ↦ by
      simpa only [F, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk]
    simp_rw [hterm, ← Complex.ofReal_sum]
    congr 1
    have hdisj : Pairwise (Function.onFun Disjoint S) := by
      intro j k hjk
      refine Disjoint.mono inter_subset_left inter_subset_left (Set.disjoint_left.mpr ?_)
      intro y hyj hyk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hlt
        have : ((j : ℝ) + 1) * α ≤ (k : ℝ) * α := mul_le_mul_of_nonneg_right hle hα.le
        linarith [hyj.2, hyk.1]
      · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt hgt
        have : ((k : ℝ) + 1) * α ≤ (j : ℝ) * α := mul_le_mul_of_nonneg_right hle hα.le
        linarith [hyk.2, hyj.1]
    have hS_zero : ∀ k ∉ F, volume (S k) = 0 := by
      intro k hk
      have hk0 : boxConv α β (x - k * α) = 0 := by
        simpa only [F, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
      rw [hterm k, Complex.ofReal_eq_zero] at hk0
      have hfin_S : volume (S k) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono inter_subset_right)
      exact (ENNReal.toReal_eq_zero_iff (volume (S k))).mp hk0 |>.resolve_right hfin_S
    have hsum_toReal :
        (∑ k ∈ F, (volume (S k)).toReal) = (volume (⋃ k : ℤ, S k)).toReal := by
      have hunion_eq : volume (⋃ k : ℤ, S k) = ∑ k ∈ F, volume (S k) := by
        rw [measure_iUnion hdisj fun k ↦ measurableSet_Ioo.inter measurableSet_Ioo,
          tsum_eq_sum hS_zero]
      rw [hunion_eq, ENNReal.toReal_sum fun k _ ↦
        ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono inter_subset_right)]
    rw [hsum_toReal]
    have hae_union : (⋃ k : ℤ, S k) =ᵐ[volume] Ioo (x - β) x := by
      have hsub : (⋃ k : ℤ, S k) ⊆ Ioo (x - β) x := iUnion_subset fun _ ↦ inter_subset_right
      have hdiff : Ioo (x - β) x \ (⋃ k : ℤ, S k) ⊆ (fun k : ℤ ↦ (k : ℝ) * α) '' univ := by
        intro y ⟨hyI, hyU⟩
        let k : ℤ := ⌊y / α⌋
        refine ⟨k, mem_univ k, ?_⟩
        have h1 : (k : ℝ) * α ≤ y := (le_div_iff₀ hα).mp (Int.floor_le (y / α))
        have h2 : y < ((k : ℝ) + 1) * α := (div_lt_iff₀ hα).mp (Int.lt_floor_add_one (y / α))
        by_contra hne
        exact hyU (mem_iUnion.mpr ⟨k, ⟨lt_of_le_of_ne h1 hne, h2⟩, hyI⟩)
      have hnull_pts : volume ((fun k : ℤ ↦ (k : ℝ) * α) '' (univ : Set ℤ)) = 0 :=
        (countable_univ.image _).measure_zero volume
      exact ae_eq_set.mpr
        ⟨measure_mono_null (sdiff_subset_iff.mpr (by simp [hsub])) measure_empty,
          measure_mono_null hdiff hnull_pts⟩
    rw [measure_congr hae_union, Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal hβ.le]

/-- **Canonical smooth/continuous witness**: for any `α, β > 0`, `boxConv α β` is continuous,
compactly supported on `[0, α + β]`, vanishes at `±∞`, is not identically zero, and tiles `ℝ`
simultaneously with `αℤ` and `βℤ` at levels `β` and `α`. -/
theorem simultaneousTile_boxConv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Continuous (boxConv α β) ∧
      HasCompactSupport (boxConv α β) ∧
      Tendsto (boxConv α β) atTop (𝓝 0) ∧
      Tendsto (boxConv α β) atBot (𝓝 0) ∧
      boxConv α β ≠ 0 ∧
      SimultaneousTile (boxConv α β) α β (β : ℂ) (α : ℂ) := by
  have hcont := continuous_boxConv α β
  have hcs := hasCompactSupport_boxConv α β
  have hcocomp : Tendsto (boxConv α β) (cocompact ℝ) (𝓝 0) := hcs.is_zero_at_infty
  rw [cocompact_eq_atBot_atTop] at hcocomp
  have hne : boxConv α β ≠ 0 := by
    intro h0
    have hmem : min α β / 2 ∈ Function.support (boxConv α β) := by
      rw [support_boxConv_eq_Ioo hα hβ]
      have hmin_pos : 0 < min α β := lt_min hα hβ
      exact ⟨by linarith, by linarith [min_le_left α β, min_le_right α β]⟩
    exact hmem (congrFun h0 _)
  have htile_β : TilesProgReal (boxConv α β) β (α : ℂ) := by
    have hcomm : boxConv β α = boxConv α β := funext (boxConv_comm β α)
    exact hcomm ▸ tilesProgReal_boxConv_left hβ hα
  exact ⟨hcont, hcs, hcocomp.mono_left le_sup_right, hcocomp.mono_left le_sup_left, hne,
    tilesProgReal_boxConv_left hα hβ, htile_β⟩

/-- **Small-support level-zero witness**: for any `α, β, ε > 0`, there exists a bounded measurable
compactly supported function `f : ℝ → ℂ` with `0 < volume (Function.support f) ≤ ε` that tiles
`ℝ` simultaneously with `αℤ` and `βℤ` at level `0` (witnessing necessity of `p ≠ 0 ∨ q ≠ 0` in
support-measure lower bounds). -/
theorem exists_simultaneousTile_zero_measure_support_pos_le {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ f : ℝ → ℂ, Measurable f ∧ HasCompactSupport f ∧
      0 < volume (Function.support f) ∧
      volume (Function.support f) ≤ ENNReal.ofReal ε ∧
      SimultaneousTile f α β 0 0 := by
  let δ : ℝ := min (min α β) (ε / 4) / 2
  have hδ : 0 < δ := by
    have h1 : 0 < min α β := lt_min hα hβ
    have h2 : 0 < min (min α β) (ε / 4) := lt_min h1 (by linarith)
    exact half_pos h2
  have h2δ_eq : 2 * δ = min (min α β) (ε / 4) := mul_div_cancel₀ _ two_ne_zero
  have h2δ_le_min : 2 * δ ≤ min α β := by linarith [min_le_left (min α β) (ε / 4)]
  have hδ_lt_α : δ < α := by linarith [min_le_left α β]
  have hδ_lt_β : δ < β := by linarith [min_le_right α β]
  have h4δ_le_ε : 4 * δ ≤ ε := by
    have : 2 * δ ≤ ε / 4 := by linarith [min_le_right (min α β) (ε / 4)]
    linarith
  let g₀ : ℝ → ℂ := (Ioo 0 δ).indicator (fun _ ↦ (1 : ℂ))
  let g₁ : ℝ → ℂ := fun x ↦ g₀ x - g₀ (x - α)
  let f : ℝ → ℂ := fun x ↦ g₁ x - g₁ (x - β)
  have hg₀_meas : Measurable g₀ := measurable_const.indicator measurableSet_Ioo
  have hg₁_meas : Measurable g₁ :=
    hg₀_meas.sub (hg₀_meas.comp (measurable_id.sub measurable_const))
  have hf_meas : Measurable f :=
    hg₁_meas.sub (hg₁_meas.comp (measurable_id.sub measurable_const))
  have hg₀_cs : HasCompactSupport g₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := δ)) fun x hx ↦ by
      by_contra hnot
      exact hx (indicator_of_notMem (fun hm ↦ hnot (Ioo_subset_Icc_self hm)) _)
  have hg₁_cs : HasCompactSupport g₁ := by
    have hshift : HasCompactSupport (fun x ↦ g₀ (x - α)) :=
      hg₀_cs.comp_homeomorph (Homeomorph.subRight α)
    exact hg₀_cs.sub hshift
  have hf_cs : HasCompactSupport f := by
    have hshift : HasCompactSupport (fun x ↦ g₁ (x - β)) :=
      hg₁_cs.comp_homeomorph (Homeomorph.subRight β)
    exact hg₁_cs.sub hshift
  have hsupp_sub :
      Function.support f ⊆
        Ioo 0 δ ∪ Ioo α (α + δ) ∪ Ioo β (β + δ) ∪ Ioo (α + β) (α + β + δ) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hz1 : g₀ x = 0 := indicator_of_notMem h1 _
    have hz2 : g₀ (x - α) = 0 := indicator_of_notMem
      (fun hm ↦ h2 ⟨by linarith [hm.1], by linarith [hm.2]⟩) _
    have hz3 : g₀ (x - β) = 0 := indicator_of_notMem
      (fun hm ↦ h3 ⟨by linarith [hm.1], by linarith [hm.2]⟩) _
    have hz4 : g₀ (x - β - α) = 0 := indicator_of_notMem
      (fun hm ↦ h4 ⟨by linarith [hm.1], by linarith [hm.2]⟩) _
    exact hx (by simp [f, g₁, hz1, hz2, hz3, hz4])
  have hIoo_sub_supp : Ioo 0 δ ⊆ Function.support f := by
    intro x hx
    rw [Function.mem_support]
    have hz1 : g₀ x = 1 := indicator_of_mem hx _
    have hz2 : g₀ (x - α) = 0 :=
      indicator_of_notMem (fun hm ↦ by linarith [hx.2, hm.1, hδ_lt_α]) _
    have hz3 : g₀ (x - β) = 0 :=
      indicator_of_notMem (fun hm ↦ by linarith [hx.2, hm.1, hδ_lt_β]) _
    have hz4 : g₀ (x - β - α) = 0 :=
      indicator_of_notMem (fun hm ↦ by linarith [hx.2, hm.1, hδ_lt_α, hδ_lt_β]) _
    simp [f, g₁, hz1, hz2, hz3, hz4]
  have hvol_pos : 0 < volume (Function.support f) := by
    calc
      0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
      _ = volume (Ioo 0 δ) := by simp [Real.volume_Ioo]
      _ ≤ volume (Function.support f) := measure_mono hIoo_sub_supp
  have hvol_le : volume (Function.support f) ≤ ENNReal.ofReal ε := by
    have hu1 := measure_union_le (μ := volume)
      (Ioo 0 δ ∪ Ioo α (α + δ) ∪ Ioo β (β + δ)) (Ioo (α + β) (α + β + δ))
    have hu2 := measure_union_le (μ := volume) (Ioo 0 δ ∪ Ioo α (α + δ)) (Ioo β (β + δ))
    have hu3 := measure_union_le (μ := volume) (Ioo 0 δ) (Ioo α (α + δ))
    calc
      volume (Function.support f)
        ≤ volume (Ioo 0 δ ∪ Ioo α (α + δ) ∪ Ioo β (β + δ) ∪ Ioo (α + β) (α + β + δ)) :=
          measure_mono hsupp_sub
      _ ≤ volume (Ioo 0 δ ∪ Ioo α (α + δ) ∪ Ioo β (β + δ)) +
            volume (Ioo (α + β) (α + β + δ)) := hu1
      _ ≤ (volume (Ioo 0 δ ∪ Ioo α (α + δ)) + volume (Ioo β (β + δ))) +
            volume (Ioo (α + β) (α + β + δ)) := add_le_add hu2 le_rfl
      _ ≤ ((volume (Ioo 0 δ) + volume (Ioo α (α + δ))) + volume (Ioo β (β + δ))) +
            volume (Ioo (α + β) (α + β + δ)) := add_le_add (add_le_add hu3 le_rfl) le_rfl
      _ = ENNReal.ofReal (4 * δ) := by
          simp only [Real.volume_Ioo, sub_zero, add_sub_cancel_left]
          rw [← ENNReal.ofReal_add hδ.le hδ.le,
            ← ENNReal.ofReal_add (by positivity) hδ.le,
            ← ENNReal.ofReal_add (by positivity) hδ.le]
          exact congrArg ENNReal.ofReal (by ring)
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal h4δ_le_ε
  have htile_diff : ∀ (h : ℝ → ℂ) (γ : ℝ), 0 < γ → HasCompactSupport h →
      TilesProgReal (fun x ↦ h x - h (x - γ)) γ 0 := by
    intro h γ hγ hh_cs
    have : Fact (0 < γ) := ⟨hγ⟩
    have hh_fin : volume (Function.support h) ≠ ⊤ :=
      ne_top_of_le_ne_top hh_cs.isCompact.measure_lt_top.ne
        (measure_mono (subset_tsupport h))
    have hdiff_cs : HasCompactSupport (fun x ↦ h x - h (x - γ)) :=
      hh_cs.sub (hh_cs.comp_homeomorph (Homeomorph.subRight γ))
    have hdiff_fin : volume (Function.support fun x ↦ h x - h (x - γ)) ≠ ⊤ :=
      ne_top_of_le_ne_top hdiff_cs.isCompact.measure_lt_top.ne
        (measure_mono (subset_tsupport _))
    rw [tilesProgReal_iff_automorphize_of_support_measure_ne_top hdiff_fin]
    refine (AddCircle.ae_coe_iff (p := γ) (P := fun θ ↦
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ)
        (fun x ↦ h x - h (x - γ)) θ = 0)).mp ?_
    filter_upwards [AddCircle.ae_coe_iff.mpr
      (AddCircle.ae_summable_sub_mul_of_support_measure_ne_top (p := γ) hh_fin)] with x hx_sum
    have hsum1 : Summable (fun k : ℤ ↦ h (x - k * γ)) := hx_sum x rfl
    have hshift_eq : ∀ k : ℤ, h (x - ((Equiv.addRight (1 : ℤ) k : ℤ) : ℝ) * γ) =
        h (x - k * γ - γ) := fun k ↦ by
      congr 1; simp; ring
    have hsum2 : Summable (fun k : ℤ ↦ h (x - k * γ - γ)) :=
      ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum1).congr hshift_eq
    rw [AddCircle.automorphize_coe_eq_tsum_sub_mul, hsum1.tsum_sub hsum2]
    have heq_tsum : (∑' k : ℤ, h (x - k * γ)) = ∑' k : ℤ, h (x - k * γ - γ) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      exact tsum_congr hshift_eq
    rw [heq_tsum, sub_self]
  have htile_β : TilesProgReal f β 0 := htile_diff g₁ β hβ hg₁_cs
  have htile_α : TilesProgReal f α 0 := by
    have hf_alt : f = fun x ↦ (g₀ x - g₀ (x - β)) - ((g₀ (x - α) - g₀ (x - α - β))) := by
      ext x
      have harg : x - β - α = x - α - β := by ring
      simp only [f, g₁, harg]
      ring
    rw [hf_alt]
    exact htile_diff (fun x ↦ g₀ x - g₀ (x - β)) α hα
      (hg₀_cs.sub (hg₀_cs.comp_homeomorph (Homeomorph.subRight β)))
  exact ⟨f, hf_meas, hf_cs, hvol_pos, hvol_le, htile_α, htile_β⟩

/-- Negative witness for `TilesProgReal`: the constant `1` function on `(0, 1)` does not tile `ℝ`
along `2ℤ` at level `1` (since its support has measure `1 < 2`). -/
theorem not_tilesProgReal_indicator_Ioo_one_two :
    ¬ TilesProgReal ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) 2 1 := by
  intro htile
  have hmeas : Measurable ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) :=
    measurable_const.indicator measurableSet_Ioo
  have hle := htile.le_volume_support (by norm_num : (0 : ℝ) < 2) hmeas one_ne_zero
  have hsupp : Function.support ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) = Ioo 0 1 := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [hx]
  rw [hsupp, Real.volume_Ioo, sub_zero, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle
  linarith

/-- Negative witness for `SimultaneousTile`: the indicator of `(0, 1)` does not simultaneously tile
with `1` and `2` at levels `1` and `1`. -/
theorem not_simultaneousTile_indicator_Ioo_one_two :
    ¬ SimultaneousTile ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) 1 2 1 1 :=
  fun h ↦ not_tilesProgReal_indicator_Ioo_one_two h.2

/-- Positive witness for `SimultaneousIntTile`: the Kronecker delta at `0` simultaneously tiles `ℤ`
along `1ℤ` and `1ℤ` at levels `1` and `1`. -/
theorem simultaneousIntTile_single_zero :
    SimultaneousIntTile (fun t : ℤ ↦ if t = 0 then (1 : ℂ) else 0) 1 1 1 1 := by
  rw [simultaneousIntTile_iff]
  have hstep : ∀ t : ℤ,
      Summable (fun k : ℤ ↦ ‖if t - k * (1 : ℤ) = 0 then (1 : ℂ) else 0‖) ∧
        (∑' k : ℤ, (if t - k * (1 : ℤ) = 0 then (1 : ℂ) else 0)) = 1 := by
    intro t
    refine ⟨summable_of_ne_finset_zero (s := {t}) fun k hk ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hk
      have hne : t - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      simp [hne]
    · rw [tsum_eq_single t]
      · simp
      · intro k hk
        have hne : t - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
        simp [hne]
  exact ⟨hstep, hstep⟩

/-- Negative witness for `SimultaneousIntTile`: the zero function on `ℤ` does not simultaneously
tile `ℤ` at nonzero level `1`. -/
theorem not_simultaneousIntTile_zero_one :
    ¬ SimultaneousIntTile 0 1 1 1 1 := by
  intro h
  have h0 := (h.1 0).2
  simp at h0

/-- Negative witness for `IsNatProportional`: `(1, -1)` is not naturally proportional (no pair of
nonnegative integers `(n, m)` satisfies `c • (n, m) = (1, -1)`). -/
theorem not_isNatProportional_one_neg_one :
    ¬ IsNatProportional 1 (-1) := by
  rw [isNatProportional_iff_exists_pos_mul_eq one_ne_zero (neg_ne_zero.mpr one_ne_zero)]
  rintro ⟨n, m, hn, hm, hmul⟩
  have hre : (m : ℝ) = -(n : ℝ) := by
    have := congrArg Complex.re hmul
    simpa using this
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  linarith

/-- Positive witness for `IsNatProportional`: `(2, 3)` is naturally proportional. -/
theorem isNatProportional_two_three : IsNatProportional 2 3 :=
  ⟨2, 3, 1, by simp⟩

/-- Positive witness for `IsProportionalVec`: `(2, 4)` is proportional to `(1, 2)`. -/
theorem isProportionalVec_two_four : IsProportionalVec (2, 4) (1, 2) :=
  ⟨2, by norm_num⟩

/-- Negative witness for `IsProportionalVec`: `(1, 0)` is not proportional to `(0, 1)`. -/
theorem not_isProportionalVec_one_zero_zero_one : ¬ IsProportionalVec (1, 0) (0, 1) := by
  rw [isProportionalVec_iff_mul_eq (by simp)]
  norm_num

/-- Negative witness for `IsNonnegComplex`: the constant `-1` function is not nonnegative. -/
theorem not_isNonnegComplex_const_neg_one : ¬ IsNonnegComplex (fun _ ↦ (-1 : ℂ)) := by
  intro h
  have := (h 0).1
  norm_num at this

/-- Positive witness for `TilesReal`: `boxConv 1 1` tiles `ℝ` with `AddSubgroup.zmultiples (1 : ℝ)`
at level `1`. -/
theorem tilesReal_boxConv_one :
    TilesReal (boxConv 1 1) (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) 1 := by
  rw [← tilesProgReal_iff_tilesReal_zmultiples one_ne_zero]
  simpa using tilesProgReal_boxConv_left zero_lt_one zero_lt_one

/-- Negative witness for `TilesReal`: the indicator of `(0, 1)` does not tile `ℝ` with
`AddSubgroup.zmultiples (2 : ℝ)` at level `1`. -/
theorem not_tilesReal_indicator_Ioo_one_two :
    ¬ TilesReal ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)))
        (AddSubgroup.zmultiples (2 : ℝ) : Set ℝ) 1 := by
  rw [← tilesProgReal_iff_tilesReal_zmultiples (by norm_num : (2 : ℝ) ≠ 0)]
  exact not_tilesProgReal_indicator_Ioo_one_two

/-- Positive witness for `TilesInt`: the Kronecker delta at `0` tiles `ℤ` with
`AddSubgroup.zmultiples (1 : ℤ)` at level `1`. -/
theorem tilesInt_single_zero :
    TilesInt (fun t : ℤ ↦ if t = 0 then (1 : ℂ) else 0)
      (AddSubgroup.zmultiples (1 : ℤ) : Set ℤ) 1 :=
  ((simultaneousIntTile_iff_tilesInt Nat.one_pos Nat.one_pos).mp simultaneousIntTile_single_zero).1

/-- Negative witness for `TilesInt`: the zero function on `ℤ` does not tile `ℤ` with
`AddSubgroup.zmultiples (1 : ℤ)` at level `1`. -/
theorem not_tilesInt_zero_one :
    ¬ TilesInt 0 (AddSubgroup.zmultiples (1 : ℤ) : Set ℤ) 1 := fun h ↦
  not_simultaneousIntTile_zero_one
    ((simultaneousIntTile_iff_tilesInt Nat.one_pos Nat.one_pos).mpr ⟨h, h⟩)

end Witnesses

end Papers.arxiv_2211_16058
end
