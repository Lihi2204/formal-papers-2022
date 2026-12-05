module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2206_00986.ConvexJoin
public import Papers.arxiv_2206_00986.Differentiable
public import Papers.arxiv_2206_00986.Subalgebras
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2206_00986.BanachAlgebra
import Papers.arxiv_2206_00986.VariationFactor

/-!
# Inverse Closedness and Topological Admissibility of `AC(σ)`

Spectral-theoretic properties of the Banach algebra $AC(\sigma)$ on compact planar sets
(`arXiv:2206.00986v1`, Section 5): topological-support characterization of the resolvent quotient
$f_\xi$, inverse closedness of $AC(\sigma)$ via bivariate polynomial approximation and explicit
curve-variation bounds, closure under quotients and isolated-point resolvents, normality via
smooth partitions of unity, resolvent-quotient stability and norm continuity on
$\mathbb{C} \setminus \mathrm{supp}(f)$, and Colojoară--Foiaş topological admissibility of
$AC(\sigma)$.

## Main declarations

* `resolventQuotient_eq_ite_mem_tsupport`, `resolventQuotient_of_mem_tsupport`,
  `resolventQuotient_of_notMem_tsupport`:
  characterization of $f_\xi(z)$ by membership of $z$ in $\mathrm{supp}(f)$ when
  $\xi \notin \mathrm{supp}(f)$.
* `MemCkExt.inv`, `MemPlanarAC.inv_of_nonempty`, `MemPlanarAC.inv`, `inv_mem_planarAC`,
  `isUnit_planarAC_iff`, `isInverseClosedSubalgebra_planarAC`:
  inverse closedness of $C^k(\sigma)$ and $AC(\sigma)$ for compact $\sigma \subseteq \mathbb{C}$.
* `MemPlanarAC.div`, `div_mem_planarAC`, `isOpen_singleton_iff_nhdsWithin_compl_eq_bot`,
  `charSingleton_mem_planarAC_of_isOpen_singleton`, `isolatedResolvent`,
  `isolatedResolvent_memPlanarAC`, `isolatedResolvent_memPlanarAC_of_nhdsWithin_eq_bot`:
  quotient closure of $AC(\sigma)$ and membership of the punctured resolvent at isolated points of
  $\sigma$.
* `isNormalSubalgebra_planarAC`, `resolventQuotient_memPlanarAC`,
  `isAdmissibleSubalgebra_planarAC`, `planarACResolvent`, `continuousOn_planarACResolvent`,
  `tendsto_zero_of_cauchySeq_of_pointwise_zero`, `isTopologicallyAdmissible_planarAC`,
  `isTopologicallyAdmissible_and_isInverseClosed_planarAC`,
  `isTopologicallyAdmissible_and_isInverseClosed_planarAC_of_isCompact`,
  `isTopologicallyAdmissible_and_isInverseClosed_planarAC_unitSquare`:
  normality, admissibility, resolvent continuity, and topological admissibility of $AC(\sigma)$.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`, Section 5):
  * Topological-support remark for $f_\xi$: `resolventQuotient_eq_ite_mem_tsupport`.
  * `inv-closed` ($AC(\sigma)$ is inverse closed): `MemPlanarAC.inv_of_nonempty`,
    `MemPlanarAC.inv`, `inv_mem_planarAC`, `isUnit_planarAC_iff`,
    `isInverseClosedSubalgebra_planarAC`.
  * Quotient corollary: `MemPlanarAC.div`, `div_mem_planarAC`.
  * Isolated-point resolvent corollary: `isOpen_singleton_iff_nhdsWithin_compl_eq_bot`,
    `charSingleton_mem_planarAC_of_isOpen_singleton`, `isolatedResolvent`,
    `isolatedResolvent_memPlanarAC`.
  * Topological admissibility and inverse closedness of $AC(\sigma)$ (including
    ): `isNormalSubalgebra_planarAC`, `resolventQuotient_memPlanarAC`,
    `isAdmissibleSubalgebra_planarAC`, `planarACResolvent`, `continuousOn_planarACResolvent`,
    `tendsto_zero_of_cauchySeq_of_pointwise_zero`, `isTopologicallyAdmissible_planarAC`,
    `isTopologicallyAdmissible_and_isInverseClosed_planarAC`,
    `isTopologicallyAdmissible_and_isInverseClosed_planarAC_of_isCompact`,
    `isTopologicallyAdmissible_and_isInverseClosed_planarAC_unitSquare`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Support characterization of the resolvent quotient -/

/-- Outside the topological support of `f`, `resolventQuotient f ξ` vanishes identically. -/
theorem resolventQuotient_of_notMem_tsupport {Ω : Set ℂ} (f : Ω → ℂ) (ξ : ℂ) {z : Ω}
    (hz : z ∉ tsupport f) : resolventQuotient f ξ z = 0 := by
  have hfz : f z = 0 := Function.notMem_support.mp fun h ↦ hz (subset_tsupport f h)
  rcases eq_or_ne (z : ℂ) ξ with hzeq | hzne
  · exact resolventQuotient_of_eq f hzeq
  · rw [resolventQuotient_of_ne f hzne, hfz, zero_div]

/-- When `ξ ∉ Subtype.val '' tsupport f`, at every `z ∈ tsupport f` we have `(z : ℂ) ≠ ξ` and
`resolventQuotient f ξ z = f z / (ξ - z)`. -/
theorem resolventQuotient_of_mem_tsupport {Ω : Set ℂ} (f : Ω → ℂ) {ξ : ℂ}
    (hξ : ξ ∉ Subtype.val '' tsupport f) {z : Ω} (hz : z ∈ tsupport f) :
    resolventQuotient f ξ z = f z / (ξ - (z : ℂ)) :=
  resolventQuotient_of_ne f fun hzeq ↦ hξ ⟨z, hz, hzeq⟩

/-- Support characterization of `resolventQuotient`: for `ξ ∉ Subtype.val '' tsupport f`,
`resolventQuotient f ξ z` equals `f z / (ξ - z)` on `tsupport f` and `0` outside `tsupport f`. -/
theorem resolventQuotient_eq_ite_mem_tsupport {Ω : Set ℂ} (f : Ω → ℂ) {ξ : ℂ}
    (hξ : ξ ∉ Subtype.val '' tsupport f) (z : Ω) [Decidable (z ∈ tsupport f)] :
    resolventQuotient f ξ z = if z ∈ tsupport f then f z / (ξ - (z : ℂ)) else 0 := by
  split_ifs with hz
  · exact resolventQuotient_of_mem_tsupport f hξ hz
  · exact resolventQuotient_of_notMem_tsupport f ξ hz

/-! ### Inverse closedness of `C^k(σ)` and `AC(σ)` -/

/-- If `f ∈ C^k(σ)` vanishes nowhere on `σ`, then its pointwise reciprocal `z ↦ (f z)⁻¹` belongs
to `C^k(σ)`. -/
theorem MemCkExt.inv {k : ℕ∞} {σ : Set ℂ} {f : σ → ℂ} (hf : MemCkExt k f)
    (hne : ∀ z : σ, f z ≠ 0) : MemCkExt k (fun z : σ ↦ (f z)⁻¹) := by
  obtain ⟨U, g, hU, hσU, hg, hfg⟩ := memCkExt_iff.mp hf
  let U' : Set ℂ := U ∩ g ⁻¹' ({0} : Set ℂ)ᶜ
  have hU' : IsOpen U' := hg.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hσU' : σ ⊆ U' := fun w hw ↦
    ⟨hσU hw, by simpa [Set.mem_preimage, hfg ⟨w, hw⟩] using hne ⟨w, hw⟩⟩
  have hinv : ContDiffOn ℝ k (fun w : ℂ ↦ (g w)⁻¹) U' :=
    (hg.mono Set.inter_subset_left).inv fun _ hw ↦ hw.2
  exact memCkExt_iff.mpr ⟨U', fun w ↦ (g w)⁻¹, hU', hσU', hinv, fun z ↦ by simp [hfg z]⟩

private lemma coe_nnnorm_eq_ofReal_norm (w : ℂ) : (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖w‖ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)]; rfl

private lemma inv_sub_inv_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ - b⁻¹ = -(a - b) / (a * b) := by
  field_simp; ring

private lemma inv_diff_pair_eq {pu pv fu fv : ℂ}
    (hpu : pu ≠ 0) (hpv : pv ≠ 0) (hfu : fu ≠ 0) (hfv : fv ≠ 0) :
    (pv⁻¹ - fv⁻¹) - (pu⁻¹ - fu⁻¹) =
      -(pu * fu * (pv - fv) - pv * fv * (pu - fu)) / (pv * fv * (pu * fu)) := by
  field_simp; ring

/-- Exact three-term algebraic decomposition used to estimate the curve variation of
`p⁻¹ - f⁻¹`. -/
private lemma inv_diff_num_identity (pu pv fu fv : ℂ) :
    pu * fu * (pv - fv) - pv * fv * (pu - fu) =
      fu * (pu - pv) * (pv - fv) +
        pv * (fu - fv) * (pu - fu) +
        pv * fu * (pv - fv - pu + fu) := by
  ring

private lemma memPlanarBV_inv_of_norm_ge {σ : Set ℂ} (f : PlanarBV σ) {δ : ℝ} (hδ : 0 < δ)
    (hfδ : ∀ z : σ, δ ≤ ‖f z‖) : MemPlanarBV (fun z : σ ↦ (f z)⁻¹) := by
  rw [memPlanarBV_iff_lt_top]
  have hne : ∀ z : σ, f z ≠ 0 := fun z hz ↦ by linarith [hfδ z, norm_eq_zero.mpr hz]
  refine ⟨?_, ?_⟩
  · have hsup : eSupNorm (fun z : σ ↦ (f z)⁻¹) ≤ ENNReal.ofReal δ⁻¹ :=
      eSupNorm_le_iff.mpr fun z ↦ by
        rw [coe_nnnorm_eq_ofReal_norm, norm_inv]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ (hfδ z))
    exact hsup.trans_lt ENNReal.ofReal_lt_top
  · have hvar : ePlanarVar (fun z : σ ↦ (f z)⁻¹) ≤ ENNReal.ofReal (f.variation / δ ^ 2) := by
      refine ePlanarVar_le_iff.mpr fun S hS ↦ ENNReal.ofReal_le_ofReal ?_
      have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
      have hcvar : cvar (fun z : σ ↦ (f z)⁻¹) S ≤ cvar f S / δ ^ 2 := by
        rw [cvar_def, cvar_def, Finset.sum_div]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        set u := S[j.val]
        set v := S[j.val + 1]
        rw [inv_sub_inv_eq (hne v) (hne u), norm_div, norm_neg, norm_mul]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ)
          (by rw [sq]; exact mul_le_mul (hfδ v) (hfδ u) hδ.le (norm_nonneg _))
      calc cvar (fun z : σ ↦ (f z)⁻¹) S / (vf (S.map Subtype.val) : ℝ)
          ≤ (cvar f S / δ ^ 2) / (vf (S.map Subtype.val) : ℝ) :=
            div_le_div_of_nonneg_right hcvar hvf
        _ = (cvar f S / (vf (S.map Subtype.val) : ℝ)) / δ ^ 2 := div_right_comm _ _ _
        _ ≤ f.variation / δ ^ 2 :=
            div_le_div_of_nonneg_right (f.cvar_div_vf_le_variation hS) (sq_pos_of_pos hδ).le
    exact hvar.trans_lt ENNReal.ofReal_lt_top

private lemma supNorm_inv_sub_inv_le {σ : Set ℂ} (p f pInv fInv : PlanarBV σ) {δ : ℝ}
    (hδ : 0 < δ) (hfδ : ∀ z : σ, δ ≤ ‖f z‖) (hpδ : ∀ z : σ, δ / 2 ≤ ‖p z‖)
    (hpInv : ∀ z : σ, pInv z = (p z)⁻¹) (hfInv : ∀ z : σ, fInv z = (f z)⁻¹) :
    (pInv - fInv).supNorm ≤ 2 / δ ^ 2 * (p - f).supNorm := by
  have hM : 0 ≤ 2 / δ ^ 2 * (p - f).supNorm :=
    mul_nonneg (by positivity) (p - f).supNorm_nonneg
  refine (PlanarBV.supNorm_le_iff hM).mpr fun z ↦ ?_
  have hfz : f z ≠ 0 := fun h ↦ by linarith [hfδ z, norm_eq_zero.mpr h]
  have hpz : p z ≠ 0 := fun h ↦ by linarith [hpδ z, norm_eq_zero.mpr h]
  rw [PlanarBV.sub_apply, hpInv z, hfInv z, inv_sub_inv_eq hpz hfz, norm_div, norm_neg, norm_mul]
  have hden : δ ^ 2 / 2 ≤ ‖p z‖ * ‖f z‖ := by
    have hmul := mul_le_mul (hpδ z) (hfδ z) hδ.le (norm_nonneg (p z))
    linarith [show (δ / 2) * δ = δ ^ 2 / 2 by ring]
  calc ‖p z - f z‖ / (‖p z‖ * ‖f z‖)
      ≤ ‖(p - f) z‖ / (δ ^ 2 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
    _ = 2 / δ ^ 2 * ‖(p - f) z‖ := by ring
    _ ≤ 2 / δ ^ 2 * (p - f).supNorm :=
        mul_le_mul_of_nonneg_left ((p - f).norm_apply_le_supNorm z) (by positivity)

private lemma variation_inv_sub_inv_le {σ : Set ℂ} (p f pInv fInv : PlanarBV σ) {δ : ℝ}
    (hδ : 0 < δ) (hfδ : ∀ z : σ, δ ≤ ‖f z‖) (hpδ : ∀ z : σ, δ / 2 ≤ ‖p z‖)
    (hpInv : ∀ z : σ, pInv z = (p z)⁻¹) (hfInv : ∀ z : σ, fInv z = (f z)⁻¹) :
    (pInv - fInv).variation ≤
      4 / δ ^ 4 * (f.supNorm * (p - f).supNorm * p.variation +
        p.supNorm * (p - f).supNorm * f.variation +
        p.supNorm * f.supNorm * (p - f).variation) := by
  set B : ℝ := 4 / δ ^ 4 * (f.supNorm * (p - f).supNorm * p.variation +
    p.supNorm * (p - f).supNorm * f.variation +
    p.supNorm * f.supNorm * (p - f).variation)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity [f.supNorm_nonneg, p.supNorm_nonneg, (p - f).supNorm_nonneg,
      f.variation_nonneg, p.variation_nonneg, (p - f).variation_nonneg]
  refine (PlanarBV.variation_le_iff hB).mpr fun S hS ↦ ?_
  have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
  have hcvar : cvar (pInv - fInv) S ≤
      4 / δ ^ 4 * (f.supNorm * (p - f).supNorm * cvar p S +
        p.supNorm * (p - f).supNorm * cvar f S +
        p.supNorm * f.supNorm * cvar (p - f) S) := by
    have hsum : ∑ j : Fin (S.length - 1), ‖(pInv - fInv) S[j.val + 1] - (pInv - fInv) S[j.val]‖ ≤
        ∑ j : Fin (S.length - 1), 4 / δ ^ 4 *
          (f.supNorm * (p - f).supNorm * ‖p S[j.val + 1] - p S[j.val]‖ +
            p.supNorm * (p - f).supNorm * ‖f S[j.val + 1] - f S[j.val]‖ +
            p.supNorm * f.supNorm * ‖(p - f) S[j.val + 1] - (p - f) S[j.val]‖) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      set u := S[j.val]
      set v := S[j.val + 1]
      have hfu : f u ≠ 0 := fun h ↦ by linarith [hfδ u, norm_eq_zero.mpr h]
      have hfv : f v ≠ 0 := fun h ↦ by linarith [hfδ v, norm_eq_zero.mpr h]
      have hpu : p u ≠ 0 := fun h ↦ by linarith [hpδ u, norm_eq_zero.mpr h]
      have hpv : p v ≠ 0 := fun h ↦ by linarith [hpδ v, norm_eq_zero.mpr h]
      have hstep : (pInv - fInv) v - (pInv - fInv) u =
          -(p u * f u * (p v - f v) - p v * f v * (p u - f u)) /
            (p v * f v * (p u * f u)) := by
        rw [PlanarBV.sub_apply, PlanarBV.sub_apply, hpInv v, hfInv v, hpInv u, hfInv u]
        exact inv_diff_pair_eq hpu hpv hfu hfv
      have hden_v : δ ^ 2 / 2 ≤ ‖p v * f v‖ := by
        rw [norm_mul]
        have hm := mul_le_mul (hpδ v) (hfδ v) hδ.le (norm_nonneg (p v))
        linarith [show (δ / 2) * δ = δ ^ 2 / 2 by ring]
      have hden_u : δ ^ 2 / 2 ≤ ‖p u * f u‖ := by
        rw [norm_mul]
        have hm := mul_le_mul (hpδ u) (hfδ u) hδ.le (norm_nonneg (p u))
        linarith [show (δ / 2) * δ = δ ^ 2 / 2 by ring]
      have hden : δ ^ 4 / 4 ≤ ‖p v * f v * (p u * f u)‖ := by
        rw [norm_mul]
        have hm := mul_le_mul hden_v hden_u (by positivity) (norm_nonneg _)
        linarith [show (δ ^ 2 / 2) * (δ ^ 2 / 2) = δ ^ 4 / 4 by ring]
      have hnum : ‖p u * f u * (p v - f v) - p v * f v * (p u - f u)‖ ≤
          f.supNorm * (p - f).supNorm * ‖p v - p u‖ +
            p.supNorm * (p - f).supNorm * ‖f v - f u‖ +
            p.supNorm * f.supNorm * ‖(p - f) v - (p - f) u‖ := by
        let t₁ : ℂ := f u * (p u - p v) * (p v - f v)
        let t₂ : ℂ := p v * (f u - f v) * (p u - f u)
        let t₃ : ℂ := p v * f u * (p v - f v - p u + f u)
        have htri : ‖t₁ + t₂ + t₃‖ ≤ ‖t₁‖ + ‖t₂‖ + ‖t₃‖ :=
          (norm_add_le (t₁ + t₂) t₃).trans (add_le_add (norm_add_le t₁ t₂) le_rfl)
        have h1 : ‖t₁‖ ≤ f.supNorm * (p - f).supNorm * ‖p v - p u‖ := by
          dsimp [t₁]
          rw [norm_mul, norm_mul, norm_sub_rev (p u) (p v),
            show ‖f u‖ * ‖p v - p u‖ * ‖p v - f v‖ = ‖f u‖ * ‖(p - f) v‖ * ‖p v - p u‖ by
              rw [PlanarBV.sub_apply]; ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (f.norm_apply_le_supNorm u) ((p - f).norm_apply_le_supNorm v)
              (norm_nonneg _) f.supNorm_nonneg) (norm_nonneg _)
        have h2 : ‖t₂‖ ≤ p.supNorm * (p - f).supNorm * ‖f v - f u‖ := by
          dsimp [t₂]
          rw [norm_mul, norm_mul, norm_sub_rev (f u) (f v),
            show ‖p v‖ * ‖f v - f u‖ * ‖p u - f u‖ = ‖p v‖ * ‖(p - f) u‖ * ‖f v - f u‖ by
              rw [PlanarBV.sub_apply]; ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (p.norm_apply_le_supNorm v) ((p - f).norm_apply_le_supNorm u)
              (norm_nonneg _) p.supNorm_nonneg) (norm_nonneg _)
        have h3 : ‖t₃‖ ≤ p.supNorm * f.supNorm * ‖(p - f) v - (p - f) u‖ := by
          dsimp [t₃]
          have hsub : p v - f v - p u + f u = (p - f) v - (p - f) u := by
            simp only [PlanarBV.sub_apply]; ring
          rw [hsub, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (p.norm_apply_le_supNorm v) (f.norm_apply_le_supNorm u)
              (norm_nonneg _) p.supNorm_nonneg) (norm_nonneg _)
        rw [inv_diff_num_identity]
        linarith
      rw [hstep, norm_div, norm_neg]
      calc ‖p u * f u * (p v - f v) - p v * f v * (p u - f u)‖ / ‖p v * f v * (p u * f u)‖
          ≤ ‖p u * f u * (p v - f v) - p v * f v * (p u - f u)‖ / (δ ^ 4 / 4) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
        _ = 4 / δ ^ 4 * ‖p u * f u * (p v - f v) - p v * f v * (p u - f u)‖ := by ring
        _ ≤ 4 / δ ^ 4 * (f.supNorm * (p - f).supNorm * ‖p v - p u‖ +
              p.supNorm * (p - f).supNorm * ‖f v - f u‖ +
              p.supNorm * f.supNorm * ‖(p - f) v - (p - f) u‖) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
    rw [cvar_def]
    refine hsum.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, cvar_def, cvar_def, cvar_def]
  calc cvar (pInv - fInv) S / (vf (S.map Subtype.val) : ℝ)
      ≤ (4 / δ ^ 4 * (f.supNorm * (p - f).supNorm * cvar p S +
          p.supNorm * (p - f).supNorm * cvar f S +
          p.supNorm * f.supNorm * cvar (p - f) S)) / (vf (S.map Subtype.val) : ℝ) :=
        div_le_div_of_nonneg_right hcvar hvf
    _ = 4 / δ ^ 4 * (f.supNorm * (p - f).supNorm * (cvar p S / (vf (S.map Subtype.val) : ℝ)) +
          p.supNorm * (p - f).supNorm * (cvar f S / (vf (S.map Subtype.val) : ℝ)) +
          p.supNorm * f.supNorm * (cvar (p - f) S / (vf (S.map Subtype.val) : ℝ))) := by ring
    _ ≤ B := by
        dsimp [B]
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_)
          (show (0 : ℝ) ≤ 4 / δ ^ 4 by positivity)
        · exact mul_le_mul_of_nonneg_left (p.cvar_div_vf_le_variation hS)
            (mul_nonneg f.supNorm_nonneg (p - f).supNorm_nonneg)
        · exact mul_le_mul_of_nonneg_left (f.cvar_div_vf_le_variation hS)
            (mul_nonneg p.supNorm_nonneg (p - f).supNorm_nonneg)
        · exact mul_le_mul_of_nonneg_left ((p - f).cvar_div_vf_le_variation hS)
            (mul_nonneg p.supNorm_nonneg f.supNorm_nonneg)

/-- On any nonempty compact planar set `σ`, if `f ∈ AC(σ)` vanishes nowhere on `σ`, then its
pointwise reciprocal `z ↦ (f z)⁻¹` belongs to `AC(σ)`. -/
theorem MemPlanarAC.inv_of_nonempty {σ : Set ℂ} (hσ_ne : σ.Nonempty) (hσ : IsCompact σ)
    {f : σ → ℂ} (hf : MemPlanarAC hσ.isBounded f) (hne : ∀ z : σ, f z ≠ 0) :
    MemPlanarAC hσ.isBounded (fun z : σ ↦ (f z)⁻¹) := by
  classical
  obtain ⟨hbv, hfAC⟩ := memPlanarAC_iff.mp hf
  let F : PlanarBV σ := ⟨f, hbv⟩
  have hcont : Continuous (F : σ → ℂ) := PlanarBV.continuous_of_mem_planarAC hfAC
  have hcomp_univ : IsCompact (Set.univ : Set σ) := isCompact_iff_isCompact_univ.mp hσ
  have hne_univ : (Set.univ : Set σ).Nonempty :=
    let ⟨x, hx⟩ := hσ_ne; ⟨⟨x, hx⟩, Set.mem_univ _⟩
  obtain ⟨z₀, _, hz₀_min⟩ :=
    hcomp_univ.exists_isMinOn hne_univ (continuous_norm.comp hcont).continuousOn
  set δ : ℝ := ‖F z₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hne z₀)
  have hfδ : ∀ z : σ, δ ≤ ‖F z‖ := fun z ↦ hz₀_min (Set.mem_univ z)
  let fInv : PlanarBV σ := ⟨fun z ↦ (F z)⁻¹, memPlanarBV_inv_of_norm_ge F hδ hfδ⟩
  suffices hfInv_AC : fInv ∈ planarAC σ hσ.isBounded from memPlanarAC_iff.mpr ⟨fInv.2, hfInv_AC⟩
  obtain ⟨p, hp_mem, hp_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (hfAC : F ∈ closure (polySubalgebra σ hσ.isBounded : Set _))
  have hnorm_tendsto : Tendsto (fun n ↦ ‖p n - F‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hp_tendsto
  have hsup_tendsto : Tendsto (fun n ↦ (p n - F).supNorm) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (p n - F).supNorm_nonneg)
      (fun n ↦ by rw [PlanarBV.norm_def]; linarith [(p n - F).variation_nonneg])
      hnorm_tendsto
  have hvar_tendsto : Tendsto (fun n ↦ (p n - F).variation) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (p n - F).variation_nonneg)
      (fun n ↦ by rw [PlanarBV.norm_def]; linarith [(p n - F).supNorm_nonneg])
      hnorm_tendsto
  have hev_close : ∀ᶠ n in atTop, ‖p n - F‖ < min (δ / 2) 1 :=
    hnorm_tendsto.eventually (gt_mem_nhds (by positivity))
  let q : ℕ → PlanarBV σ := fun n ↦
    if h : ∀ z : σ, δ / 2 ≤ ‖p n z‖ then
      ⟨fun z ↦ (p n z)⁻¹, memPlanarBV_inv_of_norm_ge (p n) (half_pos hδ) h⟩
    else 0
  have hq_of_le : ∀ n (hn : ∀ z : σ, δ / 2 ≤ ‖p n z‖),
      q n = ⟨fun z ↦ (p n z)⁻¹, memPlanarBV_inv_of_norm_ge (p n) (half_pos hδ) hn⟩ := by
    intro n hn; simp [q, hn]
  have hev_pδ : ∀ᶠ n in atTop, ∀ z : σ, δ / 2 ≤ ‖p n z‖ := by
    filter_upwards [hev_close] with n hn z
    have hlt : ‖(p n - F) z‖ < δ / 2 :=
      ((p n - F).norm_apply_le_supNorm z).trans_lt
        ((by rw [PlanarBV.norm_def]; linarith [(p n - F).variation_nonneg] :
          (p n - F).supNorm ≤ ‖p n - F‖).trans_lt (lt_of_lt_of_le hn (min_le_left _ _)))
    have htri : ‖F z‖ ≤ ‖p n z‖ + ‖F z - p n z‖ := norm_le_insert' (F z) (p n z)
    rw [norm_sub_rev] at htri
    linarith [hfδ z, show ‖p n z - F z‖ = ‖(p n - F) z‖ from rfl]
  have hev_qAC : ∀ᶠ n in atTop, q n ∈ planarAC σ hσ.isBounded := by
    filter_upwards [hev_pδ] with n hn
    rw [hq_of_le n hn]
    have hp_ne : ∀ z : σ, p n z ≠ 0 := fun z hz ↦ by linarith [hn z, norm_eq_zero.mpr hz]
    exact PlanarBV.mem_planarAC_of_memCkExt_top hσ
      ((memCkExt_of_mem_polySubalgebra (hp_mem n)).inv hp_ne)
  let M : ℝ := ‖F‖ + 1
  have hq_tendsto : Tendsto q atTop (𝓝 fInv) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let ub : ℕ → ℝ := fun n ↦
      2 / δ ^ 2 * (p n - F).supNorm +
        4 / δ ^ 4 * (F.supNorm * (p n - F).supNorm * M +
          M * (p n - F).supNorm * F.variation +
          M * F.supNorm * (p n - F).variation)
    have hub_zero : Tendsto ub atTop (𝓝 0) := by
      have ht0 : Tendsto (fun n ↦ 2 / δ ^ 2 * (p n - F).supNorm) atTop (𝓝 0) := by
        simpa using hsup_tendsto.const_mul (2 / δ ^ 2)
      have ht1 : Tendsto (fun n ↦ F.supNorm * (p n - F).supNorm * M) atTop (𝓝 0) := by
        simpa using (hsup_tendsto.const_mul F.supNorm).mul_const M
      have ht2 : Tendsto (fun n ↦ M * (p n - F).supNorm * F.variation) atTop (𝓝 0) := by
        simpa using (hsup_tendsto.const_mul M).mul_const F.variation
      have ht3 : Tendsto (fun n ↦ M * F.supNorm * (p n - F).variation) atTop (𝓝 0) := by
        simpa using hvar_tendsto.const_mul (M * F.supNorm)
      simpa [ub] using ht0.add (((ht1.add ht2).add ht3).const_mul (4 / δ ^ 4))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_zero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev_close, hev_pδ] with n hn_close hn_pδ
    have hp_norm : ‖p n‖ ≤ M := by
      have htri : ‖p n‖ ≤ ‖p n - F‖ + ‖F‖ := by simpa using norm_add_le (p n - F) F
      linarith [lt_of_lt_of_le hn_close (min_le_right _ _)]
    have hp_sup : (p n).supNorm ≤ M := by
      rw [PlanarBV.norm_def] at hp_norm; linarith [(p n).variation_nonneg]
    have hp_var : (p n).variation ≤ M := by
      rw [PlanarBV.norm_def] at hp_norm; linarith [(p n).supNorm_nonneg]
    have hq_app : ∀ z : σ, q n z = (p n z)⁻¹ := fun z ↦ by rw [hq_of_le n hn_pδ]; rfl
    have hs := supNorm_inv_sub_inv_le (p n) F (q n) fInv hδ hfδ hn_pδ hq_app (fun _ ↦ rfl)
    have hv := variation_inv_sub_inv_le (p n) F (q n) fInv hδ hfδ hn_pδ hq_app (fun _ ↦ rfl)
    rw [PlanarBV.norm_def]
    refine (add_le_add hs hv).trans ?_
    dsimp [ub]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_)
      (show (0 : ℝ) ≤ 4 / δ ^ 4 by positivity))
    · exact mul_le_mul_of_nonneg_left hp_var
        (mul_nonneg F.supNorm_nonneg (p n - F).supNorm_nonneg)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp_sup (p n - F).supNorm_nonneg) F.variation_nonneg
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp_sup F.supNorm_nonneg) (p n - F).variation_nonneg
  exact (isClosed_planarAC σ hσ.isBounded).mem_of_tendsto hq_tendsto hev_qAC

/-- On any compact planar set `σ`, if `f ∈ AC(σ)` vanishes nowhere on `σ`, then its pointwise
reciprocal `z ↦ (f z)⁻¹` belongs to `AC(σ)`. -/
theorem MemPlanarAC.inv {σ : Set ℂ} (hσ : IsCompact σ) {f : σ → ℂ}
    (hf : MemPlanarAC hσ.isBounded f) (hne : ∀ z : σ, f z ≠ 0) :
    MemPlanarAC hσ.isBounded (fun z : σ ↦ (f z)⁻¹) := by
  rcases σ.eq_empty_or_nonempty with rfl | hσ_ne
  · have heq : (fun z : (∅ : Set ℂ) ↦ (f z)⁻¹) = fun _ ↦ 0 := funext fun z ↦ isEmptyElim z
    exact heq ▸ memPlanarAC_const hσ.isBounded 0
  · exact hf.inv_of_nonempty hσ_ne hσ hne

/-- Bundled inverse closedness of `planarAC σ hσ.isBounded`: if `f ∈ planarAC σ hσ.isBounded`
vanishes nowhere on compact `σ`, then there exists `g ∈ planarAC σ hσ.isBounded` with
`g z = (f z)⁻¹` for all `z ∈ σ`. -/
theorem inv_mem_planarAC {σ : Set ℂ} (hσ : IsCompact σ) {f : PlanarBV σ}
    (hf : f ∈ planarAC σ hσ.isBounded) (hne : ∀ z : σ, f z ≠ 0) :
    ∃ g ∈ planarAC σ hσ.isBounded, ∀ z : σ, g z = (f z)⁻¹ := by
  obtain ⟨hbv, hgAC⟩ := memPlanarAC_iff.mp
    (MemPlanarAC.inv hσ (PlanarBV.memPlanarAC_iff.mpr hf) hne)
  exact ⟨⟨fun z ↦ (f z)⁻¹, hbv⟩, hgAC, fun _ ↦ rfl⟩

/-- An element of `planarAC σ hσ.isBounded` on compact `σ` is a unit if and only if it vanishes
nowhere on `σ`. -/
theorem isUnit_planarAC_iff {σ : Set ℂ} (hσ : IsCompact σ) (f : planarAC σ hσ.isBounded) :
    IsUnit f ↔ ∀ z : σ, f.1 z ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ z hz ↦ ?_, fun hne ↦ ?_⟩
  · have hmul : (u.val * u.inv).1 z = 1 := by rw [u.val_inv]; rfl
    rw [Subalgebra.coe_mul, PlanarBV.mul_apply, hu, hz, zero_mul] at hmul
    exact zero_ne_one hmul
  · obtain ⟨g, hg, hgf⟩ := inv_mem_planarAC hσ f.2 hne
    refine ⟨⟨f, ⟨g, hg⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; apply PlanarBV.ext; intro z
      change f.1 z * g z = 1
      rw [hgf z]
      exact mul_inv_cancel₀ (hne z)
    · apply Subtype.ext; apply PlanarBV.ext; intro z
      change g z * f.1 z = 1
      rw [hgf z]
      exact inv_mul_cancel₀ (hne z)

/-- Characterization of the function-space image of `planarACToContinuousMap σ hσ`. -/
theorem mem_planarACRange_iff {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {g : σ → ℂ} :
    g ∈ ((ContinuousMap.coeFnAlgHom ℂ).comp (planarACToContinuousMap σ hσ)).range ↔
      MemPlanarAC hσ g := by
  rw [AlgHom.mem_range]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hg ↦ ?_⟩
  · have heq : (f.1 : σ → ℂ) = g := funext fun z ↦ congrFun hf z
    exact heq ▸ PlanarBV.memPlanarAC_iff.mpr f.2
  · obtain ⟨hbv, hac⟩ := memPlanarAC_iff.mp hg
    exact ⟨⟨⟨g, hbv⟩, hac⟩, rfl⟩

/-- For any compact planar set `σ`, `AC(σ)` (viewed as a subalgebra of `σ → ℂ` via
`planarACToContinuousMap`) is inverse closed. -/
theorem isInverseClosedSubalgebra_planarAC {σ : Set ℂ} (hσ : IsCompact σ) :
    IsInverseClosedSubalgebra
      (((ContinuousMap.coeFnAlgHom ℂ).comp (planarACToContinuousMap σ hσ.isBounded)).range) :=
  fun _ hf hne ↦ mem_planarACRange_iff.mpr ((mem_planarACRange_iff.mp hf).inv hσ hne)

/-! ### Quotient and isolated-point resolvent corollaries -/

/-- Quotient closure of `AC(σ)`: if `f, g ∈ AC(σ)` on compact `σ` and `g` vanishes nowhere on `σ`,
then `f / g ∈ AC(σ)`. -/
theorem MemPlanarAC.div {σ : Set ℂ} (hσ : IsCompact σ) {f g : σ → ℂ}
    (hf : MemPlanarAC hσ.isBounded f) (hg : MemPlanarAC hσ.isBounded g)
    (hne : ∀ z : σ, g z ≠ 0) : MemPlanarAC hσ.isBounded (f / g) := by
  have heq : f / g = f * fun z ↦ (g z)⁻¹ := funext fun z ↦ div_eq_mul_inv (f z) (g z)
  rw [heq]
  exact hf.mul (hg.inv hσ hne)

/-- Bundled quotient corollary for `planarAC σ hσ.isBounded`. -/
theorem div_mem_planarAC {σ : Set ℂ} (hσ : IsCompact σ) {f g : PlanarBV σ}
    (hf : f ∈ planarAC σ hσ.isBounded) (hg : g ∈ planarAC σ hσ.isBounded)
    (hne : ∀ z : σ, g z ≠ 0) :
    ∃ q ∈ planarAC σ hσ.isBounded, ∀ z : σ, q z = f z / g z := by
  obtain ⟨hbv, hq⟩ := memPlanarAC_iff.mp
    ((PlanarBV.memPlanarAC_iff.mpr hf).div hσ (PlanarBV.memPlanarAC_iff.mpr hg) hne)
  exact ⟨⟨⇑f / ⇑g, hbv⟩, hq, fun _ ↦ rfl⟩

/-- A point `lam : σ` is isolated in the subspace topology on `σ` if and only if its punctured
ambient neighbourhood filter `𝓝[σ \ {lam}] lam` is trivial. -/
theorem isOpen_singleton_iff_nhdsWithin_compl_eq_bot {σ : Set ℂ} (lam : σ) :
    IsOpen ({lam} : Set σ) ↔ 𝓝[σ \ {(lam : ℂ)}] (lam : ℂ) = ⊥ := by
  rw [isOpen_induced_iff, ← empty_mem_iff_bot, mem_nhdsWithin]
  refine ⟨fun ⟨U, hU, hpre⟩ ↦ ⟨U, hU, ?_, ?_⟩, fun ⟨U, hU, hlamU, hdisj⟩ ↦ ⟨U, hU, ?_⟩⟩
  · exact show lam ∈ Subtype.val ⁻¹' U from hpre.symm ▸ Set.mem_singleton lam
  · rintro w ⟨hwU, hwσ, hwne⟩
    have hz : (⟨w, hwσ⟩ : σ) ∈ ({lam} : Set σ) := hpre ▸ hwU
    exact hwne (congrArg Subtype.val (Set.mem_singleton_iff.mp hz))
  · ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hzU ↦ by_contra fun hzne ↦ ?_, fun hzeq ↦ hzeq ▸ hlamU⟩
    exact Set.notMem_empty (z : ℂ)
      (hdisj ⟨hzU, z.2, fun hval ↦ hzne (Subtype.ext hval)⟩)

/-- At an isolated point `lam` of a compact planar set `σ`, the singleton indicator
`PlanarBV.charSingleton lam` belongs to `planarAC σ hσ.isBounded`. -/
theorem charSingleton_mem_planarAC_of_isOpen_singleton {σ : Set ℂ} (hσ : IsCompact σ) {lam : σ}
    (hlam : IsOpen ({lam} : Set σ)) : PlanarBV.charSingleton lam ∈ planarAC σ hσ.isBounded := by
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hlam
  have hlamU : {(lam : ℂ)} ⊆ U := by
    rw [Set.singleton_subset_iff]
    exact show lam ∈ Subtype.val ⁻¹' U from hpre.symm ▸ Set.mem_singleton lam
  obtain ⟨χ, hχ_smooth, _, _, hχ_one, hχ_supp⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen isCompact_singleton hU hlamU
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ (χ w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ_smooth
  have heq : (PlanarBV.charSingleton lam : σ → ℂ) = fun z : σ ↦ (χ (z : ℂ) : ℂ) := by
    ext z
    rcases eq_or_ne z lam with rfl | hz
    · rw [PlanarBV.charSingleton_apply_self, hχ_one (z : ℂ) (Set.mem_singleton _),
        Complex.ofReal_one]
    · rw [PlanarBV.charSingleton_apply_of_ne hz]
      have hzU : (z : ℂ) ∉ U := fun hz_in ↦ hz (Set.mem_singleton_iff.mp (hpre ▸ hz_in))
      have hz_zero : χ (z : ℂ) = 0 :=
        Function.notMem_support.mp fun hs ↦ hzU (hχ_supp (subset_tsupport χ hs))
      rw [hz_zero, Complex.ofReal_zero]
  exact PlanarBV.mem_planarAC_of_memCkExt_top hσ (heq ▸ MemCkExt.of_contDiff hF_smooth)

/-- The punctured resolvent `g_λ(z) = (z - λ)⁻¹` (`z ≠ λ`), `g_λ(λ) = 0` on `σ`. -/
def isolatedResolvent {σ : Set ℂ} (lam : σ) (z : σ) : ℂ :=
  if (z : ℂ) = (lam : ℂ) then 0 else ((z : ℂ) - (lam : ℂ))⁻¹

theorem isolatedResolvent_def {σ : Set ℂ} (lam : σ) :
    isolatedResolvent lam = fun z : σ ↦
      if (z : ℂ) = (lam : ℂ) then 0 else ((z : ℂ) - (lam : ℂ))⁻¹ := by rfl

@[simp, grind =]
theorem isolatedResolvent_apply {σ : Set ℂ} (lam z : σ) :
    isolatedResolvent lam z =
      if (z : ℂ) = (lam : ℂ) then 0 else ((z : ℂ) - (lam : ℂ))⁻¹ := by rfl

theorem isolatedResolvent_self {σ : Set ℂ} (lam : σ) : isolatedResolvent lam lam = 0 := by simp

theorem isolatedResolvent_of_ne {σ : Set ℂ} {lam z : σ} (hz : (z : ℂ) ≠ (lam : ℂ)) :
    isolatedResolvent lam z = ((z : ℂ) - (lam : ℂ))⁻¹ := by simp [hz]

/-- If `lam` is an isolated point of a compact planar set `σ`, then the punctured resolvent
`isolatedResolvent lam` belongs to `AC(σ)`. -/
theorem isolatedResolvent_memPlanarAC {σ : Set ℂ} (hσ : IsCompact σ) {lam : σ}
    (hlam : IsOpen ({lam} : Set σ)) : MemPlanarAC hσ.isBounded (isolatedResolvent lam) := by
  let χ : PlanarBV σ := PlanarBV.charSingleton lam
  have hχ : χ ∈ planarAC σ hσ.isBounded := charSingleton_mem_planarAC_of_isOpen_singleton hσ hlam
  let fLam : PlanarBV σ := coordId σ hσ.isBounded - PlanarBV.const (lam : ℂ) + χ
  have hfLam_AC : fLam ∈ planarAC σ hσ.isBounded :=
    (planarAC σ hσ.isBounded).add_mem
      ((planarAC σ hσ.isBounded).sub_mem
        (polySubalgebra_le_planarAC σ hσ.isBounded (coordId_mem_polySubalgebra σ hσ.isBounded))
        ((planarAC σ hσ.isBounded).algebraMap_mem (lam : ℂ)))
      hχ
  have hfLam_ne : ∀ z : σ, fLam z ≠ 0 := fun z ↦ by
    rcases eq_or_ne z lam with rfl | hz
    · simp [fLam, χ]
    · have hval : (z : ℂ) ≠ (lam : ℂ) := fun h ↦ hz (Subtype.ext h)
      simp [fLam, χ, PlanarBV.charSingleton_apply_of_ne hz, sub_ne_zero.mpr hval]
  have hInv : MemPlanarAC hσ.isBounded (fun z : σ ↦ (fLam z)⁻¹) :=
    (PlanarBV.memPlanarAC_iff.mpr hfLam_AC).inv hσ hfLam_ne
  have heq : isolatedResolvent lam = (fun z : σ ↦ (fLam z)⁻¹) - (χ : σ → ℂ) := by
    ext z
    rcases eq_or_ne z lam with rfl | hz
    · simp [fLam, χ]
    · have hval : (z : ℂ) ≠ (lam : ℂ) := fun h ↦ hz (Subtype.ext h)
      simp [fLam, χ, hval, PlanarBV.charSingleton_apply_of_ne hz]
  rw [heq]
  exact hInv.sub (PlanarBV.memPlanarAC_iff.mpr hχ)

/-- Variant of `isolatedResolvent_memPlanarAC` phrased using the punctured ambient neighbourhood
filter `𝓝[σ \ {lam}] lam = ⊥`. -/
theorem isolatedResolvent_memPlanarAC_of_nhdsWithin_eq_bot {σ : Set ℂ} (hσ : IsCompact σ)
    {lam : σ} (hlam : 𝓝[σ \ {(lam : ℂ)}] (lam : ℂ) = ⊥) :
    MemPlanarAC hσ.isBounded (isolatedResolvent lam) :=
  isolatedResolvent_memPlanarAC hσ ((isOpen_singleton_iff_nhdsWithin_compl_eq_bot lam).mpr hlam)

/-! ### Normality, admissibility, and resolvent continuity of `AC(σ)` -/

/-- For any compact planar set `σ`, `AC(σ)` is a normal subalgebra of `σ → ℂ`. -/
theorem isNormalSubalgebra_planarAC {σ : Set ℂ} (hσ : IsCompact σ) :
    IsNormalSubalgebra
      (((ContinuousMap.coeFnAlgHom ℂ).comp (planarACToContinuousMap σ hσ.isBounded)).range) := by
  intro n V hV hcov
  have hlift : ∀ i : Fin n, ∃ W : Set ℂ, IsOpen W ∧ Subtype.val ⁻¹' W = V i :=
    fun i ↦ isOpen_induced_iff.mp (hV i)
  let W : Fin n → Set ℂ := fun i ↦ (hlift i).choose
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦ (hlift i).choose_spec.1
  have hW_pre : ∀ i, Subtype.val ⁻¹' W i = V i := fun i ↦ (hlift i).choose_spec.2
  have hW_cov : σ ⊆ ⋃ i, W i := fun x hx ↦ by
    have hz : (⟨x, hx⟩ : σ) ∈ ⋃ i, V i := hcov.symm ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have hxW : (⟨x, hx⟩ : σ) ∈ Subtype.val ⁻¹' W i := (hW_pre i).symm ▸ hi
    exact Set.mem_iUnion.mpr ⟨i, hxW⟩
  obtain ⟨φ, hφ_smooth, _, hφ_Icc, hφ_supp, ⟨O, _, hσO, hφ_sum⟩⟩ :=
    exists_smooth_partitionOfUnity_of_isCompact hσ hW_open hW_cov
  let f : Fin n → (σ → ℂ) := fun i z ↦ (φ i (z : ℂ) : ℂ)
  refine ⟨f, fun i ↦ ?_, fun i z ↦ ⟨φ i (z : ℂ), hφ_Icc i (z : ℂ), rfl⟩, fun i ↦ ?_, fun z ↦ ?_⟩
  · refine mem_planarACRange_iff.mpr (memPlanarAC_of_memCkExt_top hσ ?_)
    exact MemCkExt.of_contDiff (Complex.ofRealCLM.contDiff.comp (hφ_smooth i))
  · have hclosed : IsClosed (Subtype.val ⁻¹' tsupport (φ i) : Set σ) :=
      (isClosed_tsupport (φ i)).preimage continuous_subtype_val
    have hsupp_sub : Function.support (f i) ⊆ Subtype.val ⁻¹' tsupport (φ i) := fun z hz ↦
      subset_tsupport (φ i) (by simpa [f, Complex.ofReal_eq_zero] using hz)
    exact (closure_minimal hsupp_sub hclosed).trans (hW_pre i ▸ Set.preimage_mono (hφ_supp i))
  · simp only [f, ← Complex.ofReal_sum, hφ_sum (z : ℂ) (hσO z.2), Complex.ofReal_one]

/-- For any compact `σ ⊆ ℂ`, `f ∈ AC(σ)`, and `ξ ∉ Subtype.val '' tsupport f`, the resolvent
quotient `resolventQuotient f ξ` belongs to `AC(σ)`. -/
theorem resolventQuotient_memPlanarAC {σ : Set ℂ} (hσ : IsCompact σ) {f : σ → ℂ}
    (hf : MemPlanarAC hσ.isBounded f) {ξ : ℂ} (hξ : ξ ∉ Subtype.val '' tsupport f) :
    MemPlanarAC hσ.isBounded (resolventQuotient f ξ) := by
  classical
  have : CompactSpace σ := isCompact_iff_compactSpace.mp hσ
  let K : Set ℂ := Subtype.val '' tsupport f
  have hK_comp : IsCompact K := (isClosed_tsupport f).isCompact.image continuous_subtype_val
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl ξ hξ
  let U : Set ℂ := (Metric.closedBall ξ (r / 2))ᶜ
  have hU_open : IsOpen U := Metric.isClosed_closedBall.isOpen_compl
  have hKU : K ⊆ U := fun w hwK hw_cb ↦ by
    have hw_ball : w ∈ Metric.ball ξ r :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw_cb) (half_lt_self hr))
    exact hball hw_ball hwK
  obtain ⟨g, hg_smooth, _, _, hg_one, hg_supp⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hK_comp hU_open hKU
  let gXi : ℂ → ℂ := fun w ↦ if w ∈ U then (g w : ℂ) / (ξ - w) else 0
  have hgXi_smooth : ContDiff ℝ (⊤ : ℕ∞) gXi := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hwU : w ∈ U
    · have hU_ne : ∀ u ∈ U, ξ - u ≠ 0 := fun u hu hsub ↦ by
        have heq : u = ξ := (sub_eq_zero.mp hsub).symm
        exact hu (heq ▸ Metric.mem_closedBall_self (half_pos hr).le)
      have hOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ (g u : ℂ) * (ξ - u)⁻¹) U :=
        (Complex.ofRealCLM.contDiff.comp hg_smooth).contDiffOn.mul
          ((contDiffOn_const.sub contDiffOn_id).inv hU_ne)
      refine (hOn.congr fun u hu ↦ ?_).contDiffAt (hU_open.mem_nhds hwU)
      simp [gXi, hu, div_eq_mul_inv]
    · have hw_not : w ∉ tsupport g := fun hwt ↦ hwU (hg_supp hwt)
      have hev : gXi =ᶠ[𝓝 w] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hw_not)
          fun u hu ↦ by
            have hgu : g u = 0 := Function.notMem_support.mp fun hs ↦ hu (subset_tsupport g hs)
            dsimp [gXi]
            split_ifs
            · rw [hgu, Complex.ofReal_zero, zero_div]
            · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgXi_AC : MemPlanarAC hσ.isBounded (fun z : σ ↦ gXi (z : ℂ)) :=
    memPlanarAC_of_memCkExt_top hσ (MemCkExt.of_contDiff hgXi_smooth)
  have heq : resolventQuotient f ξ = f * fun z : σ ↦ gXi (z : ℂ) := by
    ext z
    rw [resolventQuotient_eq_ite_mem_tsupport f hξ z, Pi.mul_apply]
    split_ifs with hz
    · have hzK : (z : ℂ) ∈ K := ⟨z, hz, rfl⟩
      simp [gXi, hKU hzK, hg_one (z : ℂ) hzK, div_eq_mul_inv]
    · have hfz : f z = 0 := Function.notMem_support.mp fun hs ↦ hz (subset_tsupport f hs)
      rw [hfz, zero_mul]
  rw [heq]
  exact hf.mul hgXi_AC

/-- For any compact planar set `σ`, `AC(σ)` is an admissible subalgebra of `σ → ℂ`. -/
theorem isAdmissibleSubalgebra_planarAC {σ : Set ℂ} (hσ : IsCompact σ) :
    IsAdmissibleSubalgebra
      (((ContinuousMap.coeFnAlgHom ℂ).comp (planarACToContinuousMap σ hσ.isBounded)).range) := by
  refine ⟨isNormalSubalgebra_planarAC hσ,
    mem_planarACRange_iff.mpr (memPlanarAC_const hσ.isBounded 1),
    mem_planarACRange_iff.mpr ?_,
    fun f hf ξ hξ ↦ mem_planarACRange_iff.mpr
      (resolventQuotient_memPlanarAC hσ (mem_planarACRange_iff.mp hf) hξ)⟩
  have hid : (fun z : σ ↦ (z : ℂ)) = (coordId σ hσ.isBounded : σ → ℂ) :=
    funext fun z ↦ (coordId_apply σ hσ.isBounded z).symm
  exact hid ▸ memPlanarAC_coordId hσ.isBounded

/-- Bundled resolvent map `ξ ↦ f_ξ` into `planarAC σ hσ.isBounded` (extended by `0` on
`Subtype.val '' tsupport f`). -/
def planarACResolvent {σ : Set ℂ} (hσ : IsCompact σ) (f : planarAC σ hσ.isBounded) (ξ : ℂ) :
    planarAC σ hσ.isBounded := by
  classical
  exact if hξ : ξ ∈ Subtype.val '' tsupport (f.1 : σ → ℂ) then 0 else
    let hAC := resolventQuotient_memPlanarAC hσ (PlanarBV.memPlanarAC_iff.mpr f.2) hξ
    ⟨⟨resolventQuotient (f.1 : σ → ℂ) ξ, hAC.1⟩, hAC.2⟩

theorem planarACResolvent_def {σ : Set ℂ} (hσ : IsCompact σ) (f : planarAC σ hσ.isBounded) :
    planarACResolvent hσ f = fun ξ : ℂ ↦ by
      classical
      exact if hξ : ξ ∈ Subtype.val '' tsupport (f.1 : σ → ℂ) then 0 else
        let hAC := resolventQuotient_memPlanarAC hσ (PlanarBV.memPlanarAC_iff.mpr f.2) hξ
        ⟨⟨resolventQuotient (f.1 : σ → ℂ) ξ, hAC.1⟩, hAC.2⟩ := by
  rfl

@[simp, grind =]
theorem planarACResolvent_apply_of_notMem {σ : Set ℂ} (hσ : IsCompact σ)
    (f : planarAC σ hσ.isBounded) (ξ : ℂ)
    (hξ : ξ ∉ Subtype.val '' tsupport (f.1 : σ → ℂ)) (z : σ) :
    (planarACResolvent hσ f ξ).1 z = resolventQuotient (f.1 : σ → ℂ) ξ z := by
  classical
  simp [planarACResolvent, hξ]

theorem planarACResolvent_of_mem {σ : Set ℂ} (hσ : IsCompact σ) (f : planarAC σ hσ.isBounded)
    {ξ : ℂ} (hξ : ξ ∈ Subtype.val '' tsupport (f.1 : σ → ℂ)) :
    planarACResolvent hσ f ξ = 0 := by
  classical
  simp [planarACResolvent, hξ]

private lemma div_sub_div_resolvent (a ξ η w : ℂ) (hξ : ξ - w ≠ 0) (hη : η - w ≠ 0) :
    a / (ξ - w) - a / (η - w) = -(a * (ξ - η)) / ((ξ - w) * (η - w)) := by
  field_simp; ring

private lemma resolvent_pair_diff (fu fv u v ξ η : ℂ)
    (hξv : ξ - v ≠ 0) (hηv : η - v ≠ 0) (hξu : ξ - u ≠ 0) (hηu : η - u ≠ 0) :
    (-(fv * (ξ - η)) / ((ξ - v) * (η - v))) - (-(fu * (ξ - η)) / ((ξ - u) * (η - u))) =
      -((ξ - η) * (fv * (ξ - u) * (η - u) - fu * (ξ - v) * (η - v))) /
        (((ξ - v) * (η - v)) * ((ξ - u) * (η - u))) := by
  field_simp; ring

private lemma resolvent_diff_num_identity (fu fv u v ξ η : ℂ) :
    fv * (ξ - u) * (η - u) - fu * (ξ - v) * (η - v) =
      ξ * η * (fv - fu) - (ξ + η) * (u * fv - v * fu) + (u ^ 2 * fv - v ^ 2 * fu) := by
  ring

private lemma sum_cross_diff_div_vf_le {σ : Set ℂ} (g h : PlanarBV σ) {S : List σ} (hS : S ≠ [])
    (J : Finset (Fin (S.length - 1))) :
    (∑ j ∈ J, ‖g S[j.val] * h S[j.val + 1] - g S[j.val + 1] * h S[j.val]‖) /
        (vf (S.map Subtype.val) : ℝ) ≤ ‖g‖ * ‖h‖ := by
  have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
  have hsub : (∑ j ∈ J, ‖g S[j.val] * h S[j.val + 1] - g S[j.val + 1] * h S[j.val]‖) ≤
      g.supNorm * cvar h S + h.supNorm * cvar g S := by
    calc (∑ j ∈ J, ‖g S[j.val] * h S[j.val + 1] - g S[j.val + 1] * h S[j.val]‖)
        ≤ ∑ j : Fin (S.length - 1),
            ‖g S[j.val] * h S[j.val + 1] - g S[j.val + 1] * h S[j.val]‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
      _ ≤ ∑ j : Fin (S.length - 1),
            (g.supNorm * ‖h S[j.val + 1] - h S[j.val]‖ +
              h.supNorm * ‖g S[j.val + 1] - g S[j.val]‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          set u := S[j.val]
          set v := S[j.val + 1]
          have hid : g u * h v - g v * h u = g u * (h v - h u) - (g v - g u) * h u := by ring
          rw [hid]
          refine (norm_sub_le (g u * (h v - h u)) ((g v - g u) * h u)).trans ?_
          rw [norm_mul, norm_mul, mul_comm ‖g v - g u‖]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (g.norm_apply_le_supNorm u) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (h.norm_apply_le_supNorm u) (norm_nonneg _))
      _ = g.supNorm * cvar h S + h.supNorm * cvar g S := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, cvar_def, cvar_def]
  calc (∑ j ∈ J, ‖g S[j.val] * h S[j.val + 1] - g S[j.val + 1] * h S[j.val]‖) /
          (vf (S.map Subtype.val) : ℝ)
      ≤ (g.supNorm * cvar h S + h.supNorm * cvar g S) / (vf (S.map Subtype.val) : ℝ) :=
        div_le_div_of_nonneg_right hsub hvf
    _ = g.supNorm * (cvar h S / (vf (S.map Subtype.val) : ℝ)) +
          h.supNorm * (cvar g S / (vf (S.map Subtype.val) : ℝ)) := by ring
    _ ≤ g.supNorm * h.variation + h.supNorm * g.variation :=
        add_le_add (mul_le_mul_of_nonneg_left (h.cvar_div_vf_le_variation hS) g.supNorm_nonneg)
          (mul_le_mul_of_nonneg_left (g.cvar_div_vf_le_variation hS) h.supNorm_nonneg)
    _ ≤ ‖g‖ * ‖h‖ := by
        rw [PlanarBV.norm_def, PlanarBV.norm_def]
        nlinarith [g.supNorm_nonneg, h.supNorm_nonneg, g.variation_nonneg, h.variation_nonneg]

private lemma supNorm_resolvent_sub_le {σ : Set ℂ} (hσ : IsCompact σ)
    (f : planarAC σ hσ.isBounded) {ξ η : ℂ}
    (hξ : ξ ∉ Subtype.val '' tsupport (f.1 : σ → ℂ))
    (hη : η ∉ Subtype.val '' tsupport (f.1 : σ → ℂ))
    {d : ℝ} (hd : 0 < d) (hdξ : ∀ z ∈ tsupport (f.1 : σ → ℂ), d ≤ ‖ξ - (z : ℂ)‖)
    (hdη : ∀ z ∈ tsupport (f.1 : σ → ℂ), d / 2 ≤ ‖η - (z : ℂ)‖) :
    ((planarACResolvent hσ f ξ).1 - (planarACResolvent hσ f η).1).supNorm ≤
      2 * f.1.supNorm * ‖ξ - η‖ / d ^ 2 := by
  have hM : 0 ≤ 2 * f.1.supNorm * ‖ξ - η‖ / d ^ 2 := by positivity [f.1.supNorm_nonneg]
  refine (PlanarBV.supNorm_le_iff hM).mpr fun z ↦ ?_
  rw [PlanarBV.sub_apply, planarACResolvent_apply_of_notMem hσ f ξ hξ z,
    planarACResolvent_apply_of_notMem hσ f η hη z]
  by_cases hz : z ∈ tsupport (f.1 : σ → ℂ)
  · rw [resolventQuotient_of_mem_tsupport _ hξ hz, resolventQuotient_of_mem_tsupport _ hη hz]
    have hξz : ξ - (z : ℂ) ≠ 0 := fun h ↦ by linarith [hdξ z hz, norm_eq_zero.mpr h]
    have hηz : η - (z : ℂ) ≠ 0 := fun h ↦ by linarith [hdη z hz, norm_eq_zero.mpr h]
    have hden : d ^ 2 / 2 ≤ ‖(ξ - (z : ℂ)) * (η - (z : ℂ))‖ := by
      rw [norm_mul]
      have hm := mul_le_mul (hdξ z hz) (hdη z hz) (half_pos hd).le (norm_nonneg _)
      linarith [show d * (d / 2) = d ^ 2 / 2 by ring]
    rw [div_sub_div_resolvent (f.1 z) ξ η (z : ℂ) hξz hηz, norm_div, norm_neg, norm_mul]
    calc ‖f.1 z‖ * ‖ξ - η‖ / ‖(ξ - (z : ℂ)) * (η - (z : ℂ))‖
        ≤ ‖f.1 z‖ * ‖ξ - η‖ / (d ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * ‖f.1 z‖ * ‖ξ - η‖ / d ^ 2 := by ring
      _ ≤ 2 * f.1.supNorm * ‖ξ - η‖ / d ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (f.1.norm_apply_le_supNorm z) zero_le_two)
              (norm_nonneg _))
            (sq_pos_of_pos hd).le
  · rw [resolventQuotient_of_notMem_tsupport _ ξ hz, resolventQuotient_of_notMem_tsupport _ η hz,
      sub_self, norm_zero]
    exact hM

private lemma single_end_resolvent_bound {σ : Set ℂ} (f : PlanarBV σ) {ξ η : ℂ}
    (hξ : ξ ∉ Subtype.val '' tsupport (f : σ → ℂ))
    (hη : η ∉ Subtype.val '' tsupport (f : σ → ℂ))
    {d : ℝ} (hd : 0 < d) (hdξ : ∀ z ∈ tsupport (f : σ → ℂ), d ≤ ‖ξ - (z : ℂ)‖)
    (hdη : ∀ z ∈ tsupport (f : σ → ℂ), d / 2 ≤ ‖η - (z : ℂ)‖)
    {w : σ} (hw : w ∈ tsupport (f : σ → ℂ)) :
    ‖resolventQuotient (f : σ → ℂ) ξ w - resolventQuotient (f : σ → ℂ) η w‖ ≤
      2 * ‖ξ - η‖ / d ^ 2 * ‖f w‖ := by
  have hξw : ξ - (w : ℂ) ≠ 0 := fun h ↦ by linarith [hdξ w hw, norm_eq_zero.mpr h]
  have hηw : η - (w : ℂ) ≠ 0 := fun h ↦ by linarith [hdη w hw, norm_eq_zero.mpr h]
  have hden : d ^ 2 / 2 ≤ ‖(ξ - (w : ℂ)) * (η - (w : ℂ))‖ := by
    rw [norm_mul]
    have hm := mul_le_mul (hdξ w hw) (hdη w hw) (half_pos hd).le (norm_nonneg _)
    linarith [show d * (d / 2) = d ^ 2 / 2 by ring]
  rw [resolventQuotient_of_mem_tsupport _ hξ hw, resolventQuotient_of_mem_tsupport _ hη hw,
    div_sub_div_resolvent (f w) ξ η (w : ℂ) hξw hηw, norm_div, norm_neg, norm_mul]
  calc ‖f w‖ * ‖ξ - η‖ / ‖(ξ - (w : ℂ)) * (η - (w : ℂ))‖
      ≤ ‖f w‖ * ‖ξ - η‖ / (d ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2 * ‖ξ - η‖ / d ^ 2 * ‖f w‖ := by ring

private lemma both_ends_resolvent_bound {σ : Set ℂ} (hσ : IsCompact σ) (f : PlanarBV σ)
    {ξ η : ℂ} (hξ : ξ ∉ Subtype.val '' tsupport (f : σ → ℂ))
    (hη : η ∉ Subtype.val '' tsupport (f : σ → ℂ))
    {d : ℝ} (hd : 0 < d) (hdξ : ∀ z ∈ tsupport (f : σ → ℂ), d ≤ ‖ξ - (z : ℂ)‖)
    (hdη : ∀ z ∈ tsupport (f : σ → ℂ), d / 2 ≤ ‖η - (z : ℂ)‖)
    {u v : σ} (hu : u ∈ tsupport (f : σ → ℂ)) (hv : v ∈ tsupport (f : σ → ℂ)) :
    ‖(resolventQuotient (f : σ → ℂ) ξ v - resolventQuotient (f : σ → ℂ) η v) -
        (resolventQuotient (f : σ → ℂ) ξ u - resolventQuotient (f : σ → ℂ) η u)‖ ≤
      4 * ‖ξ - η‖ / d ^ 4 *
        (‖ξ * η‖ * ‖f v - f u‖ +
          ‖ξ + η‖ * ‖coordId σ hσ.isBounded u * f v - coordId σ hσ.isBounded v * f u‖ +
          ‖(coordId σ hσ.isBounded ^ 2) u * f v - (coordId σ hσ.isBounded ^ 2) v * f u‖) := by
  let ζ : PlanarBV σ := coordId σ hσ.isBounded
  let s : PlanarBV σ := ζ ^ 2
  have hξv : ξ - (v : ℂ) ≠ 0 := fun h ↦ by linarith [hdξ v hv, norm_eq_zero.mpr h]
  have hηv : η - (v : ℂ) ≠ 0 := fun h ↦ by linarith [hdη v hv, norm_eq_zero.mpr h]
  have hξu : ξ - (u : ℂ) ≠ 0 := fun h ↦ by linarith [hdξ u hu, norm_eq_zero.mpr h]
  have hηu : η - (u : ℂ) ≠ 0 := fun h ↦ by linarith [hdη u hu, norm_eq_zero.mpr h]
  rw [resolventQuotient_of_mem_tsupport _ hξ hv, resolventQuotient_of_mem_tsupport _ hη hv,
    resolventQuotient_of_mem_tsupport _ hξ hu, resolventQuotient_of_mem_tsupport _ hη hu,
    div_sub_div_resolvent (f v) ξ η (v : ℂ) hξv hηv,
    div_sub_div_resolvent (f u) ξ η (u : ℂ) hξu hηu,
    resolvent_pair_diff (f u) (f v) (u : ℂ) (v : ℂ) ξ η hξv hηv hξu hηu,
    norm_div, norm_neg, norm_mul]
  have hden_v : d ^ 2 / 2 ≤ ‖(ξ - (v : ℂ)) * (η - (v : ℂ))‖ := by
    rw [norm_mul]
    have hm := mul_le_mul (hdξ v hv) (hdη v hv) (half_pos hd).le (norm_nonneg _)
    linarith [show d * (d / 2) = d ^ 2 / 2 by ring]
  have hden_u : d ^ 2 / 2 ≤ ‖(ξ - (u : ℂ)) * (η - (u : ℂ))‖ := by
    rw [norm_mul]
    have hm := mul_le_mul (hdξ u hu) (hdη u hu) (half_pos hd).le (norm_nonneg _)
    linarith [show d * (d / 2) = d ^ 2 / 2 by ring]
  have hden : d ^ 4 / 4 ≤
      ‖((ξ - (v : ℂ)) * (η - (v : ℂ))) * ((ξ - (u : ℂ)) * (η - (u : ℂ)))‖ := by
    rw [norm_mul]
    have hm := mul_le_mul hden_v hden_u (by positivity) (norm_nonneg _)
    linarith [show (d ^ 2 / 2) * (d ^ 2 / 2) = d ^ 4 / 4 by ring]
  have hnum : ‖f v * (ξ - (u : ℂ)) * (η - (u : ℂ)) -
        f u * (ξ - (v : ℂ)) * (η - (v : ℂ))‖ ≤
      ‖ξ * η‖ * ‖f v - f u‖ + ‖ξ + η‖ * ‖ζ u * f v - ζ v * f u‖ +
        ‖s u * f v - s v * f u‖ := by
    let t₁ : ℂ := ξ * η * (f v - f u)
    let t₂ : ℂ := (ξ + η) * ((u : ℂ) * f v - (v : ℂ) * f u)
    let t₃ : ℂ := (u : ℂ) ^ 2 * f v - (v : ℂ) ^ 2 * f u
    have htri : ‖t₁ - t₂ + t₃‖ ≤ ‖t₁‖ + ‖t₂‖ + ‖t₃‖ :=
      (norm_add_le (t₁ - t₂) t₃).trans (add_le_add (norm_sub_le t₁ t₂) le_rfl)
    have h1 : ‖t₁‖ = ‖ξ * η‖ * ‖f v - f u‖ := norm_mul _ _
    have h2 : ‖t₂‖ = ‖ξ + η‖ * ‖ζ u * f v - ζ v * f u‖ := by
      dsimp [t₂, ζ]; rw [norm_mul, coordId_apply, coordId_apply]
    have h3 : ‖t₃‖ = ‖s u * f v - s v * f u‖ := by
      dsimp [t₃, s, ζ]
      rw [PlanarBV.pow_apply, PlanarBV.pow_apply, coordId_apply, coordId_apply]
    rw [resolvent_diff_num_identity]
    linarith
  calc ‖ξ - η‖ * ‖f v * (ξ - (u : ℂ)) * (η - (u : ℂ)) -
          f u * (ξ - (v : ℂ)) * (η - (v : ℂ))‖ /
        ‖((ξ - (v : ℂ)) * (η - (v : ℂ))) * ((ξ - (u : ℂ)) * (η - (u : ℂ)))‖
      ≤ ‖ξ - η‖ * ‖f v * (ξ - (u : ℂ)) * (η - (u : ℂ)) -
          f u * (ξ - (v : ℂ)) * (η - (v : ℂ))‖ / (d ^ 4 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 4 * ‖ξ - η‖ / d ^ 4 *
          ‖f v * (ξ - (u : ℂ)) * (η - (u : ℂ)) - f u * (ξ - (v : ℂ)) * (η - (v : ℂ))‖ := by ring
    _ ≤ 4 * ‖ξ - η‖ / d ^ 4 *
          (‖ξ * η‖ * ‖f v - f u‖ + ‖ξ + η‖ * ‖ζ u * f v - ζ v * f u‖ +
            ‖s u * f v - s v * f u‖) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)

private lemma variation_resolvent_sub_le {σ : Set ℂ} (hσ : IsCompact σ)
    (f : planarAC σ hσ.isBounded) {ξ η : ℂ}
    (hξ : ξ ∉ Subtype.val '' tsupport (f.1 : σ → ℂ))
    (hη : η ∉ Subtype.val '' tsupport (f.1 : σ → ℂ))
    {d : ℝ} (hd : 0 < d) (hdξ : ∀ z ∈ tsupport (f.1 : σ → ℂ), d ≤ ‖ξ - (z : ℂ)‖)
    (hdη : ∀ z ∈ tsupport (f.1 : σ → ℂ), d / 2 ≤ ‖η - (z : ℂ)‖) :
    ((planarACResolvent hσ f ξ).1 - (planarACResolvent hσ f η).1).variation ≤
      4 * ‖ξ - η‖ / d ^ 4 * (‖ξ * η‖ * f.1.variation +
        ‖ξ + η‖ * (‖coordId σ hσ.isBounded‖ * ‖f.1‖) +
        ‖coordId σ hσ.isBounded ^ 2‖ * ‖f.1‖) +
      2 * ‖ξ - η‖ * f.1.variation / d ^ 2 := by
  classical
  let ζ : PlanarBV σ := coordId σ hσ.isBounded
  let s : PlanarBV σ := ζ ^ 2
  let g : PlanarBV σ := (planarACResolvent hσ f ξ).1 - (planarACResolvent hσ f η).1
  set B : ℝ := 4 * ‖ξ - η‖ / d ^ 4 * (‖ξ * η‖ * f.1.variation +
      ‖ξ + η‖ * (‖ζ‖ * ‖f.1‖) + ‖s‖ * ‖f.1‖) +
    2 * ‖ξ - η‖ * f.1.variation / d ^ 2
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity [f.1.variation_nonneg, norm_nonneg ζ, norm_nonneg s, norm_nonneg f.1]
  refine (PlanarBV.variation_le_iff hB).mpr fun S hS ↦ ?_
  have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
  set m : ℕ := S.length - 1
  let supp : Set σ := tsupport (f.1 : σ → ℂ)
  let J₁ : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ S[j.val + 1] ∈ supp ∧ S[j.val] ∉ supp
  let J₂ : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ S[j.val] ∈ supp ∧ S[j.val + 1] ∉ supp
  let J₃ : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ S[j.val + 1] ∈ supp ∧ S[j.val] ∈ supp
  have h_apply : ∀ z : σ, g z =
      resolventQuotient (f.1 : σ → ℂ) ξ z - resolventQuotient (f.1 : σ → ℂ) η z := fun z ↦ by
    rw [PlanarBV.sub_apply, planarACResolvent_apply_of_notMem hσ f ξ hξ z,
      planarACResolvent_apply_of_notMem hσ f η hη z]
  have h_split : cvar g S =
      (∑ j ∈ J₁ ∪ J₂, ‖g S[j.val + 1] - g S[j.val]‖) +
        ∑ j ∈ J₃, ‖g S[j.val + 1] - g S[j.val]‖ := by
    have hdisj : Disjoint (J₁ ∪ J₂) J₃ := by
      rw [Finset.disjoint_left]
      intro j hj12 hj3
      simp only [J₁, J₂, J₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj12 hj3
      rcases hj12 with hj1 | hj2
      · exact hj1.2 hj3.2
      · exact hj2.2 hj3.1
    rw [cvar_def, ← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
    simp only [J₁, J₂, J₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_and_or, not_not] at hj_not
    have h_neither : S[j.val + 1] ∉ supp ∧ S[j.val] ∉ supp := by
      by_cases hv : S[j.val + 1] ∈ supp <;> by_cases hu : S[j.val] ∈ supp
      · exact False.elim ((hj_not.2).elim (fun h ↦ h hv) (fun h ↦ h hu))
      · exact False.elim ((hj_not.1.1).elim (fun h ↦ h hv) (fun h ↦ hu h))
      · exact False.elim ((hj_not.1.2).elim (fun h ↦ h hu) (fun h ↦ hv h))
      · exact ⟨hv, hu⟩
    rw [h_apply, h_apply,
      resolventQuotient_of_notMem_tsupport _ ξ h_neither.1,
      resolventQuotient_of_notMem_tsupport _ η h_neither.1,
      resolventQuotient_of_notMem_tsupport _ ξ h_neither.2,
      resolventQuotient_of_notMem_tsupport _ η h_neither.2]
    simp
  have hJ12_bound : (∑ j ∈ J₁ ∪ J₂, ‖g S[j.val + 1] - g S[j.val]‖) ≤
      2 * ‖ξ - η‖ / d ^ 2 * cvar f.1 S := by
    calc (∑ j ∈ J₁ ∪ J₂, ‖g S[j.val + 1] - g S[j.val]‖)
        ≤ ∑ j ∈ J₁ ∪ J₂, 2 * ‖ξ - η‖ / d ^ 2 * ‖f.1 S[j.val + 1] - f.1 S[j.val]‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [J₁, J₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj
          rcases hj with ⟨hv, hu⟩ | ⟨hu, hv⟩
          · have hfu : f.1 S[j.val] = 0 :=
              Function.notMem_support.mp fun hs ↦ hu (subset_tsupport _ hs)
            have hgu : g S[j.val] = 0 := by
              rw [h_apply, resolventQuotient_of_notMem_tsupport _ ξ hu,
                resolventQuotient_of_notMem_tsupport _ η hu, sub_self]
            rw [hgu, sub_zero, h_apply, hfu, sub_zero]
            exact single_end_resolvent_bound f.1 hξ hη hd hdξ hdη hv
          · have hfv : f.1 S[j.val + 1] = 0 :=
              Function.notMem_support.mp fun hs ↦ hv (subset_tsupport _ hs)
            have hgv : g S[j.val + 1] = 0 := by
              rw [h_apply, resolventQuotient_of_notMem_tsupport _ ξ hv,
                resolventQuotient_of_notMem_tsupport _ η hv, sub_self]
            rw [hgv, zero_sub, norm_neg, h_apply, hfv, zero_sub, norm_neg]
            exact single_end_resolvent_bound f.1 hξ hη hd hdξ hdη hu
      _ ≤ ∑ j : Fin m, 2 * ‖ξ - η‖ / d ^ 2 * ‖f.1 S[j.val + 1] - f.1 S[j.val]‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = 2 * ‖ξ - η‖ / d ^ 2 * cvar f.1 S := by rw [← Finset.mul_sum, cvar_def]
  have hJ3_bound : (∑ j ∈ J₃, ‖g S[j.val + 1] - g S[j.val]‖) ≤
      4 * ‖ξ - η‖ / d ^ 4 *
        (‖ξ * η‖ * cvar f.1 S +
          ‖ξ + η‖ * ∑ j ∈ J₃, ‖ζ S[j.val] * f.1 S[j.val + 1] - ζ S[j.val + 1] * f.1 S[j.val]‖ +
          ∑ j ∈ J₃, ‖s S[j.val] * f.1 S[j.val + 1] - s S[j.val + 1] * f.1 S[j.val]‖) := by
    have hterm : (∑ j ∈ J₃, ‖g S[j.val + 1] - g S[j.val]‖) ≤
        ∑ j ∈ J₃, 4 * ‖ξ - η‖ / d ^ 4 *
          (‖ξ * η‖ * ‖f.1 S[j.val + 1] - f.1 S[j.val]‖ +
            ‖ξ + η‖ * ‖ζ S[j.val] * f.1 S[j.val + 1] - ζ S[j.val + 1] * f.1 S[j.val]‖ +
            ‖s S[j.val] * f.1 S[j.val + 1] - s S[j.val + 1] * f.1 S[j.val]‖) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨hv, hu⟩ := (Finset.mem_filter.mp hj).2
      rw [h_apply, h_apply]
      exact both_ends_resolvent_bound hσ f.1 hξ hη hd hdξ hdη hu hv
    refine hterm.trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      (show (0 : ℝ) ≤ 4 * ‖ξ - η‖ / d ^ 4 by positivity)
    rw [cvar_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
  have h1 : (∑ j ∈ J₁ ∪ J₂, ‖g S[j.val + 1] - g S[j.val]‖) / (vf (S.map Subtype.val) : ℝ) ≤
      2 * ‖ξ - η‖ * f.1.variation / d ^ 2 := by
    calc (∑ j ∈ J₁ ∪ J₂, ‖g S[j.val + 1] - g S[j.val]‖) / (vf (S.map Subtype.val) : ℝ)
        ≤ (2 * ‖ξ - η‖ / d ^ 2 * cvar f.1 S) / (vf (S.map Subtype.val) : ℝ) :=
          div_le_div_of_nonneg_right hJ12_bound hvf
      _ = 2 * ‖ξ - η‖ * (cvar f.1 S / (vf (S.map Subtype.val) : ℝ)) / d ^ 2 := by ring
      _ ≤ 2 * ‖ξ - η‖ * f.1.variation / d ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (f.1.cvar_div_vf_le_variation hS) (by positivity))
            (sq_pos_of_pos hd).le
  have h2 : (∑ j ∈ J₃, ‖g S[j.val + 1] - g S[j.val]‖) / (vf (S.map Subtype.val) : ℝ) ≤
      4 * ‖ξ - η‖ / d ^ 4 * (‖ξ * η‖ * f.1.variation +
        ‖ξ + η‖ * (‖ζ‖ * ‖f.1‖) + ‖s‖ * ‖f.1‖) := by
    let Sζ : ℝ := ∑ j ∈ J₃, ‖ζ S[j.val] * f.1 S[j.val + 1] - ζ S[j.val + 1] * f.1 S[j.val]‖
    let Ss : ℝ := ∑ j ∈ J₃, ‖s S[j.val] * f.1 S[j.val + 1] - s S[j.val + 1] * f.1 S[j.val]‖
    calc (∑ j ∈ J₃, ‖g S[j.val + 1] - g S[j.val]‖) / (vf (S.map Subtype.val) : ℝ)
        ≤ (4 * ‖ξ - η‖ / d ^ 4 *
            (‖ξ * η‖ * cvar f.1 S + ‖ξ + η‖ * Sζ + Ss)) / (vf (S.map Subtype.val) : ℝ) :=
          div_le_div_of_nonneg_right hJ3_bound hvf
      _ = 4 * ‖ξ - η‖ / d ^ 4 *
            (‖ξ * η‖ * (cvar f.1 S / (vf (S.map Subtype.val) : ℝ)) +
              ‖ξ + η‖ * (Sζ / (vf (S.map Subtype.val) : ℝ)) +
              Ss / (vf (S.map Subtype.val) : ℝ)) := by ring
      _ ≤ 4 * ‖ξ - η‖ / d ^ 4 * (‖ξ * η‖ * f.1.variation +
            ‖ξ + η‖ * (‖ζ‖ * ‖f.1‖) + ‖s‖ * ‖f.1‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_)
            (show (0 : ℝ) ≤ 4 * ‖ξ - η‖ / d ^ 4 by positivity)
          · exact mul_le_mul_of_nonneg_left (f.1.cvar_div_vf_le_variation hS) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left (sum_cross_diff_div_vf_le ζ f.1 hS J₃) (norm_nonneg _)
          · exact sum_cross_diff_div_vf_le s f.1 hS J₃
  rw [h_split, add_div]
  dsimp [B]
  linarith

/-- For every compact planar set `σ` and `f : planarAC σ hσ.isBounded`, the map
`ξ ↦ planarACResolvent hσ f ξ` is norm-continuous on `(Subtype.val '' tsupport f)ᶜ`. -/
theorem continuousOn_planarACResolvent {σ : Set ℂ} (hσ : IsCompact σ)
    (f : planarAC σ hσ.isBounded) :
    ContinuousOn (planarACResolvent hσ f)
      (Subtype.val '' tsupport (f.1 : σ → ℂ))ᶜ := by
  have : CompactSpace σ := isCompact_iff_compactSpace.mp hσ
  let K : Set ℂ := Subtype.val '' tsupport (f.1 : σ → ℂ)
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · have hzero : ∀ w : ℂ, planarACResolvent hσ f w = 0 := fun w ↦ by
      have hw : w ∉ K := hK_empty ▸ Set.notMem_empty w
      apply Subtype.ext; apply PlanarBV.ext; intro z
      change (planarACResolvent hσ f w).1 z = 0
      rw [planarACResolvent_apply_of_notMem hσ f w hw z]
      have hz : z ∉ tsupport (f.1 : σ → ℂ) := fun hzt ↦
        Set.notMem_empty (z : ℂ) (hK_empty ▸ ⟨z, hzt, rfl⟩)
      exact resolventQuotient_of_notMem_tsupport _ w hz
    exact (continuous_const.congr fun w ↦ (hzero w).symm).continuousOn
  · have hf_ne : f.1 ≠ 0 := by
      rintro hf0
      obtain ⟨_, ⟨z, hz, _⟩⟩ := hK_ne
      have hsupp : Function.support (f.1 : σ → ℂ) = ∅ := by ext w; simp [hf0]
      simp [tsupport, hsupp] at hz
    have hf_pos : 0 < ‖f.1‖ := norm_pos_iff.mpr hf_ne
    have hK_comp : IsCompact K :=
      (isClosed_tsupport (f.1 : σ → ℂ)).isCompact.image continuous_subtype_val
    let ζ : PlanarBV σ := coordId σ hσ.isBounded
    let s : PlanarBV σ := ζ ^ 2
    let Mσ : ℝ := max 1 ‖ζ‖
    have hMσ_ge_one : 1 ≤ Mσ := le_max_left 1 ‖ζ‖
    have hMσ_ge_ζ : ‖ζ‖ ≤ Mσ := le_max_right 1 ‖ζ‖
    rw [Metric.continuousOn_iff]
    intro ξ hξ ε hε
    have hξ_notMem : ξ ∉ K := hξ
    set dξ : ℝ := Metric.infDist ξ K
    have hdξ : 0 < dξ := (hK_comp.isClosed.notMem_iff_infDist_pos hK_ne).mp hξ_notMem
    let Cξ : ℝ := (‖ξ‖ ^ 2 + 3 * ‖ξ‖ + 1) * Mσ + ‖s‖
    have hCξ_pos : 0 < Cξ := by
      have h1 : 1 ≤ ‖ξ‖ ^ 2 + 3 * ‖ξ‖ + 1 := by nlinarith [norm_nonneg ξ]
      have h2 : 1 ≤ (‖ξ‖ ^ 2 + 3 * ‖ξ‖ + 1) * Mσ := by nlinarith
      dsimp [Cξ]; linarith [norm_nonneg s]
    let r₁ : ℝ := min 1 (dξ / 2)
    let r₂ : ℝ := min (dξ ^ 2 * ε / (4 * ‖f.1‖)) (dξ ^ 4 * ε / (8 * ‖f.1‖ * Cξ))
    refine ⟨min r₁ r₂, lt_min (lt_min zero_lt_one (half_pos hdξ))
      (lt_min (by positivity) (by positivity)), fun η hη hdist ↦ ?_⟩
    have hη_notMem : η ∉ K := hη
    have h_norm_lt : ‖ξ - η‖ < min r₁ r₂ := by rwa [← dist_eq_norm, dist_comm]
    have hlt1 : ‖ξ - η‖ < 1 :=
      lt_of_lt_of_le (lt_of_lt_of_le h_norm_lt (min_le_left _ _)) (min_le_left _ _)
    have hlt_half : ‖ξ - η‖ < dξ / 2 :=
      lt_of_lt_of_le (lt_of_lt_of_le h_norm_lt (min_le_left _ _)) (min_le_right _ _)
    have hlt_sup : ‖ξ - η‖ < dξ ^ 2 * ε / (4 * ‖f.1‖) :=
      lt_of_lt_of_le (lt_of_lt_of_le h_norm_lt (min_le_right _ _)) (min_le_left _ _)
    have hlt_var : ‖ξ - η‖ < dξ ^ 4 * ε / (8 * ‖f.1‖ * Cξ) :=
      lt_of_lt_of_le (lt_of_lt_of_le h_norm_lt (min_le_right _ _)) (min_le_right _ _)
    have hd_ξ : ∀ z ∈ tsupport (f.1 : σ → ℂ), dξ ≤ ‖ξ - (z : ℂ)‖ := fun z hz ↦ by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨z, hz, rfl⟩
    have hd_η : ∀ z ∈ tsupport (f.1 : σ → ℂ), dξ / 2 ≤ ‖η - (z : ℂ)‖ := fun z hz ↦ by
      have htri : ‖ξ - (z : ℂ)‖ ≤ ‖ξ - η‖ + ‖η - (z : ℂ)‖ := by
        simpa using norm_add_le (ξ - η) (η - (z : ℂ))
      linarith [hd_ξ z hz]
    have hsup := supNorm_resolvent_sub_le hσ f hξ_notMem hη_notMem hdξ hd_ξ hd_η
    have hvar := variation_resolvent_sub_le hσ f hξ_notMem hη_notMem hdξ hd_ξ hd_η
    have hξη_mul : ‖ξ * η‖ ≤ ‖ξ‖ ^ 2 + ‖ξ‖ := by
      have hη_norm : ‖η‖ ≤ ‖ξ‖ + 1 := by
        have htri : ‖η‖ ≤ ‖ξ‖ + ‖η - ξ‖ := norm_le_insert' η ξ
        rw [norm_sub_rev] at htri; linarith
      rw [norm_mul]
      nlinarith [norm_nonneg ξ]
    have hξη_add : ‖ξ + η‖ ≤ 2 * ‖ξ‖ + 1 := by
      have htri : ‖ξ + η‖ ≤ ‖2 * ξ‖ + ‖ξ - η‖ := by
        have heq : ξ + η = 2 * ξ - (ξ - η) := by ring
        rw [heq]; exact norm_sub_le _ _
      rw [norm_mul, Complex.norm_ofNat] at htri
      linarith
    have hinner : ‖ξ * η‖ * f.1.variation + ‖ξ + η‖ * (‖ζ‖ * ‖f.1‖) + ‖s‖ * ‖f.1‖ ≤
        ‖f.1‖ * Cξ := by
      have hfvar : f.1.variation ≤ ‖f.1‖ := by
        rw [PlanarBV.norm_def]; linarith [f.1.supNorm_nonneg]
      have h1 : ‖ξ * η‖ * f.1.variation ≤ (‖ξ‖ ^ 2 + ‖ξ‖) * Mσ * ‖f.1‖ := by
        have hm1 : ‖ξ * η‖ * f.1.variation ≤ (‖ξ‖ ^ 2 + ‖ξ‖) * ‖f.1‖ :=
          mul_le_mul hξη_mul hfvar f.1.variation_nonneg (by positivity)
        have hm2 : (‖ξ‖ ^ 2 + ‖ξ‖) * 1 ≤ (‖ξ‖ ^ 2 + ‖ξ‖) * Mσ :=
          mul_le_mul_of_nonneg_left hMσ_ge_one (by positivity)
        nlinarith [hf_pos.le]
      have h2 : ‖ξ + η‖ * (‖ζ‖ * ‖f.1‖) ≤ (2 * ‖ξ‖ + 1) * Mσ * ‖f.1‖ := by
        have hm : ‖ξ + η‖ * ‖ζ‖ ≤ (2 * ‖ξ‖ + 1) * Mσ :=
          mul_le_mul hξη_add hMσ_ge_ζ (norm_nonneg _) (by positivity)
        nlinarith [hf_pos.le]
      dsimp [Cξ]
      nlinarith
    have hvar_half : 4 * ‖ξ - η‖ / dξ ^ 4 * (‖ξ * η‖ * f.1.variation +
        ‖ξ + η‖ * (‖ζ‖ * ‖f.1‖) + ‖s‖ * ‖f.1‖) < ε / 2 := by
      have hle : 4 * ‖ξ - η‖ / dξ ^ 4 * (‖ξ * η‖ * f.1.variation +
          ‖ξ + η‖ * (‖ζ‖ * ‖f.1‖) + ‖s‖ * ‖f.1‖) ≤
          4 * ‖ξ - η‖ / dξ ^ 4 * (‖f.1‖ * Cξ) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      have hlt : 4 * ‖ξ - η‖ / dξ ^ 4 * (‖f.1‖ * Cξ) < ε / 2 := by
        have hm := mul_lt_mul_of_pos_right hlt_var
          (show 0 < 4 * (‖f.1‖ * Cξ) / dξ ^ 4 by positivity)
        calc 4 * ‖ξ - η‖ / dξ ^ 4 * (‖f.1‖ * Cξ)
            = ‖ξ - η‖ * (4 * (‖f.1‖ * Cξ) / dξ ^ 4) := by ring
          _ < (dξ ^ 4 * ε / (8 * ‖f.1‖ * Cξ)) * (4 * (‖f.1‖ * Cξ) / dξ ^ 4) := hm
          _ = ε / 2 := by field_simp; ring
      exact hle.trans_lt hlt
    have hbv_half : 2 * ‖ξ - η‖ * ‖f.1‖ / dξ ^ 2 < ε / 2 := by
      have hm := mul_lt_mul_of_pos_right hlt_sup
        (show 0 < 2 * ‖f.1‖ / dξ ^ 2 by positivity)
      calc 2 * ‖ξ - η‖ * ‖f.1‖ / dξ ^ 2
          = ‖ξ - η‖ * (2 * ‖f.1‖ / dξ ^ 2) := by ring
        _ < (dξ ^ 2 * ε / (4 * ‖f.1‖)) * (2 * ‖f.1‖ / dξ ^ 2) := hm
        _ = ε / 2 := by field_simp; ring
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm, PlanarBV.norm_def]
    have hsum : 2 * f.1.supNorm * ‖ξ - η‖ / dξ ^ 2 + 2 * ‖ξ - η‖ * f.1.variation / dξ ^ 2 =
        2 * ‖ξ - η‖ * ‖f.1‖ / dξ ^ 2 := by
      rw [PlanarBV.norm_def]; ring
    linarith

/-- On any compact planar set `σ`, every Cauchy sequence in `planarAC σ hσ.isBounded` that
converges pointwise to `0` on `σ` converges in `BV(σ)` norm to `0`. -/
theorem tendsto_zero_of_cauchySeq_of_pointwise_zero {σ : Set ℂ} (hσ : Bornology.IsBounded σ)
    {u : ℕ → planarAC σ hσ} (hu_cauchy : CauchySeq u)
    (hu_pt : ∀ z : σ, Tendsto (fun n ↦ planarACToContinuousMap σ hσ (u n) z) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hg_zero : g = 0 := by
    apply Subtype.ext; apply PlanarBV.ext; intro z
    have heval : Tendsto (fun n ↦ (u n).1 z) atTop (𝓝 (g.1 z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hg)
      calc ‖(u n).1 z - g.1 z‖
          = ‖((u n - g).1 : PlanarBV σ) z‖ := rfl
        _ ≤ (u n - g).1.supNorm := (u n - g).1.norm_apply_le_supNorm z
        _ ≤ ‖u n - g‖ := by
            change (u n - g).1.supNorm ≤ ‖(u n - g).1‖
            rw [PlanarBV.norm_def]; linarith [(u n - g).1.variation_nonneg]
    exact tendsto_nhds_unique heval (hu_pt z)
  exact hg_zero ▸ hg

/-- For any compact planar set `σ`, `AC(σ)` embedded into `C(σ, ℂ)` via `planarACToContinuousMap`
is topologically admissible. -/
theorem isTopologicallyAdmissible_planarAC {σ : Set ℂ} (hσ : IsCompact σ) :
    IsTopologicallyAdmissible (planarACToContinuousMap σ hσ.isBounded) :=
  ⟨planarACToContinuousMap_injective σ hσ.isBounded,
    isAdmissibleSubalgebra_planarAC hσ,
    inferInstance,
    inferInstance,
    NormedSpace.toLocallyConvexSpace' (𝕜 := ℂ),
    fun _ hu hpt ↦ tendsto_zero_of_cauchySeq_of_pointwise_zero hσ.isBounded hu hpt,
    fun f ↦ ⟨planarACResolvent hσ f,
      fun ξ hξ ↦ funext fun z ↦ planarACResolvent_apply_of_notMem hσ f ξ hξ z,
      continuousOn_planarACResolvent hσ f⟩⟩

/-- For any nonempty compact planar set `σ ⊆ ℂ`, `AC(σ)` is both topologically admissible and
inverse closed. -/
theorem isTopologicallyAdmissible_and_isInverseClosed_planarAC {σ : Set ℂ} (hσ_ne : σ.Nonempty)
    (hσ : IsCompact σ) :
    IsTopologicallyAdmissible (planarACToContinuousMap σ hσ.isBounded) ∧
      IsInverseClosedSubalgebra
        (((ContinuousMap.coeFnAlgHom ℂ).comp (planarACToContinuousMap σ hσ.isBounded)).range) :=
  ⟨isTopologicallyAdmissible_planarAC hσ,
    fun _ hf hne ↦ mem_planarACRange_iff.mpr
      ((mem_planarACRange_iff.mp hf).inv_of_nonempty hσ_ne hσ hne)⟩

/-- For any compact planar set `σ ⊆ ℂ` (without requiring `σ.Nonempty`), `AC(σ)` is both
topologically admissible and inverse closed. -/
theorem isTopologicallyAdmissible_and_isInverseClosed_planarAC_of_isCompact {σ : Set ℂ}
    (hσ : IsCompact σ) :
    IsTopologicallyAdmissible (planarACToContinuousMap σ hσ.isBounded) ∧
      IsInverseClosedSubalgebra
        (((ContinuousMap.coeFnAlgHom ℂ).comp (planarACToContinuousMap σ hσ.isBounded)).range) :=
  ⟨isTopologicallyAdmissible_planarAC hσ, isInverseClosedSubalgebra_planarAC hσ⟩

/-- Non-vacuity witness on the unit square `[0, 1] × [0, 1] ⊆ ℂ`: `unitSquare` is nonempty and
compact, and `AC(unitSquare)` is both topologically admissible and inverse closed. -/
theorem isTopologicallyAdmissible_and_isInverseClosed_planarAC_unitSquare :
    unitSquare.Nonempty ∧ IsCompact unitSquare ∧
      IsTopologicallyAdmissible
        (planarACToContinuousMap unitSquare isCompact_unitSquare.isBounded) ∧
      IsInverseClosedSubalgebra
        (((ContinuousMap.coeFnAlgHom ℂ).comp
          (planarACToContinuousMap unitSquare isCompact_unitSquare.isBounded)).range) :=
  ⟨⟨0, zero_mem_unitSquare⟩, isCompact_unitSquare,
    isTopologicallyAdmissible_and_isInverseClosed_planarAC ⟨0, zero_mem_unitSquare⟩
      isCompact_unitSquare⟩

end

end Papers.arxiv_2206_00986
