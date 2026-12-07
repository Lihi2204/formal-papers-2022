module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2203_10650.SpectralDefs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Spectral Infinite Product, Herglotz Property, and Analytic Uniqueness

Convergence, Herglotz (Nevanlinna) property, and analytic uniqueness of the spectral product
$\Phi(z) = \prod_{k \ge 0} \frac{z - \mu_k^2}{z - \lambda_k^2}$ for intertwining sequences tending
to zero, following Section 4.2.3 of Zhehui Liang and Sergei Treil (`arXiv:2203.10650v6`), proved
under standard Lean axioms.

## Source correspondence
* Section 4.2.2–4.2.3 (, Lemma 4.3 ): `borgSpectrumSet`,
  `borgPhiPartial`, `borgPhi`, `tendstoUniformlyOn_borgPhiPartial`, `hasProd_borgPhi`,
  `differentiableOn_borgPhi`, `tendsto_borgPhi_cobounded`.
* Section 4.2.3, Definition 4.4, Lemma 4.5, Lemma 4.6: `IsHerglotzUpperHalfPlane`,
  `IsHerglotzUpperHalfPlane.im_pos_of_not_const`, `HasBorgPhiProperties`,
  `hasBorgPhiProperties_borgPhi`, `eq_borgPhi_of_hasBorgPhiProperties`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650
open Complex Filter Set
open scoped Topology

/-! ### Square-limit equivalence and the spectral set $\sigma$ -/
/-- A real sequence tends to `0` if and only if its sequence of squares tends to `0`. -/
theorem tendsto_zero_iff_tendsto_sq_zero {lam : ℕ → ℝ} :
    Tendsto lam atTop (𝓝 0) ↔ Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0) := by
  refine ⟨fun h ↦ by simpa using h.pow 2, fun h ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp h
/-- If `(lam, μ)` is an intertwining pair and `lam k ^ 2 → 0`, then `μ k ^ 2 → 0`. -/
theorem IsIntertwiningPair.tendsto_sq_mu_zero {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ μ k ^ 2) atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (hinter.sq_mu_pos k).le) (fun k ↦ (hinter.sq_mu_lt_sq_lam k).le) hlam
/-- The closed spectral set $\sigma = \{\lambda_k^2 : k \in \mathbb{N}\} \cup \{0\} \subseteq
\mathbb{C}$ associated with `lam : ℕ → ℝ`. -/
def borgSpectrumSet (lam : ℕ → ℝ) : Set ℂ := Set.range (fun k : ℕ ↦ ((lam k ^ 2 : ℝ) : ℂ)) ∪ {0}
theorem borgSpectrumSet_def (lam : ℕ → ℝ) :
    borgSpectrumSet lam = Set.range (fun k : ℕ ↦ ((lam k ^ 2 : ℝ) : ℂ)) ∪ {0} := by rfl
@[simp, grind =] theorem mem_borgSpectrumSet_iff {lam : ℕ → ℝ} {z : ℂ} :
    z ∈ borgSpectrumSet lam ↔ (∃ k : ℕ, ((lam k ^ 2 : ℝ) : ℂ) = z) ∨ z = 0 := by
  simp only [borgSpectrumSet, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
theorem zero_mem_borgSpectrumSet (lam : ℕ → ℝ) : (0 : ℂ) ∈ borgSpectrumSet lam :=
  mem_borgSpectrumSet_iff.mpr (Or.inr rfl)
theorem sq_lam_mem_borgSpectrumSet (lam : ℕ → ℝ) (k : ℕ) :
    ((lam k ^ 2 : ℝ) : ℂ) ∈ borgSpectrumSet lam := mem_borgSpectrumSet_iff.mpr (Or.inl ⟨k, rfl⟩)
private lemma cast_lam_sq_mem (lam : ℕ → ℝ) (k : ℕ) : (lam k ^ 2 : ℂ) ∈ borgSpectrumSet lam := by
  simpa only [← Complex.ofReal_pow] using sq_lam_mem_borgSpectrumSet lam k
/-- When `lam k ^ 2 → 0`, the spectral set `borgSpectrumSet lam` is compact. -/
theorem isCompact_borgSpectrumSet {lam : ℕ → ℝ}
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) : IsCompact (borgSpectrumSet lam) := by
  have hc : Tendsto (fun k : ℕ ↦ ((lam k ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hlam
  simpa only [borgSpectrumSet, Set.union_singleton] using hc.isCompact_insert_range
/-- When `lam k ^ 2 → 0`, the spectral set `borgSpectrumSet lam` is closed in `ℂ`. -/
theorem isClosed_borgSpectrumSet {lam : ℕ → ℝ}
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) : IsClosed (borgSpectrumSet lam) :=
  (isCompact_borgSpectrumSet hlam).isClosed
/-- When `lam k ^ 2 → 0`, the complement `(borgSpectrumSet lam)ᶜ` is open in `ℂ`. -/
theorem isOpen_compl_borgSpectrumSet {lam : ℕ → ℝ}
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) : IsOpen (borgSpectrumSet lam)ᶜ :=
  (isClosed_borgSpectrumSet hlam).isOpen_compl
/-- For an intertwining pair `(lam, μ)`, no point `μ k ^ 2` belongs to `borgSpectrumSet lam`. -/
theorem sq_mu_notMem_borgSpectrumSet {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (k : ℕ) :
    ((μ k ^ 2 : ℝ) : ℂ) ∉ borgSpectrumSet lam := by
  rw [mem_borgSpectrumSet_iff]; rintro (⟨j, hj⟩ | h0)
  · exact hinter.sq_lam_ne_sq_mu j k (Complex.ofReal_injective hj)
  · exact (hinter.sq_mu_pos k).ne' (Complex.ofReal_eq_zero.mp h0)
private lemma cast_mu_sq_notMem {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) (k : ℕ) :
    (μ k ^ 2 : ℂ) ∉ borgSpectrumSet lam := by
  simpa only [← Complex.ofReal_pow] using sq_mu_notMem_borgSpectrumSet hinter k
/-- No point outside the real axis belongs to `borgSpectrumSet lam`. -/
theorem notMem_borgSpectrumSet_of_im_ne_zero (lam : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ borgSpectrumSet lam := by
  rw [mem_borgSpectrumSet_iff]
  rintro (⟨k, rfl⟩ | rfl) <;> [exact hz (Complex.ofReal_im _); exact hz Complex.zero_im]
/-- No negative real number belongs to `borgSpectrumSet lam`. -/
theorem ofReal_notMem_borgSpectrumSet_of_neg (lam : ℕ → ℝ) {x : ℝ} (hx : x < 0) :
    (x : ℂ) ∉ borgSpectrumSet lam := by
  rw [mem_borgSpectrumSet_iff]; rintro (⟨k, hk⟩ | h0)
  · linarith [sq_nonneg (lam k), Complex.ofReal_injective hk]
  · exact hx.ne (Complex.ofReal_eq_zero.mp h0)
private lemma exists_ball_isolates_of_strictAnti_pos {b : ℕ → ℝ}
    (hb : StrictAnti fun n : ℕ ↦ b n ^ 2) (hpos : ∀ n : ℕ, 0 < b n ^ 2) (k : ℕ) :
    ∃ r > 0, ∀ z ∈ Metric.ball (b k ^ 2 : ℂ) r, z ≠ (b k ^ 2 : ℂ) → z ∉ borgSpectrumSet b := by
  rw [← Complex.ofReal_pow]; have hns : ∀ x y : ℝ, ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := fun x y ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let r := if k = 0 then b 0 ^ 2 - b 1 ^ 2
    else min (b (k - 1) ^ 2 - b k ^ 2) (b k ^ 2 - b (k + 1) ^ 2)
  have hr : 0 < r := by
    dsimp [r]; split_ifs with hk0
    · exact sub_pos.mpr (hb Nat.zero_lt_one)
    · exact lt_min (sub_pos.mpr (hb (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)))
        (sub_pos.mpr (hb (Nat.lt_succ_self k)))
  have hr_succ : r ≤ b k ^ 2 - b (k + 1) ^ 2 := by
    dsimp [r]; split_ifs with hk0 <;> [(subst hk0; exact le_rfl); exact min_le_right _ _]
  refine ⟨r, hr, fun z hz hne hmem ↦ ?_⟩; rw [Metric.mem_ball, Complex.dist_eq] at hz
  rcases mem_borgSpectrumSet_iff.mp hmem with ⟨j, rfl⟩ | rfl
  · rcases lt_or_gt_of_ne (fun h : j = k ↦ hne (by subst h; rfl)) with hlt | hgt
    · have hk0 : k ≠ 0 := Nat.ne_of_gt ((Nat.zero_le j).trans_lt hlt)
      have hr_pred : r ≤ b (k - 1) ^ 2 - b k ^ 2 := by
        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]; exact min_le_left _ _
      rw [hns, abs_of_pos (sub_pos.mpr (hb hlt))] at hz
      linarith [hb.antitone (Nat.le_sub_one_of_lt hlt)]
    · rw [hns, abs_of_neg (sub_neg.mpr (hb hgt))] at hz
      linarith [hb.antitone (Nat.succ_le_of_lt hgt)]
  · rw [← Complex.ofReal_zero, hns, abs_of_neg (by linarith [hpos k])] at hz
    linarith [hpos (k + 1)]
/-- Every point `lam k ^ 2` of an intertwining pair is isolated in `borgSpectrumSet lam`. -/
theorem exists_ball_borgSpectrumSet_isolates {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (k : ℕ) : ∃ r > 0, ∀ z ∈ Metric.ball (lam k ^ 2 : ℂ) r,
      z ≠ (lam k ^ 2 : ℂ) → z ∉ borgSpectrumSet lam :=
  exists_ball_isolates_of_strictAnti_pos hinter.strictAnti_sq_lam hinter.sq_lam_pos k
private lemma isClosed_borgSpectrumSet_sdiff_of_strictAnti {b : ℕ → ℝ}
    (hb_tend : Tendsto (fun k : ℕ ↦ b k ^ 2) atTop (𝓝 0))
    (hb_anti : StrictAnti fun n : ℕ ↦ b n ^ 2) (hb_pos : ∀ n : ℕ, 0 < b n ^ 2)
    {c : ℂ} (hc0 : c ≠ 0) : IsClosed (borgSpectrumSet b \ {c}) := by
  by_cases hc : c ∈ borgSpectrumSet b
  · rcases mem_borgSpectrumSet_iff.mp hc with ⟨k, rfl⟩ | rfl; swap; · exact (hc0 rfl).elim
    obtain ⟨r, hr, hiso⟩ := exists_ball_isolates_of_strictAnti_pos hb_anti hb_pos k
    rw [← Complex.ofReal_pow] at hiso; rw [show borgSpectrumSet b \ {((b k ^ 2 : ℝ) : ℂ)} =
        borgSpectrumSet b ∩ (Metric.ball ((b k ^ 2 : ℝ) : ℂ) r)ᶜ by
      ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun ⟨hz, hne⟩ ↦ ⟨hz, fun hb ↦ hiso z hb hne hz⟩,
        fun ⟨hz, hnb⟩ ↦ ⟨hz, fun heq ↦ hnb (heq ▸ Metric.mem_ball_self hr)⟩⟩]
    exact (isClosed_borgSpectrumSet hb_tend).inter Metric.isOpen_ball.isClosed_compl
  · rw [sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hc)]
    exact isClosed_borgSpectrumSet hb_tend
/-! ### Finite and infinite spectral products and uniform convergence on compacts -/
/-- Partial product $\Phi_N(z) = \prod_{k=0}^{N-1} \frac{z - \mu_k^2}{z - \lambda_k^2}$. -/
def borgPhiPartial (lam μ : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range N, ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ)))
theorem borgPhiPartial_def (lam μ : ℕ → ℝ) : borgPhiPartial lam μ =
    fun N z ↦ ∏ k ∈ Finset.range N, ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))) := by rfl
@[simp, grind =] theorem borgPhiPartial_apply (lam μ : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    borgPhiPartial lam μ N z =
      ∏ k ∈ Finset.range N, ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))) := by rfl
/-- Infinite spectral product $\Phi(z) = \prod_{k \ge 0} \frac{z - \mu_k^2}{z - \lambda_k^2}$. -/
def borgPhi (lam μ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' k : ℕ, ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ)))
theorem borgPhi_def (lam μ : ℕ → ℝ) : borgPhi lam μ =
    fun z ↦ ∏' k : ℕ, ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))) := by rfl
@[simp, grind =] theorem borgPhi_apply (lam μ : ℕ → ℝ) (z : ℂ) : borgPhi lam μ z =
    ∏' k : ℕ, ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))) := by rfl
private lemma factor_eq_one_add {a b z : ℂ} (hz : z - a ≠ 0) :
    (z - b) / (z - a) = 1 + (a - b) / (z - a) := by rw [one_add_div hz]; ring_nf
private lemma norm_borgSub_le {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) {j : ℕ} (hd : δ ≤ ‖z - (lam j ^ 2 : ℂ)‖) :
    ‖((lam j ^ 2 : ℂ) - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ))‖ ≤ δ⁻¹ * (lam j ^ 2 - μ j ^ 2) := by
  have hnum : ‖((lam j ^ 2 : ℂ) - (μ j ^ 2 : ℂ))‖ = lam j ^ 2 - μ j ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hinter.sq_mu_lt_sq_lam j))]
  rw [norm_div, hnum, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam j).le) hδ hd
private lemma borgFiltered_props {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (p : ℕ → Prop) [DecidablePred p] {S : Set ℂ} (hS : IsClosed S) (h0S : (0 : ℂ) ∈ S)
    (hmemS : ∀ j : ℕ, p j → (lam j ^ 2 : ℂ) ∈ S) {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ Sᶜ) :
    HasProdUniformlyOn (fun j z ↦ if p j then (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else 1)
      (fun z ↦ ∏' j : ℕ, if p j then (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else 1) K ∧
    ∀ z ∈ K, (∀ j : ℕ, p j → z ≠ (μ j ^ 2 : ℂ)) →
      (∏' j : ℕ, if p j then (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else 1) ≠ 0 := by
  obtain ⟨δ, hδ, hdist⟩ : ∃ δ > 0, ∀ z ∈ K, ∀ w ∈ S, δ ≤ ‖z - w‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne; · exact ⟨1, one_pos, by simp⟩
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne
      (Metric.continuous_infDist_pt S).continuousOn
    refine ⟨Metric.infDist z₀ S, (hS.notMem_iff_infDist_pos ⟨0, h0S⟩).mp (hKS hz₀K),
      fun z hz w hw ↦ ?_⟩
    rw [← Complex.dist_eq]; exact (hz₀min hz).trans (Metric.infDist_le_dist_of_mem hw)
  let g : ℕ → ℂ → ℂ := fun j z ↦
    if p j then ((lam j ^ 2 : ℂ) - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else 0
  have hne : ∀ j : ℕ, p j → ∀ z ∈ K, z - (lam j ^ 2 : ℂ) ≠ 0 := fun j hp z hz h0 ↦
    hKS hz (sub_eq_zero.mp h0 ▸ hmemS j hp)
  have hcts : ∀ j : ℕ, ContinuousOn (g j) K := fun j ↦ by
    dsimp [g]; split_ifs with hp
    · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) (hne j hp)
    · exact continuousOn_const
  have hbd : ∀ j : ℕ, ∀ z ∈ K, ‖g j z‖ ≤ δ⁻¹ * (lam j ^ 2 - μ j ^ 2) := fun j z hz ↦ by
    dsimp [g]; split_ifs with hp
    · exact norm_borgSub_le hinter hδ (hdist z hz _ (hmemS j hp))
    · rw [norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr (hinter.sq_mu_lt_sq_lam j).le)
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK
    (hinter.summable_sq_lam_sub_sq_mu.mul_left δ⁻¹) (Filter.Eventually.of_forall hbd) hcts
  have heq : ∀ j : ℕ, ∀ z ∈ K,
      1 + g j z = if p j then (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else 1 := fun j z hz ↦ by
    dsimp [g]; split_ifs with hp <;> [exact (factor_eq_one_add (hne j hp z hz)).symm; simp]
  refine ⟨(hprod.congr (Filter.Eventually.of_forall fun s z hz ↦
    Finset.prod_congr rfl fun j _ ↦ heq j z hz)).congr_right fun z hz ↦
    tprod_congr fun j ↦ heq j z hz, fun z hz hmu ↦ ?_⟩
  rw [tprod_congr fun j ↦ (heq j z hz).symm]; refine tprod_one_add_ne_zero_of_summable (fun j ↦ ?_)
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hbd j z hz)
      (hinter.summable_sq_lam_sub_sq_mu.mul_left δ⁻¹))
  rw [heq j z hz]; split_ifs with hp
  · exact div_ne_zero (sub_ne_zero.mpr (hmu j hp)) (hne j hp z hz)
  · exact one_ne_zero
private lemma hasProdUniformlyOn_borgPhi_compact {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ (borgSpectrumSet lam)ᶜ) :
    HasProdUniformlyOn (fun k z ↦ (z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ)))
      (borgPhi lam μ) K := by
  simpa only [↓reduceIte, borgPhi_def] using (borgFiltered_props hinter (fun _ ↦ True)
    (isClosed_borgSpectrumSet hlam) (zero_mem_borgSpectrumSet lam)
    (fun j _ ↦ cast_lam_sq_mem lam j) hK hKsub).1
/-- On every compact subset `K ⊆ (borgSpectrumSet lam)ᶜ`, the partial products `borgPhiPartial`
converge uniformly to `borgPhi`. -/
theorem tendstoUniformlyOn_borgPhiPartial {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ (borgSpectrumSet lam)ᶜ) :
    TendstoUniformlyOn (borgPhiPartial lam μ) (borgPhi lam μ) atTop K :=
  (hasProdUniformlyOn_borgPhi_compact hinter hlam hK hKsub).tendstoUniformlyOn_finsetRange
/-- At every `z ∈ (borgSpectrumSet lam)ᶜ`, the spectral infinite product converges unconditionally
to `borgPhi lam μ z`. -/
theorem hasProd_borgPhi {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ} (hz : z ∈ (borgSpectrumSet lam)ᶜ) :
    HasProd (fun k : ℕ ↦ (z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))) (borgPhi lam μ z) :=
  (hasProdUniformlyOn_borgPhi_compact hinter hlam isCompact_singleton
    (Set.singleton_subset_iff.mpr hz)).hasProd (Set.mem_singleton z)
/-- Pointwise sequential convergence of `borgPhiPartial` to `borgPhi` off `borgSpectrumSet lam`. -/
theorem tendsto_borgPhiPartial {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ} (hz : z ∈ (borgSpectrumSet lam)ᶜ) :
    Tendsto (fun N : ℕ ↦ borgPhiPartial lam μ N z) atTop (𝓝 (borgPhi lam μ z)) :=
  (tendstoUniformlyOn_borgPhiPartial hinter hlam isCompact_singleton
    (Set.singleton_subset_iff.mpr hz)).tendsto_at (Set.mem_singleton z)
/-- The spectral product `borgPhi lam μ` is complex-differentiable on `(borgSpectrumSet lam)ᶜ`. -/
theorem differentiableOn_borgPhi {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    DifferentiableOn ℂ (borgPhi lam μ) (borgSpectrumSet lam)ᶜ := by
  have hloc := hasProdLocallyUniformlyOn_of_forall_compact (isOpen_compl_borgSpectrumSet hlam)
    fun _ hKsub hK ↦ hasProdUniformlyOn_borgPhi_compact hinter hlam hK hKsub
  refine hloc.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
    (Filter.Eventually.of_forall fun N ↦ DifferentiableOn.fun_finsetProd fun k _ ↦ ?_)
    (isOpen_compl_borgSpectrumSet hlam)
  exact (differentiableOn_id.sub (differentiableOn_const _)).div
    (differentiableOn_id.sub (differentiableOn_const _)) fun z hz h0 ↦
    hz (by rw [sub_eq_zero.mp h0]; exact cast_lam_sq_mem lam k)
private lemma norm_le_sq_lam_zero_of_mem_spectrum {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) {z : ℂ}
    (hz : z ∈ borgSpectrumSet lam ∪ borgSpectrumSet μ) : ‖z‖ ≤ lam 0 ^ 2 := by
  rcases hz with hzl | hzm
  · rcases mem_borgSpectrumSet_iff.mp hzl with ⟨k, rfl⟩ | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hinter.sq_lam_pos k)]
      exact hinter.strictAnti_sq_lam.antitone (Nat.zero_le k)
    · simp [(hinter.sq_lam_pos 0).le]
  · rcases mem_borgSpectrumSet_iff.mp hzm with ⟨k, rfl⟩ | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hinter.sq_mu_pos k)]
      exact (hinter.sq_mu_lt_sq_lam k).le.trans (hinter.strictAnti_sq_lam.antitone (Nat.zero_le k))
    · simp [(hinter.sq_lam_pos 0).le]
/-- The spectral product `borgPhi lam μ z` tends to `1` as `z → ∞`. -/
theorem tendsto_borgPhi_cobounded {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    Tendsto (borgPhi lam μ) (Bornology.cobounded ℂ) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun z : ℂ ↦ Real.exp (2 * lam 0 ^ 2 / ‖z‖) - 1)
      (Bornology.cobounded ℂ) (𝓝 0) := by simpa using ((Real.continuous_exp.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop)).sub_const 1
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2 * lam 0 ^ 2)] with z hz
  have hzpos : 0 < ‖z‖ := by linarith [hinter.sq_lam_pos 0]
  have hzmem : z ∈ (borgSpectrumSet lam)ᶜ := fun hm ↦ by
    linarith [norm_le_sq_lam_zero_of_mem_spectrum hinter (Or.inl hm), hinter.sq_lam_pos 0]
  let g : ℕ → ℂ := fun k ↦ ((lam k ^ 2 : ℂ) - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))
  have hg_bound : ∀ k : ℕ, ‖g k‖ ≤ (2 / ‖z‖) * (lam k ^ 2 - μ k ^ 2) := fun k ↦ by
    have hb := norm_borgSub_le hinter (z := z) (half_pos hzpos) (j := k) (by
      linarith [norm_sub_norm_le z (lam k ^ 2 : ℂ),
        norm_le_sq_lam_zero_of_mem_spectrum hinter (Or.inl (cast_lam_sq_mem lam k))])
    rwa [inv_div] at hb
  refine le_of_tendsto (((tendsto_borgPhiPartial hinter hlam hzmem).sub_const 1).norm)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  rw [show borgPhiPartial lam μ N z = ∏ k ∈ Finset.range N, (1 + g k) from
    Finset.prod_congr rfl fun k _ ↦ factor_eq_one_add fun h0 ↦
      hzmem (by rw [sub_eq_zero.mp h0]; exact cast_lam_sq_mem lam k)]
  refine (Finset.norm_prod_one_add_sub_one_le (Finset.range N) g).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  calc ∑ k ∈ Finset.range N, ‖g k‖ ≤ (2 / ‖z‖) * ∑ k ∈ Finset.range N, (lam k ^ 2 - μ k ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hg_bound k
    _ ≤ (2 / ‖z‖) * lam 0 ^ 2 :=
        mul_le_mul_of_nonneg_left (hinter.sum_range_sq_lam_sub_sq_mu_le N) (by positivity)
    _ = 2 * lam 0 ^ 2 / ‖z‖ := by ring
/-! ### Herglotz (Nevanlinna) functions on the upper half-plane -/
/-- A function `f : ℂ → ℂ` is *Herglotz* (or *Nevanlinna*) on the upper half-plane
$\mathbb{C}_+ = \{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$ if it is holomorphic on $\mathbb{C}_+$
and satisfies $\mathrm{Im}\, f(z) \ge 0$ for all $z \in \mathbb{C}_+$. -/
def IsHerglotzUpperHalfPlane (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im
theorem isHerglotzUpperHalfPlane_def (f : ℂ → ℂ) : IsHerglotzUpperHalfPlane f =
    (DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im) := by rfl
@[simp, grind =] theorem isHerglotzUpperHalfPlane_iff {f : ℂ → ℂ} : IsHerglotzUpperHalfPlane f ↔
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im := by rfl

/-- Any non-constant Herglotz function on the upper half-plane has $\mathrm{Im}\, f(z) > 0$. -/
theorem IsHerglotzUpperHalfPlane.im_pos_of_not_const {f : ℂ → ℂ} (hf : IsHerglotzUpperHalfPlane f)
    (hnc : ¬ ∀ z₁ z₂ : ℂ, 0 < z₁.im → 0 < z₂.im → f z₁ = f z₂) {z : ℂ} (hz : 0 < z.im) :
    0 < (f z).im := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  rcases (hf.1.analyticOnNhd hU_open).is_constant_or_isOpen
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected with ⟨c, hc⟩ | hopen
  · exact False.elim (hnc fun z₁ z₂ hz₁ hz₂ ↦ (hc z₁ hz₁).trans (hc z₂ hz₂).symm)
  · by_contra hle; have him0 : (f z).im = 0 := le_antisymm (not_lt.mp hle) (hf.2 z hz)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen U Subset.rfl hU_open) (f z) ⟨z, hz, rfl⟩
    let w : ℂ := f z - ((ε / 2 : ℝ) : ℂ) * Complex.I
    obtain ⟨z', hz', hfz'⟩ := hball (show w ∈ Metric.ball (f z) ε by
      rw [Metric.mem_ball, Complex.dist_eq, show w - f z = -(((ε / 2 : ℝ) : ℂ) * Complex.I) by
        simp [w], norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]; linarith)
    have him_w : w.im = -ε / 2 := by simp [w, him0]; ring
    linarith [hf.2 z' hz', congrArg Complex.im hfz']

/-! ### Analytic characterization and uniqueness of $\Phi$ -/

/-- Analytic characterization of $\Phi$ on $\mathbb{C} \setminus \sigma$: holomorphicity off
`borgSpectrumSet lam`, conjugate symmetry, simple poles at $\lambda_k^2$ and simple zeros solely at
$\mu_k^2$, limit $1$ at $\infty$, and $-\Phi$ Herglotz with strict negative imaginary part on
$\mathbb{C}_+$. -/
def HasBorgPhiProperties (lam μ : ℕ → ℝ) (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ (borgSpectrumSet lam)ᶜ ∧
  (∀ z ∈ (borgSpectrumSet lam)ᶜ, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) ∧
  ((∀ k : ℕ, ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun z : ℂ ↦ (z - (lam k ^ 2 : ℂ)) * Φ z) (𝓝[≠] (lam k ^ 2 : ℂ)) (𝓝 c)) ∧
    (∀ z ∈ (borgSpectrumSet lam)ᶜ, Φ z = 0 ↔ ∃ k : ℕ, z = (μ k ^ 2 : ℂ)) ∧
    (∀ k : ℕ, deriv Φ (μ k ^ 2 : ℂ) ≠ 0)) ∧ Tendsto Φ (Bornology.cobounded ℂ) (𝓝 1) ∧
  (IsHerglotzUpperHalfPlane (fun z ↦ -Φ z) ∧ ∀ z : ℂ, 0 < z.im → (Φ z).im < 0)
theorem hasBorgPhiProperties_def (lam μ : ℕ → ℝ) (Φ : ℂ → ℂ) :
    HasBorgPhiProperties lam μ Φ = (DifferentiableOn ℂ Φ (borgSpectrumSet lam)ᶜ ∧
      (∀ z ∈ (borgSpectrumSet lam)ᶜ, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) ∧
      ((∀ k : ℕ, ∃ c : ℂ, c ≠ 0 ∧
          Tendsto (fun z : ℂ ↦ (z - (lam k ^ 2 : ℂ)) * Φ z) (𝓝[≠] (lam k ^ 2 : ℂ)) (𝓝 c)) ∧
        (∀ z ∈ (borgSpectrumSet lam)ᶜ, Φ z = 0 ↔ ∃ k : ℕ, z = (μ k ^ 2 : ℂ)) ∧
        (∀ k : ℕ, deriv Φ (μ k ^ 2 : ℂ) ≠ 0)) ∧ Tendsto Φ (Bornology.cobounded ℂ) (𝓝 1) ∧
      (IsHerglotzUpperHalfPlane (fun z ↦ -Φ z) ∧ ∀ z : ℂ, 0 < z.im → (Φ z).im < 0)) := by rfl
@[simp, grind =] theorem hasBorgPhiProperties_iff {lam μ : ℕ → ℝ} {Φ : ℂ → ℂ} :
    HasBorgPhiProperties lam μ Φ ↔ DifferentiableOn ℂ Φ (borgSpectrumSet lam)ᶜ ∧
      (∀ z ∈ (borgSpectrumSet lam)ᶜ, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) ∧
      ((∀ k : ℕ, ∃ c : ℂ, c ≠ 0 ∧
          Tendsto (fun z : ℂ ↦ (z - (lam k ^ 2 : ℂ)) * Φ z) (𝓝[≠] (lam k ^ 2 : ℂ)) (𝓝 c)) ∧
        (∀ z ∈ (borgSpectrumSet lam)ᶜ, Φ z = 0 ↔ ∃ k : ℕ, z = (μ k ^ 2 : ℂ)) ∧
        (∀ k : ℕ, deriv Φ (μ k ^ 2 : ℂ) ≠ 0)) ∧ Tendsto Φ (Bornology.cobounded ℂ) (𝓝 1) ∧
      (IsHerglotzUpperHalfPlane (fun z ↦ -Φ z) ∧ ∀ z : ℂ, 0 < z.im → (Φ z).im < 0) := by rfl

/-- Any function satisfying `HasBorgPhiProperties` is real-valued on $\mathbb{R} \setminus \sigma$.
-/
theorem HasBorgPhiProperties.im_ofReal_eq_zero {lam μ : ℕ → ℝ} {Φ : ℂ → ℂ}
    (hΦ : HasBorgPhiProperties lam μ Φ) {x : ℝ} (hx : (x : ℂ) ∉ borgSpectrumSet lam) :
    (Φ (x : ℂ)).im = 0 := by
  have hconj := hΦ.2.1 (x : ℂ) hx
  rw [Complex.conj_ofReal] at hconj; exact Complex.conj_eq_iff_im.mp hconj.symm

section PrivateHelpers
variable {lam μ : ℕ → ℝ}
private def borgPhiOmit (lam μ : ℕ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, if j ≠ k then (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else 1
private lemma cast_lam_sq_inj (hinter : IsIntertwiningPair lam μ) {j k : ℕ}
    (h : (lam j ^ 2 : ℂ) = (lam k ^ 2 : ℂ)) : j = k := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at h
  exact hinter.injective_sq_lam (Complex.ofReal_injective h)
private lemma isClosed_borgSpectrumSet_diff_lam (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) (k : ℕ) :
    IsClosed (borgSpectrumSet lam \ {(lam k ^ 2 : ℂ)}) :=
  isClosed_borgSpectrumSet_sdiff_of_strictAnti hlam hinter.strictAnti_sq_lam hinter.sq_lam_pos
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hinter.lam_ne_zero k)))
private lemma zero_mem_borgSpectrumSet_diff_lam (hinter : IsIntertwiningPair lam μ) (k : ℕ) :
    (0 : ℂ) ∈ borgSpectrumSet lam \ {(lam k ^ 2 : ℂ)} :=
  ⟨zero_mem_borgSpectrumSet lam, fun h0 ↦ pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr (hinter.lam_ne_zero k)) (Set.mem_singleton_iff.mp h0).symm⟩
private lemma hasProdLocallyUniformlyOn_borgPhiOmit (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) (k : ℕ) : HasProdLocallyUniformlyOn
      (fun j z ↦ if j ≠ k then (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else 1)
      (borgPhiOmit lam μ k) (borgSpectrumSet lam \ {(lam k ^ 2 : ℂ)})ᶜ :=
  hasProdLocallyUniformlyOn_of_forall_compact
    (isClosed_borgSpectrumSet_diff_lam hinter hlam k).isOpen_compl fun _ hKS hK ↦
    (borgFiltered_props hinter (· ≠ k) (isClosed_borgSpectrumSet_diff_lam hinter hlam k)
      (zero_mem_borgSpectrumSet_diff_lam hinter k)
      (fun j hjk ↦ ⟨cast_lam_sq_mem lam j, fun heq ↦ hjk (cast_lam_sq_inj hinter heq)⟩) hK hKS).1
private lemma differentiableOn_borgPhiOmit (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) (k : ℕ) :
    DifferentiableOn ℂ (borgPhiOmit lam μ k) (borgSpectrumSet lam \ {(lam k ^ 2 : ℂ)})ᶜ := by
  refine (hasProdLocallyUniformlyOn_borgPhiOmit hinter hlam
      k).tendstoLocallyUniformlyOn_finsetRange.differentiableOn
    (Filter.Eventually.of_forall fun N ↦ DifferentiableOn.fun_finsetProd fun j _ ↦ ?_)
    (isClosed_borgSpectrumSet_diff_lam hinter hlam k).isOpen_compl
  by_cases hjk : j ≠ k
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hjk).elim]
    exact (differentiableOn_id.sub (differentiableOn_const _)).div
      (differentiableOn_id.sub (differentiableOn_const _)) fun z hz h0 ↦
      hz ⟨by rw [sub_eq_zero.mp h0]; exact cast_lam_sq_mem lam j,
        fun heq ↦ hjk (cast_lam_sq_inj hinter ((sub_eq_zero.mp h0).symm.trans heq))⟩
  · simp [hjk, differentiableOn_const]
private lemma borgPhiOmit_ne_zero (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) (k : ℕ) {z : ℂ}
    (hz : z ∈ (borgSpectrumSet lam \ {(lam k ^ 2 : ℂ)})ᶜ)
    (hmu : ∀ j : ℕ, j ≠ k → z ≠ (μ j ^ 2 : ℂ)) : borgPhiOmit lam μ k z ≠ 0 :=
  (borgFiltered_props hinter (· ≠ k) (isClosed_borgSpectrumSet_diff_lam hinter hlam k)
    (zero_mem_borgSpectrumSet_diff_lam hinter k)
    (fun j hjk ↦ ⟨cast_lam_sq_mem lam j, fun heq ↦ hjk (cast_lam_sq_inj hinter heq)⟩)
    isCompact_singleton (Set.singleton_subset_iff.mpr hz)).2 z (Set.mem_singleton z) hmu
private lemma borgPhi_eq_mul_borgPhiOmit (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) (k : ℕ) {z : ℂ}
    (hz : z ∈ (borgSpectrumSet lam)ᶜ) :
    borgPhi lam μ z = ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))) * borgPhiOmit lam μ k z := by
  have homit := (hasProdLocallyUniformlyOn_borgPhiOmit hinter hlam k).hasProd fun h ↦ hz h.1
  refine tendsto_nhds_unique (hasProd_borgPhi hinter hlam hz)
    ((tendsto_const_nhds.mul homit).congr' ?_)
  filter_upwards [Filter.eventually_atTop.mpr ⟨{k}, fun s hs ↦ hs (Finset.mem_singleton_self k)⟩]
    with s hks
  have h1 := Finset.mul_prod_erase s (fun j ↦ (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ))) hks
  have h2 := Finset.mul_prod_erase s
    (fun j ↦ if j ≠ k then (z - (μ j ^ 2 : ℂ)) / (z - (lam j ^ 2 : ℂ)) else (1 : ℂ)) hks
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, one_mul] at h2; rw [← h1, ← h2]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦
    ite_eq_left_iff.mpr fun hjk ↦ (hjk (Finset.ne_of_mem_erase hj)).elim
private lemma sub_ofReal_eq_norm_mul_cexp_arctan {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    z - (t : ℂ) = (‖z - (t : ℂ)‖ : ℂ) *
      Complex.exp (Complex.I * ((Real.pi / 2 - Real.arctan ((z.re - t) / z.im) : ℝ) : ℂ)) := by
  let u : ℝ := (z.re - t) / z.im; have hre : z.re - t = u * z.im := (div_mul_cancel₀ _ hz.ne').symm
  have hsqrt : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hnorm : ‖z - (t : ℂ)‖ = z.im * Real.sqrt (1 + u ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [← sq, ← sq, show (z.re - t) ^ 2 + z.im ^ 2 = z.im ^ 2 * (1 + u ^ 2) by rw [hre]; ring,
      Real.sqrt_mul (sq_nonneg z.im), Real.sqrt_sq hz.le]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ)) =
      ((u / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) +
        ((1 / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
  apply Complex.ext <;> rw [hnorm, hexp] <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  · rw [hre]; field_simp [hsqrt]; ring
  · field_simp [hsqrt]; ring
private lemma borgPhi_im_neg_of_im_pos (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {z : ℂ} (hz : 0 < z.im) :
    (borgPhi lam μ z).im < 0 := by
  have hzmem : z ∈ (borgSpectrumSet lam)ᶜ := notMem_borgSpectrumSet_of_im_ne_zero lam hz.ne'
  let θ : ℝ → ℝ := fun t ↦ Real.pi / 2 - Real.arctan ((z.re - t) / z.im)
  have hθ_mono : StrictMono θ := fun t₁ t₂ ht ↦
    sub_lt_sub_left (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hz)) _
  let α : ℕ → ℝ := fun k ↦ θ (lam k ^ 2) - θ (μ k ^ 2)
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ sub_pos.mpr (hθ_mono (hinter.sq_mu_lt_sq_lam k))
  have hα_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, α k ≤ θ (lam 0 ^ 2) - θ 0 := fun N ↦
    (Finset.sum_le_sum fun k _ ↦ sub_le_sub_left (hθ_mono (hinter.sq_lam_succ_lt_sq_mu k)).le
      _).trans ((Finset.sum_range_sub' (fun k ↦ θ (lam k ^ 2)) N).trans_le
        (sub_le_sub_left (hθ_mono (hinter.sq_lam_pos N)).le _))
  have hα_summable : Summable α := summable_of_sum_range_le (fun k ↦ (hα_pos k).le) hα_sum_le
  let A : ℝ := ∑' k : ℕ, α k
  have hA_pos : 0 < A := (hα_pos 0).trans_le <| by
    simpa using hα_summable.sum_le_tsum (Finset.range 1) fun k _ ↦ (hα_pos k).le
  have hA_lt_pi : A < Real.pi := by
    linarith [hα_summable.tsum_le_of_sum_range_le hα_sum_le,
      Real.neg_pi_div_two_lt_arctan ((z.re - lam 0 ^ 2) / z.im),
      Real.arctan_lt_pi_div_two ((z.re - 0) / z.im)]
  have hpart_polar : ∀ N : ℕ, borgPhiPartial lam μ N z = (‖borgPhiPartial lam μ N z‖ : ℂ) *
      Complex.exp (-Complex.I * ((∑ k ∈ Finset.range N, α k : ℝ) : ℂ)) := fun N ↦ by
    have hfac : ∀ k : ℕ, (z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ)) =
        ((‖z - (μ k ^ 2 : ℂ)‖ / ‖z - (lam k ^ 2 : ℂ)‖ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (α k : ℂ)) := fun k ↦ by
      rw [← Complex.ofReal_pow (μ k) 2, ← Complex.ofReal_pow (lam k) 2]
      conv_lhs => rw [sub_ofReal_eq_norm_mul_cexp_arctan hz (μ k ^ 2),
        sub_ofReal_eq_norm_mul_cexp_arctan hz (lam k ^ 2)]
      rw [mul_div_mul_comm, ← Complex.ofReal_div, ← Complex.exp_sub]
      congr 2; simp only [α, θ, Complex.ofReal_sub]; ring
    rw [show ‖borgPhiPartial lam μ N z‖ =
        ∏ k ∈ Finset.range N, (‖z - (μ k ^ 2 : ℂ)‖ / ‖z - (lam k ^ 2 : ℂ)‖) by
      rw [borgPhiPartial_apply, norm_prod]; exact Finset.prod_congr rfl fun k _ ↦ norm_div _ _,
      borgPhiPartial_apply, Finset.prod_congr rfl fun k _ ↦ hfac k,
      Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum]
    congr 2; rw [Complex.ofReal_sum, Finset.mul_sum]
  have hPhi_eq : borgPhi lam μ z = (‖borgPhi lam μ z‖ : ℂ) * Complex.exp (-Complex.I * (A : ℂ)) :=
    tendsto_nhds_unique ((tendsto_borgPhiPartial hinter hlam hzmem).congr hpart_polar)
      (((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_borgPhiPartial hinter hlam hzmem).norm).mul
        ((Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
          ((Complex.continuous_ofReal.tendsto A).comp hα_summable.hasSum.tendsto_sum_nat))))
  have hPhi_ne : borgPhi lam μ z ≠ 0 := by
    simpa only [↓reduceIte, borgPhi_apply] using (borgFiltered_props hinter (fun _ ↦ True)
      (isClosed_borgSpectrumSet hlam) (zero_mem_borgSpectrumSet lam)
      (fun j _ ↦ cast_lam_sq_mem lam j) isCompact_singleton
      (Set.singleton_subset_iff.mpr hzmem)).2 z (Set.mem_singleton z) fun j _ hzj ↦ by
      rw [← Complex.ofReal_pow] at hzj
      have := congrArg Complex.im hzj; simp only [Complex.ofReal_im] at this; linarith
  rw [hPhi_eq]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    show (Complex.exp (-Complex.I * (A : ℂ))).im = -Real.sin A by
      rw [Complex.exp_im]; simp [Real.sin_neg]]
  exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hPhi_ne)
    (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt_pi))
end PrivateHelpers

/-- The spectral infinite product `borgPhi lam μ` satisfies `HasBorgPhiProperties`. -/
theorem hasBorgPhiProperties_borgPhi {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) :
    HasBorgPhiProperties lam μ (borgPhi lam μ) := by
  refine ⟨differentiableOn_borgPhi hinter hlam, ?_, ⟨?_, ?_, ?_⟩,
    tendsto_borgPhi_cobounded hinter hlam, ⟨?_, fun z hz ↦ borgPhi_im_neg_of_im_pos hinter hlam hz⟩⟩
  · intro z hz; have hzc : starRingEnd ℂ z ∈ (borgSpectrumSet lam)ᶜ := fun hmem ↦ hz <| by
      rcases mem_borgSpectrumSet_iff.mp hmem with ⟨k, hk⟩ | h0
      · have := congrArg (starRingEnd ℂ) hk
        simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal] at this
        exact this ▸ sq_lam_mem_borgSpectrumSet lam k
      · exact (show z = 0 by simpa using congrArg (starRingEnd ℂ) h0) ▸ zero_mem_borgSpectrumSet lam
    exact tendsto_nhds_unique (tendsto_borgPhiPartial hinter hlam hzc)
      (((Complex.continuous_conj.tendsto _).comp (tendsto_borgPhiPartial hinter hlam hz)).congr
        fun N ↦ by simp [borgPhiPartial_apply])
  · intro k; let w : ℂ := (lam k ^ 2 : ℂ)
    have hwU : w ∈ (borgSpectrumSet lam \ {w})ᶜ := fun h ↦ h.2 rfl
    have hU_open := (isClosed_borgSpectrumSet_diff_lam hinter hlam k).isOpen_compl
    have homit_cont := ((differentiableOn_borgPhiOmit hinter hlam k).differentiableAt
      (hU_open.mem_nhds hwU)).continuousAt
    have hw_ne_mu : ∀ j : ℕ, w ≠ (μ j ^ 2 : ℂ) := fun j hj ↦ by
      dsimp [w] at hj; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at hj
      exact hinter.sq_lam_ne_sq_mu k j (Complex.ofReal_injective hj)
    refine ⟨(w - (μ k ^ 2 : ℂ)) * borgPhiOmit lam μ k w, mul_ne_zero (sub_ne_zero.mpr (hw_ne_mu k))
      (borgPhiOmit_ne_zero hinter hlam k hwU fun j _ ↦ hw_ne_mu j),
      (((continuousAt_id.sub continuousAt_const).mul homit_cont).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hwU), self_mem_nhdsWithin] with z hzU hne
    rw [borgPhi_eq_mul_borgPhiOmit hinter hlam k (fun hm ↦ hzU ⟨hm, hne⟩)]
    have hzne : z - w ≠ 0 := sub_ne_zero.mpr hne; dsimp [w] at hzne ⊢; field_simp [hzne]
  · intro z hz; refine ⟨fun h0 ↦ ?_, fun ⟨k, hzk⟩ ↦ by
      subst hzk; rw [borgPhi_eq_mul_borgPhiOmit hinter hlam k hz]; simp⟩
    by_contra! hall; have hne : borgPhi lam μ z ≠ 0 := by
      simpa only [↓reduceIte, borgPhi_apply] using (borgFiltered_props hinter (fun _ ↦ True)
        (isClosed_borgSpectrumSet hlam) (zero_mem_borgSpectrumSet lam)
        (fun j _ ↦ cast_lam_sq_mem lam j) isCompact_singleton
        (Set.singleton_subset_iff.mpr hz)).2 z (Set.mem_singleton z) fun j _ ↦ hall j
    exact hne h0
  · intro k; let w : ℂ := (μ k ^ 2 : ℂ)
    have hw_compl : w ∈ (borgSpectrumSet lam)ᶜ := cast_mu_sq_notMem hinter k
    have hwU : w ∈ (borgSpectrumSet lam \ {(lam k ^ 2 : ℂ)})ᶜ := fun h ↦ hw_compl h.1
    have homit_diff := (differentiableOn_borgPhiOmit hinter hlam k).differentiableAt
      ((isClosed_borgSpectrumSet_diff_lam hinter hlam k).isOpen_compl.mem_nhds hwU)
    have hden_ne : w - (lam k ^ 2 : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      dsimp [w] at heq; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at heq
      exact hinter.sq_lam_ne_sq_mu k k (Complex.ofReal_injective heq).symm
    let g : ℂ → ℂ := fun z ↦ borgPhiOmit lam μ k z / (z - (lam k ^ 2 : ℂ))
    have hg_diff := homit_diff.div (differentiableAt_id.sub (differentiableAt_const _)) hden_ne
    have hraw : HasDerivAt (fun z : ℂ ↦ (z - w) * g z) (1 * g w + (w - w) * deriv g w) w :=
      ((hasDerivAt_id w).sub_const w).mul hg_diff.hasDerivAt
    have hderiv_prod : HasDerivAt (fun z : ℂ ↦ (z - w) * g z) (g w) w := by
      simpa only [one_mul, sub_self, zero_mul, add_zero] using hraw
    have hev : borgPhi lam μ =ᶠ[𝓝 w] fun z : ℂ ↦ (z - w) * g z := by
      filter_upwards [(isOpen_compl_borgSpectrumSet hlam).mem_nhds hw_compl] with z hz
      rw [borgPhi_eq_mul_borgPhiOmit hinter hlam k hz]; dsimp [g, w]; ring
    rw [(hderiv_prod.congr_of_eventuallyEq hev).deriv]
    refine div_ne_zero (borgPhiOmit_ne_zero hinter hlam k hwU fun j hjk hj ↦ hjk ?_) hden_ne
    dsimp [w] at hj; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at hj
    exact hinter.injective_sq_mu (Complex.ofReal_injective hj).symm
  · have hsub : {z : ℂ | 0 < z.im} ⊆ (borgSpectrumSet lam)ᶜ :=
      fun z (hz : 0 < z.im) ↦ notMem_borgSpectrumSet_of_im_ne_zero lam hz.ne'
    refine ⟨((differentiableOn_borgPhi hinter hlam).mono hsub).neg, fun z hz ↦ ?_⟩
    simp only [Complex.neg_im, Left.nonneg_neg_iff]
    exact (borgPhi_im_neg_of_im_pos hinter hlam hz).le
private lemma eq_one_of_slitPlane_cobounded {Ψ : ℂ → ℂ} (hΨ_diff : DifferentiableOn ℂ Ψ {0}ᶜ)
    (hΨ_slit : ∀ z ∈ ({0}ᶜ : Set ℂ), Ψ z ∈ Complex.slitPlane)
    (hΨ_cob : Tendsto Ψ (Bornology.cobounded ℂ) (𝓝 1)) {z : ℂ} (hz0 : z ∈ ({0}ᶜ : Set ℂ)) :
    Ψ z = 1 := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.log (Ψ w) / 2)
  have hg_diff : DifferentiableOn ℂ g {0}ᶜ :=
    Complex.differentiable_exp.comp_differentiableOn ((hΨ_diff.clog hΨ_slit).div_const (2 : ℂ))
  have hg_re_pos : ∀ w ∈ ({0}ᶜ : Set ℂ), 0 < (g w).re := fun w hw0 ↦ by
    have hlt := lt_of_le_of_ne (Complex.arg_le_pi (Ψ w))
      (Complex.slitPlane_arg_ne_pi (hΨ_slit w hw0))
    have hgt := Complex.neg_pi_lt_arg (Ψ w)
    have him : (Complex.log (Ψ w) / 2).im = (Ψ w).arg / 2 := by
      rw [show Complex.log (Ψ w) / 2 = Complex.log (Ψ w) * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
    dsimp [g]; rw [Complex.exp_re, him]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  let h0 : ℂ → ℂ := fun w ↦ (g w + 1)⁻¹
  have hh0_bound : ∀ w ∈ ({0}ᶜ : Set ℂ), ‖h0 w‖ ≤ 1 := fun w hw0 ↦ by
    have hre1 : 1 < (g w + 1).re := by
      simp only [Complex.add_re, Complex.one_re]; linarith [hg_re_pos w hw0]
    dsimp [h0]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hre1.le.trans (Complex.re_le_norm _))
  have hh0_diff : DifferentiableOn ℂ h0 (Set.univ \ {0}) := by
    rw [show (Set.univ \ {0} : Set ℂ) = {0}ᶜ by ext w; simp]
    refine (hg_diff.fun_add (differentiableOn_const 1)).inv fun w hw h0' ↦ ?_
    have hre0 := congrArg Complex.re h0'
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0; linarith [hg_re_pos w hw]
  let h : ℂ → ℂ := Function.update h0 0 (limUnder (𝓝[≠] 0) h0)
  have hh_entire : Differentiable ℂ h := differentiableOn_univ.mp
    (Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem hh0_diff
      ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hh0_bound w hw.2⟩)
  have hh_bdd : Bornology.IsBounded (Set.range h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨max 1 ‖h 0‖, ?_⟩
    rintro _ ⟨w, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hw0 : w = 0 <;> [exact hw0 ▸ le_max_right 1 ‖h 0‖;
      · dsimp [h]; rw [Function.update_of_ne hw0]; exact (hh0_bound w hw0).trans (le_max_left _ _)]
  have hh_const : ∀ w : ℂ, h w = h 1 := fun w ↦ hh_entire.apply_eq_apply_of_bounded hh_bdd w 1
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; norm_num
  have hg_cob : Tendsto g (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp
      (by simpa [Complex.log_one] using (hΨ_cob.clog h1_slit).div_const (2 : ℂ))
  have hh0_cob : Tendsto h0 (Bornology.cobounded ℂ) (𝓝 (2 : ℂ)⁻¹) := by
    simpa [h0, one_add_one_eq_two] using (hg_cob.add_const (1 : ℂ)).inv₀ (by norm_num)
  have hseq_cob : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine Filter.tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) (fun n ↦ ?_)
      tendsto_natCast_atTop_atTop
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hh0_z : h0 z = (2 : ℂ)⁻¹ := by
    have hh1 : h 1 = (2 : ℂ)⁻¹ := tendsto_nhds_unique ((tendsto_const_nhds (x := h 1)).congr
      fun n ↦ (hh_const _).symm.trans (Function.update_of_ne
        (Complex.ofReal_ne_zero.mpr (by positivity)) (limUnder (𝓝[≠] 0) h0) h0))
      (hh0_cob.comp hseq_cob)
    have hc := (hh_const z).trans hh1; dsimp [h] at hc; rwa [Function.update_of_ne hz0] at hc
  have hgz1 : g z = 1 := by linear_combination inv_injective hh0_z
  rw [← show g z ^ 2 = Ψ z by dsimp [g]; rw [← Complex.exp_nat_mul, show (2 : ℕ) *
    (Complex.log (Ψ z) / 2) = Complex.log (Ψ z) by push_cast; ring,
    Complex.exp_log (Complex.slitPlane_ne_zero (hΨ_slit z hz0))], hgz1, one_pow]
/-- Uniqueness of $\Phi$: any function `Φ₁` satisfying `HasBorgPhiProperties lam μ Φ₁` coincides
with `borgPhi lam μ` on `(borgSpectrumSet lam)ᶜ`. -/
theorem eq_borgPhi_of_hasBorgPhiProperties {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto (fun k : ℕ ↦ lam k ^ 2) atTop (𝓝 0)) {Φ₁ : ℂ → ℂ}
    (hΦ₁ : HasBorgPhiProperties lam μ Φ₁) :
    ∀ z ∈ (borgSpectrumSet lam)ᶜ, Φ₁ z = borgPhi lam μ z := by
  classical
  have hΦ₀ := hasBorgPhiProperties_borgPhi hinter hlam
  let S_all : Set ℂ := borgSpectrumSet lam ∪ borgSpectrumSet μ
  have hμ_tend := hinter.tendsto_sq_mu_zero hlam
  have hS_closed := (isClosed_borgSpectrumSet hlam).union (isClosed_borgSpectrumSet hμ_tend)
  have hmem_S_mu : ∀ k : ℕ, (μ k ^ 2 : ℂ) ∈ S_all := fun k ↦ Or.inr (cast_lam_sq_mem μ k)
  let q : ℂ → ℂ := fun z ↦ borgPhi lam μ z / Φ₁ z
  let Ψ : ℂ → ℂ := fun z ↦ if z ∈ S_all then limUnder (𝓝[≠] z) q else q z
  have hΨ_of_notMem : ∀ z, z ∉ S_all → Ψ z = q z := fun z hz ↦
    ite_eq_right_iff.mpr fun h ↦ (hz h).elim
  have hsub_compl : S_allᶜ ⊆ (borgSpectrumSet lam)ᶜ := fun _ hz hm ↦ hz (Or.inl hm)
  have hq_diff : DifferentiableOn ℂ q S_allᶜ :=
    (hΦ₀.1.mono hsub_compl).div (hΦ₁.1.mono hsub_compl) fun z hz h0 ↦ by
      obtain ⟨k, rfl⟩ := (hΦ₁.2.2.1.2.1 z (hsub_compl hz)).mp h0; exact hz (hmem_S_mu k)
  have hq_ne : ∀ z ∈ S_allᶜ, q z ≠ 0 := fun z hz ↦ div_ne_zero
    (fun h0 ↦ by obtain ⟨k, rfl⟩ := (hΦ₀.2.2.1.2.1 z (hsub_compl hz)).mp h0; exact hz (hmem_S_mu k))
    (fun h0 ↦ by obtain ⟨k, rfl⟩ := (hΦ₁.2.2.1.2.1 z (hsub_compl hz)).mp h0; exact hz (hmem_S_mu k))
  have hS_diff_closed : ∀ c : ℂ, c ≠ 0 → IsClosed (S_all \ {c}) := fun c hc0 ↦ by
    rw [Set.union_sdiff_distrib]
    exact (isClosed_borgSpectrumSet_sdiff_of_strictAnti hlam hinter.strictAnti_sq_lam
      hinter.sq_lam_pos hc0).union (isClosed_borgSpectrumSet_sdiff_of_strictAnti hμ_tend
      hinter.strictAnti_sq_mu hinter.sq_mu_pos hc0)
  have hlim_S : ∀ c ∈ S_all, c ≠ 0 → ∃ L : ℂ, L ≠ 0 ∧ Tendsto q (𝓝[≠] c) (𝓝 L) := by
    intro c hcS hc0; rcases hcS with hcl | hcm
    · rcases mem_borgSpectrumSet_iff.mp hcl with ⟨k, rfl⟩ | rfl; swap; · exact (hc0 rfl).elim
      rw [Complex.ofReal_pow]; obtain ⟨c₀, hc₀, ht₀⟩ := hΦ₀.2.2.1.1 k
      obtain ⟨c₁, hc₁, ht₁⟩ := hΦ₁.2.2.1.1 k
      refine ⟨c₀ / c₁, div_ne_zero hc₀ hc₁, (ht₀.div ht₁ hc₁).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_div_mul_left (borgPhi lam μ z) (Φ₁ z) (sub_ne_zero.mpr hz)
    · rcases mem_borgSpectrumSet_iff.mp hcm with ⟨k, rfl⟩ | rfl; swap; · exact (hc0 rfl).elim
      rw [Complex.ofReal_pow]; let w : ℂ := (μ k ^ 2 : ℂ)
      have hw_compl : w ∈ (borgSpectrumSet lam)ᶜ := cast_mu_sq_notMem hinter k
      have hnhds := (isOpen_compl_borgSpectrumSet hlam).mem_nhds hw_compl
      have hsl₀ := hasDerivAt_iff_tendsto_slope.mp (hΦ₀.1.differentiableAt hnhds).hasDerivAt
      have hsl₁ := hasDerivAt_iff_tendsto_slope.mp (hΦ₁.1.differentiableAt hnhds).hasDerivAt
      refine ⟨deriv (borgPhi lam μ) w / deriv Φ₁ w, div_ne_zero (hΦ₀.2.2.1.2.2 k)
        (hΦ₁.2.2.1.2.2 k), (hsl₀.div hsl₁ (hΦ₁.2.2.1.2.2 k)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      change slope (borgPhi lam μ) w z / slope Φ₁ w z = q z
      rw [slope_def_field, slope_def_field, (hΦ₀.2.2.1.2.1 w hw_compl).mpr ⟨k, rfl⟩,
        (hΦ₁.2.2.1.2.1 w hw_compl).mpr ⟨k, rfl⟩, sub_zero, sub_zero]
      exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hz) (borgPhi lam μ z) (Φ₁ z)
  have hΨ_diff_ne : ∀ z ∈ ({0}ᶜ : Set ℂ), DifferentiableAt ℂ Ψ z ∧ Ψ z ≠ 0 := fun z hz0 ↦ by
    by_cases hzS : z ∈ S_all
    · let V : Set ℂ := (S_all \ {z})ᶜ
      have hVnhds : V ∈ 𝓝 z := (hS_diff_closed z hz0).isOpen_compl.mem_nhds fun h ↦ h.2 rfl
      have hVsub : V \ {z} ⊆ S_allᶜ := fun w ⟨hwV, hwz⟩ hwS ↦ hwV ⟨hwS, hwz⟩
      obtain ⟨L, hL0, hlim⟩ := hlim_S z hzS hz0
      have hΨz : Ψ z = L := (ite_eq_left_iff.mpr fun h ↦ (h hzS).elim).trans hlim.limUnder_eq
      have hcont_z : ContinuousAt Ψ z := by
        rw [continuousAt_iff_punctured_nhds, hΨz]; refine hlim.congr' ?_
        filter_upwards [nhdsWithin_le_nhds hVnhds, self_mem_nhdsWithin] with w hw₁ hw₂
        exact (hΨ_of_notMem w (hVsub ⟨hw₁, hw₂⟩)).symm
      exact ⟨((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hVnhds).mp
        ⟨(hq_diff.mono hVsub).congr fun w hw ↦ hΨ_of_notMem w (hVsub hw),
          hcont_z⟩).differentiableAt hVnhds, hΨz ▸ hL0⟩
    · have hnhds := hS_closed.isOpen_compl.mem_nhds hzS
      have hev : Ψ =ᶠ[𝓝 z] q := by filter_upwards [hnhds] with w hw; exact hΨ_of_notMem w hw
      exact ⟨(hq_diff.differentiableAt hnhds).congr_of_eventuallyEq hev,
        by rw [hΨ_of_notMem z hzS]; exact hq_ne z hzS⟩
  have hΨ_diff : DifferentiableOn ℂ Ψ {0}ᶜ := fun z hz ↦ (hΨ_diff_ne z hz).1.differentiableWithinAt
  have hΨ_cobounded : Tendsto Ψ (Bornology.cobounded ℂ) (𝓝 1) := by
    have hq_cob : Tendsto q (Bornology.cobounded ℂ) (𝓝 1) := by
      have hdiv := hΦ₀.2.2.2.1.div hΦ₁.2.2.2.1 one_ne_zero; rwa [div_one] at hdiv
    refine hq_cob.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (lam 0 ^ 2)] with z hz
    exact (hΨ_of_notMem z fun hzS ↦ by
      linarith [norm_le_sq_lam_zero_of_mem_spectrum hinter hzS]).symm
  have hnotMem_S_of_im : ∀ w : ℂ, w.im ≠ 0 → w ∈ S_allᶜ := fun w hw hm ↦
    hm.elim (notMem_borgSpectrumSet_of_im_ne_zero lam hw)
      (notMem_borgSpectrumSet_of_im_ne_zero μ hw)
  have hq_conj : ∀ w ∈ S_allᶜ, q (starRingEnd ℂ w) = starRingEnd ℂ (q w) := fun w hw ↦ by
    dsimp [q]; rw [map_div₀, hΦ₀.2.1 w (hsub_compl hw), hΦ₁.2.1 w (hsub_compl hw)]
  have hΨ_real_im : ∀ x : ℝ, x ≠ 0 → (Ψ (x : ℂ)).im = 0 := fun x hx0 ↦ by
    have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    have hnhds_r : (fun y : ℝ ↦ (y : ℂ)) ⁻¹' (S_all \ {(x : ℂ)})ᶜ ∈ 𝓝 x :=
      ((hS_diff_closed (x : ℂ) hxc0).isOpen_compl.preimage Complex.continuous_ofReal).mem_nhds
        fun h ↦ h.2 rfl
    have ht1 : Tendsto (fun y : ℝ ↦ (Ψ (y : ℂ)).im) (𝓝[≠] x) (𝓝 (Ψ (x : ℂ)).im) :=
      (((Complex.continuous_im.tendsto _).comp ((hΨ_diff_ne (x : ℂ) hxc0
        ).1.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto x)))).mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds hnhds_r, self_mem_nhdsWithin] with y hy₁ hy₂
    have hyS : (y : ℂ) ∉ S_all := fun hm ↦ hy₁ ⟨hm, Complex.ofReal_injective.ne hy₂⟩
    rw [hΨ_of_notMem (y : ℂ) hyS]; have hc := hq_conj (y : ℂ) hyS; rw [Complex.conj_ofReal] at hc
    exact (Complex.conj_eq_iff_im.mp hc.symm).symm
  have hΨ_ray_pos : ∀ ε : ℝ, |ε| = 1 → ∀ t : ℝ, 0 < t → 0 < (Ψ ((ε * t : ℝ) : ℂ)).re := by
    intro ε hε t ht; have hε0 : ε ≠ 0 := fun h0 ↦ by simp [h0] at hε
    have hcont : ContinuousOn (fun s : ℝ ↦ (Ψ ((ε * s : ℝ) : ℂ)).re) (Set.Ioi 0) :=
      Complex.continuous_re.comp_continuousOn (hΨ_diff.continuousOn.comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
        fun s (hs : 0 < s) ↦ Complex.ofReal_ne_zero.mpr (mul_ne_zero hε0 hs.ne'))
    have hne : ∀ s : ℝ, 0 < s → (Ψ ((ε * s : ℝ) : ℂ)).re ≠ 0 := fun s hs hr0 ↦
      (hΨ_diff_ne _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hε0 hs.ne'))).2
        (Complex.ext hr0 (hΨ_real_im _ (mul_ne_zero hε0 hs.ne')))
    have hcob : Tendsto (fun s : ℝ ↦ ((ε * s : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine Filter.tendsto_atTop_mono (f := id) (fun s ↦ ?_) tendsto_id
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul]; exact le_abs_self s
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
      (((Complex.continuous_re.tendsto 1).comp (hΨ_cobounded.comp hcob)).eventually
        (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
    let b := max t (max t₀ 1); by_contra! hle
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioi.intermediate_value₂
      (lt_of_lt_of_le one_pos ((le_max_right t₀ 1).trans (le_max_right t _))) ht
      (continuousOn_const (c := (0 : ℝ))) hcont
      (ht₀ b ((le_max_left t₀ 1).trans (le_max_right t _))).le (lt_of_le_of_ne hle (hne t ht)).le
    exact hne y hy hy0.symm
  have hΨ_slit : ∀ z ∈ ({0}ᶜ : Set ℂ), Ψ z ∈ Complex.slitPlane := fun z hz0 ↦ by
    rw [Complex.mem_slitPlane_iff]; by_cases him : z.im = 0
    · have hzr : z = (z.re : ℂ) := Complex.ext rfl him
      have hre0 : z.re ≠ 0 := fun hr0 ↦ hz0 (hzr.trans (by simp [hr0]))
      refine Or.inl (hzr ▸ ?_); rcases lt_or_gt_of_ne hre0 with hlt | hgt
      · simpa using hΨ_ray_pos (-1) (by norm_num) (-z.re) (neg_pos.mpr hlt)
      · simpa using hΨ_ray_pos 1 (by norm_num) z.re hgt
    · have hz_notS : z ∈ S_allᶜ := hnotMem_S_of_im z him
      have him_upper : ∀ w : ℂ, 0 < w.im → w ∈ S_allᶜ → 0 < (q w).re ∨ (q w).im ≠ 0 := by
        intro w hw hwS; by_contra! hbad
        have hqw_real : q w = ((q w).re : ℂ) := Complex.ext rfl hbad.2
        have hre_neg : (q w).re < 0 := lt_of_le_of_ne hbad.1 fun hr0 ↦
          hq_ne w hwS (hqw_real.trans (by simp [hr0]))
        have hΦ₁_ne : Φ₁ w ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; simp only [Complex.zero_im] at this
          linarith [hΦ₁.2.2.2.2.2 w hw]
        have hmul : borgPhi lam μ w = ((q w).re : ℂ) * Φ₁ w := by
          rw [← hqw_real]; dsimp [q]; exact (div_mul_cancel₀ _ hΦ₁_ne).symm
        have him₀ : (borgPhi lam μ w).im = (q w).re * (Φ₁ w).im := by rw [hmul]; simp
        nlinarith [hΦ₀.2.2.2.2.2 w hw, hΦ₁.2.2.2.2.2 w hw]
      rw [hΨ_of_notMem z hz_notS]; rcases lt_or_gt_of_ne him with hlt | hgt
      · have hconj_im : 0 < (starRingEnd ℂ z).im := by simp [hlt]
        have hup := him_upper (starRingEnd ℂ z) hconj_im (hnotMem_S_of_im _ hconj_im.ne')
        rwa [hq_conj z hz_notS, Complex.conj_re, Complex.conj_im, neg_ne_zero] at hup
      · exact him_upper z hgt hz_notS
  intro z hz; by_cases hzS : z ∈ S_all
  · rcases hzS with hzl | hzm; · exact (hz hzl).elim
    rcases mem_borgSpectrumSet_iff.mp hzm with ⟨k, rfl⟩ | rfl; swap
    · exact (hz (zero_mem_borgSpectrumSet lam)).elim
    rw [Complex.ofReal_pow] at hz ⊢
    rw [(hΦ₁.2.2.1.2.1 _ hz).mpr ⟨k, rfl⟩, (hΦ₀.2.2.1.2.1 _ hz).mpr ⟨k, rfl⟩]
  · have hz0 : z ∈ ({0}ᶜ : Set ℂ) := fun h0 ↦ hz (h0 ▸ zero_mem_borgSpectrumSet lam)
    have hΨz1 := eq_one_of_slitPlane_cobounded hΨ_diff hΨ_slit hΨ_cobounded hz0
    rw [hΨ_of_notMem z hzS] at hΨz1; exact ((div_eq_one_iff_eq fun h0 ↦ by
      obtain ⟨k, rfl⟩ := (hΦ₁.2.2.1.2.1 z hz).mp h0; exact hzS (hmem_S_mu k)).mp hΨz1).symm
end Papers.arxiv_2203_10650
end
