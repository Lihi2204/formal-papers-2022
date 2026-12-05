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
public import Papers.arxiv_2211_14140.PreimageCurves
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Connected.Basic

/-!
# Subexponential Growth of Thickened Itinerary Counts (`arXiv:2211.14140v1`)

This module formalizes Lemma 2.3 (`lem:entropy`) and its path-avoidance and fiber-cardinality
lemmas from Section 2 of José Pedro Gaivão, *Hausdorff dimension of the exceptional set of interval
piecewise affine contractions* (`arXiv:2211.14140v1`), proved under standard Lean axioms strictly
inside `namespace Papers.arxiv_2211_14140`.

For $k \ge 2$, an injective IFS $\Phi$, and ordered breakpoints $a \in \Omega_k$ without
singular connections, any two thickened itineraries of length $n + m$ sharing a prefix of length
$n$ whose post-$n$ orbit segments stay on the same side of the continuous preimage curves for
$Q_{a + \delta}^{(m)}$ must coincide on the remaining $m$ symbols. Consequently each prefix fiber
has cardinality at most $2$, yielding $\#\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon) \le C \rho^n$
for any $\rho > 1$ and $\varepsilon > 0$ small, and
$$\lim_{\varepsilon \to 0^+} \limsup_{n \to \infty}
\frac{1}{n} \log \#\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon) = 0,$$
together with a concrete joint-hypothesis witness on `Dynamics.halfContractionIFS` and $a = (3)$.

## Main declarations

- `Papers.arxiv_2211_14140.exists_pos_eventually_ncard_thickenedItinerarySet_le`
- `Papers.arxiv_2211_14140.tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet`
- Concrete non-vacuity witness (`Dynamics.halfContractionIFS`, $a = (3)$):
  `tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet_halfContractionIFS`

## Source correspondence

- Section 2 (`lem:entropy`): `exists_pos_eventually_ncard_thickenedItinerarySet_le`,
  `tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet`,
  `tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet_halfContractionIFS`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter
open scoped NNReal Topology

/-! ### 1. Path Avoidance and Fiber Cardinality Bound -/

section EntropyBoundLemma

private lemma isClopen_openPiece_along_path {k : ℕ} (hk : 2 ≤ k) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {δ_path w_path : ℝ → ℝ}
    (hδ_cont : Continuous δ_path)
    (hw_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ w_path t.val))
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w_path t ∉ singularSet (shiftBreakpoints a (δ_path t))) :
    ∃ i : Fin k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w_path t ∈ openPiece (shiftBreakpoints a (δ_path t)) i := by
  have ha_sh0 := (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ_path 0)).mpr ha
  have h0_mem : w_path 0 ∈ ⋃ i : Fin k, openPiece (shiftBreakpoints a (δ_path 0)) i := by
    rw [iUnion_openPiece_eq_compl_singularSet hk ha_sh0]
    exact hns 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp h0_mem
  let U : Fin k → Set (Set.Icc (0 : ℝ) 1) := fun i ↦
    {t : Set.Icc (0 : ℝ) 1 | w_path t.val ∈ openPiece (shiftBreakpoints a (δ_path t.val)) i}
  have hU_open : ∀ i : Fin k, IsOpen (U i) := fun i ↦ by
    dsimp [U]
    simp only [openPiece_def, dite_eq_left hk]
    split_ifs with h0 hk1
    · simp only [Set.mem_Iio, shiftBreakpoints_apply]
      exact isOpen_lt hw_cont (by fun_prop)
    · simp only [Set.mem_Ioo, shiftBreakpoints_apply]
      exact (isOpen_lt (by fun_prop) hw_cont).inter (isOpen_lt hw_cont (by fun_prop))
    · simp only [Set.mem_Ioi, shiftBreakpoints_apply]
      exact isOpen_lt (by fun_prop) hw_cont
  have hU_clopen : IsClopen (U i₀) := by
    refine ⟨?_, hU_open i₀⟩
    have hcompl : (U i₀)ᶜ = ⋃ i ≠ i₀, U i := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_iUnion, ne_eq, U, Set.mem_ofPred_eq]
      have ha_sht :=
        (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ_path t.val)).mpr ha
      have ht_mem : w_path t.val ∈ ⋃ i : Fin k,
          openPiece (shiftBreakpoints a (δ_path t.val)) i := by
        rw [iUnion_openPiece_eq_compl_singularSet hk ha_sht]
        exact hns t.val t.2
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht_mem
      refine ⟨fun hnot ↦ ⟨j, fun hji ↦ hnot (hji ▸ hj), hj⟩, ?_⟩
      rintro ⟨j, hji, hj⟩ hi₀_mem
      exact Set.disjoint_left.mp (pairwise_disjoint_openPiece hk ha_sht hji) hj hi₀_mem
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hU_open i
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  have hU_univ : U i₀ = Set.univ := hU_clopen.eq_univ ⟨⟨0, le_rfl, zero_le_one⟩, hi₀⟩
  rw [Set.eq_univ_iff_forall] at hU_univ
  exact ⟨i₀, fun t ht ↦ hU_univ ⟨t, ht⟩⟩

private lemma itinerary_suffix_eq_of_path_avoiding_preimageUnion {k m : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {δ_path z_path : ℝ → ℝ}
    (hδ_cont : Continuous δ_path) (hz_cont : Continuous z_path)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z_path t ∉ preimageUnion Φ (shiftBreakpoints a (δ_path t)) m) :
    ∀ r ≤ m,
      Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
        (piecewiseContraction Φ (shiftBreakpoints a (δ_path (t : ℝ))))^[r]
          (z_path (t : ℝ))) ∧
      ∀ _ : r < m, ∃ i : Fin k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (piecewiseContraction Φ (shiftBreakpoints a (δ_path (t : ℝ))))^[r]
          (z_path (t : ℝ)) ∈ openPiece (shiftBreakpoints a (δ_path (t : ℝ))) i := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨hz_cont.comp continuous_subtype_val, fun hm ↦ ?_⟩
    exact isClopen_openPiece_along_path hk ha hδ_cont (hz_cont.comp continuous_subtype_val)
      fun t ht hS ↦ havoid t ht (mem_preimageUnion_iff.mpr ⟨0, hm, mem_preimageLevel_iff.mpr hS⟩)
  | succ r ih =>
    intro hrm
    obtain ⟨hcont_r, hpiece_r⟩ := ih (by omega)
    obtain ⟨i_r, hi_r⟩ := hpiece_r (by omega)
    have hstep_eq : ∀ t : Set.Icc (0 : ℝ) 1,
        (piecewiseContraction Φ (shiftBreakpoints a (δ_path (t : ℝ))))^[r + 1]
          (z_path (t : ℝ)) =
        Φ i_r ((piecewiseContraction Φ (shiftBreakpoints a (δ_path (t : ℝ))))^[r]
          (z_path (t : ℝ))) := fun t ↦ by
      have ha_sht :=
        (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ_path (t : ℝ))).mpr ha
      rw [Function.iterate_succ_apply',
        piecewiseContraction_eq_of_mem_openPiece hk Φ ha_sht (hi_r (t : ℝ) t.2)]
    have hcont_succ : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
        (piecewiseContraction Φ (shiftBreakpoints a (δ_path (t : ℝ))))^[r + 1]
          (z_path (t : ℝ))) := by
      have hfn : (fun t : Set.Icc (0 : ℝ) 1 ↦ _) = _ := funext hstep_eq
      rw [hfn]
      exact (hΦ.continuous i_r).comp hcont_r
    exact ⟨hcont_succ, fun hm ↦ isClopen_openPiece_along_path hk ha hδ_cont hcont_succ
      fun t ht hS ↦ havoid t ht
        (mem_preimageUnion_iff.mpr ⟨r + 1, hm, mem_preimageLevel_iff.mpr hS⟩)⟩

private lemma itinerary_eq_of_suffix_path {k m n : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {ω' : Fin n → Fin k} {u₁ u₂ : Fin (n + m) → Fin k}
    (hu₁p : (fun j : Fin n ↦ u₁ ⟨j.1, by omega⟩) = ω')
    (hu₂p : (fun j : Fin n ↦ u₂ ⟨j.1, by omega⟩) = ω') {δ₁ δ₂ y₁ y₂ : ℝ}
    (hu₁_op : ∀ j : Fin (n + m),
      (piecewiseContraction Φ (shiftBreakpoints a δ₁))^[j.1] y₁ ∈
        openPiece (shiftBreakpoints a δ₁) (u₁ j))
    (hu₂_op : ∀ j : Fin (n + m),
      (piecewiseContraction Φ (shiftBreakpoints a δ₂))^[j.1] y₂ ∈
        openPiece (shiftBreakpoints a δ₂) (u₂ j))
    {δ_path z_path : ℝ → ℝ} (hδp : Continuous δ_path) (hzp : Continuous z_path)
    (hδ0 : δ_path 0 = δ₁) (hδ1 : δ_path 1 = δ₂)
    (hz0 : z_path 0 = (piecewiseContraction Φ (shiftBreakpoints a δ₁))^[n] y₁)
    (hz1 : z_path 1 = (piecewiseContraction Φ (shiftBreakpoints a δ₂))^[n] y₂)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z_path t ∉ preimageUnion Φ (shiftBreakpoints a (δ_path t)) m) : u₁ = u₂ := by
  funext j
  by_cases hjn : j.1 < n
  · have hp1 := congr_fun hu₁p ⟨j.1, hjn⟩
    have hp2 := congr_fun hu₂p ⟨j.1, hjn⟩
    dsimp only at hp1 hp2
    rw [← show (⟨j.1, by omega⟩ : Fin (n + m)) = j from Fin.ext rfl]
    exact hp1.trans hp2.symm
  · let r := j.1 - n
    have hrm : r < m := by omega
    obtain ⟨_, hpiece⟩ :=
      itinerary_suffix_eq_of_path_avoiding_preimageUnion hk hΦ ha hδp hzp havoid r hrm.le
    obtain ⟨i_r, hi_r⟩ := hpiece hrm
    have h0 := hi_r 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hi_r 1 ⟨zero_le_one, le_rfl⟩
    rw [hδ0, hz0, ← Function.iterate_add_apply, Nat.add_comm r n,
      show n + r = j.1 by omega] at h0
    rw [hδ1, hz1, ← Function.iterate_add_apply, Nat.add_comm r n,
      show n + r = j.1 by omega] at h1
    have ha_sh1 := (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ₁)).mpr ha
    have ha_sh2 := (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ₂)).mpr ha
    have heq1 : u₁ j = i_r := by
      by_contra! hne
      exact Set.disjoint_left.mp (pairwise_disjoint_openPiece hk ha_sh1 hne) (hu₁_op j) h0
    have heq2 : u₂ j = i_r := by
      by_contra! hne
      exact Set.disjoint_left.mp (pairwise_disjoint_openPiece hk ha_sh2 hne) (hu₂_op j) h1
    exact heq1.trans heq2.symm

private lemma exists_fiber_witness {k m n : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {ε : ℝ} {ω' : Fin n → Fin k} {u : Fin (n + m) → Fin k}
    (hu : u ∈ thickenedItinerarySet Φ a (n + m) ε ∩
      {ω : Fin (n + m) → Fin k | (fun j : Fin n ↦ ω ⟨j.1, by omega⟩) = ω'}) :
    ∃ (δ y : ℝ), δ ∈ Set.Icc (-ε) ε ∧ IsRegularPt Φ (shiftBreakpoints a δ) (n + m) y ∧
      (∀ j : Fin (n + m), (piecewiseContraction Φ (shiftBreakpoints a δ))^[j.1] y ∈
        openPiece (shiftBreakpoints a δ) (u j)) ∧
      (piecewiseContraction Φ (shiftBreakpoints a δ))^[n] y = wordMap Φ ω' y ∧
      (piecewiseContraction Φ (shiftBreakpoints a δ))^[n] y ∈ attractingInterval Φ ∧
      (piecewiseContraction Φ (shiftBreakpoints a δ))^[n] y ∉
        preimageUnion Φ (shiftBreakpoints a δ) m := by
  obtain ⟨δ, hδ_Icc, hu_it⟩ := mem_thickenedItinerarySet_iff.mp hu.1
  obtain ⟨y, hy_reg, hy_op⟩ := isItinerary_iff.mp (mem_itinerarySet_iff.mp hu_it)
  have ha_sh := (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ)).mpr ha
  have hpref_op : ∀ l : Fin n,
      (piecewiseContraction Φ (shiftBreakpoints a δ))^[l.1] y ∈
        openPiece (shiftBreakpoints a δ) (ω' l) := fun l ↦ by
    have h1 := hy_op ⟨l.1, by omega⟩
    have h2 := congr_fun hu.2 l
    rwa [h2] at h1
  refine ⟨δ, y, hδ_Icc, hy_reg, hy_op,
    iterate_eq_wordMap_of_forall_mem_openPiece hk Φ ha_sh hpref_op,
    iterate_piecewiseContraction_mapsTo_attractingInterval hk hΦ (shiftBreakpoints a δ) n
      (isRegularPt_iff.mp hy_reg).1,
    fun hmem ↦ ?_⟩
  rw [mem_preimageUnion_iff] at hmem
  obtain ⟨r, hrm, hr_lvl⟩ := hmem
  rw [mem_preimageLevel_iff, ← Function.iterate_add_apply, Nat.add_comm r n] at hr_lvl
  exact (isRegularPt_iff.mp hy_reg).2 (n + r) (by omega) hr_lvl

private lemma fiber_ncard_le_two_of_curve_cover {k m n : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {M ε ε_m ε₀ τ : ℝ} (hε₀ : ε < ε₀) (hεm : ε₀ < ε_m)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hMr : 2 * ifsRadius Φ + 3 < M)
    (hn : 4 * ifsRadius Φ * ifsLambda Φ ^ n < τ / 4)
    {Λ : Type} (x_c : Λ → ℝ → ℝ) (hx_cont : ∀ α : Λ, Continuous (x_c α))
    (hx_var : ∀ (α : Λ) (δ₁ δ₂ : ℝ),
      |δ₁| < ε₀ → |δ₂| < ε₀ → |x_c α δ₁ - x_c α δ₂| < τ / 4)
    (hx_sep : ∀ (α β : Λ) (δ₁ δ₂ : ℝ),
      α ≠ β → |δ₁| < ε₀ → |δ₂| < ε₀ → τ < |x_c α δ₁ - x_c β δ₂|)
    (hx_cov : ∀ δ : ℝ, |δ| < ε_m →
      (preimageUnion Φ (shiftBreakpoints a δ) m ∩ Set.Icc (-M + 1) (M - 1) ⊆
        Set.range fun α ↦ x_c α δ) ∧
      (Set.range fun α ↦ x_c α δ) ⊆ preimageUnion Φ (shiftBreakpoints a δ) m)
    (ω' : Fin n → Fin k) :
    (thickenedItinerarySet Φ a (n + m) ε ∩
      {ω : Fin (n + m) → Fin k | (fun j : Fin n ↦ ω ⟨j.1, by omega⟩) = ω'}).ncard ≤ 2 := by
  classical
  by_contra! hgt2
  have hcard_gt2 : 2 < (thickenedItinerarySet Φ a (n + m) ε ∩
      {ω : Fin (n + m) → Fin k | (fun j : Fin n ↦ ω ⟨j.1, by omega⟩) = ω'}).toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨ω₁, hω₁F, ω₂, hω₂F, ω₃, hω₃F, h12, h13, h23⟩ := Finset.two_lt_card.mp hcard_gt2
  have hω₁ := Set.mem_toFinset.mp hω₁F
  have hω₂ := Set.mem_toFinset.mp hω₂F
  have hω₃ := Set.mem_toFinset.mp hω₃F
  obtain ⟨δ₁, y₁, hδ₁, hy₁_reg, hy₁_op, hz₁_w, hz₁_K, hz₁_av⟩ :=
    exists_fiber_witness hk hΦ.isHyperbolicIFS ha hω₁
  obtain ⟨δ₂, y₂, hδ₂, hy₂_reg, hy₂_op, hz₂_w, hz₂_K, hz₂_av⟩ :=
    exists_fiber_witness hk hΦ.isHyperbolicIFS ha hω₂
  obtain ⟨δ₃, y₃, hδ₃, hy₃_reg, hy₃_op, hz₃_w, hz₃_K, hz₃_av⟩ :=
    exists_fiber_witness hk hΦ.isHyperbolicIFS ha hω₃
  set z₁ := (piecewiseContraction Φ (shiftBreakpoints a δ₁))^[n] y₁ with hz₁_eq
  set z₂ := (piecewiseContraction Φ (shiftBreakpoints a δ₂))^[n] y₂ with hz₂_eq
  set z₃ := (piecewiseContraction Φ (shiftBreakpoints a δ₃))^[n] y₃ with hz₃_eq
  have hδ_lt_ε₀ : ∀ δ ∈ Set.Icc (-ε) ε, |δ| < ε₀ :=
    fun δ hδ ↦ lt_of_le_of_lt (abs_le.mpr hδ) hε₀
  have hδ_lt_εm : ∀ δ ∈ Set.Icc (-ε) ε, |δ| < ε_m :=
    fun δ hδ ↦ lt_trans (hδ_lt_ε₀ δ hδ) hεm
  have hz_close : ∀ y ∈ attractingInterval Φ, |wordMap Φ ω' y - z₁| < τ / 4 :=
    fun y hyK ↦ by
      rw [hz₁_w]
      have hd := dist_wordMap_le hΦ.isHyperbolicIFS ω' y y₁
      rw [Real.dist_eq, Real.dist_eq] at hd
      have hy_b := mem_attractingInterval_iff_abs_le.mp hyK
      have hy₁_b := mem_attractingInterval_iff_abs_le.mp (isRegularPt_iff.mp hy₁_reg).1
      have htri : |y - y₁| ≤ |y| + |y₁| := by
        simpa [sub_eq_add_neg] using abs_add_le y (-y₁)
      have hr_nn := ifsRadius_nonneg hΦ.isHyperbolicIFS
      have hlam_nn := pow_nonneg (ifsLambda_nonneg Φ) n
      nlinarith
  have hz₂_z₁ : |z₂ - z₁| < τ / 4 := by
    rw [hz₂_w]
    exact hz_close y₂ (isRegularPt_iff.mp hy₂_reg).1
  have hz₃_z₁ : |z₃ - z₁| < τ / 4 := by
    rw [hz₃_w]
    exact hz_close y₃ (isRegularPt_iff.mp hy₃_reg).1
  have hz_in_M : ∀ z ∈ attractingInterval Φ, z ∈ Set.Icc (-M + 2) (M - 2) := fun z hzK ↦ by
    have hb := abs_le.mp (mem_attractingInterval_iff_abs_le.mp hzK)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  by_cases hex_α₀ :
      ∃ (α₀ : Λ) (δ_w : ℝ), δ_w ∈ Set.Icc (-ε) ε ∧ |x_c α₀ δ_w - z₁| ≤ τ / 4
  · obtain ⟨α₀, δ_w, hδ_w, hα₀_close⟩ := hex_α₀
    have hne_α₀ : ∀ (s δ : ℝ), δ ∈ Set.Icc (-ε) ε →
        s ∉ preimageUnion Φ (shiftBreakpoints a δ) m → s ≠ x_c α₀ δ :=
      fun s δ hδ hs_av heq ↦ hs_av (heq ▸ (hx_cov δ (hδ_lt_εm δ hδ)).2 ⟨α₀, rfl⟩)
    let GoodPt : (Fin (n + m) → Fin k) → ℝ → ℝ → ℝ → Prop := fun u δ y z ↦
      (fun j : Fin n ↦ u ⟨j.1, by omega⟩) = ω' ∧ δ ∈ Set.Icc (-ε) ε ∧
      (∀ j : Fin (n + m), (piecewiseContraction Φ (shiftBreakpoints a δ))^[j.1] y ∈
        openPiece (shiftBreakpoints a δ) (u j)) ∧
      z = (piecewiseContraction Φ (shiftBreakpoints a δ))^[n] y ∧
      z ∈ attractingInterval Φ ∧ |z - z₁| < τ / 4
    have hsame_side : ∀ {ua ub δa δb ya yb za zb},
        GoodPt ua δa ya za → GoodPt ub δb yb zb →
        ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        0 < sgn * (za - x_c α₀ δa) → 0 < sgn * (zb - x_c α₀ δb) → ua = ub := by
      rintro ua ub δa δb ya yb za zb ⟨huap, hδa, hua_op, hza, hzaK, hza_z1⟩
        ⟨hubp, hδb, hub_op, hzb, _, hzb_z1⟩ sgn hsgn hua_pos hub_pos
      let δp : ℝ → ℝ := fun t ↦ (1 - t) * δa + t * δb
      have hδp_cont : Continuous δp := by fun_prop
      have hδp_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, δp t ∈ Set.Icc (-ε) ε := fun t ht ↦
        ⟨by dsimp [δp]; nlinarith [ht.1, ht.2, hδa.1, hδb.1],
         by dsimp [δp]; nlinarith [ht.1, ht.2, hδa.2, hδb.2]⟩
      let ua_off := sgn * (za - x_c α₀ δa)
      let ub_off := sgn * (zb - x_c α₀ δb)
      have hoff_lt : ∀ (δ z : ℝ), δ ∈ Set.Icc (-ε) ε → |z - z₁| < τ / 4 →
          sgn * (z - x_c α₀ δ) < 3 * τ / 4 := fun δ z hδ hz ↦ by
        have hvar := abs_lt.mp (hx_var α₀ δ δ_w (hδ_lt_ε₀ δ hδ) (hδ_lt_ε₀ δ_w hδ_w))
        have h2 := abs_le.mp hα₀_close
        have h3 := abs_lt.mp hz
        rcases hsgn with rfl | rfl <;> linarith [hvar.1, hvar.2, h2.1, h2.2, h3.1, h3.2]
      have hua_lt : ua_off < 3 * τ / 4 := hoff_lt δa za hδa hza_z1
      have hub_lt : ub_off < 3 * τ / 4 := hoff_lt δb zb hδb hzb_z1
      let zp : ℝ → ℝ := fun t ↦ x_c α₀ (δp t) + sgn * ((1 - t) * ua_off + t * ub_off)
      refine itinerary_eq_of_suffix_path hk hΦ.isHyperbolicIFS ha huap hubp hua_op hub_op
        hδp_cont (z_path := zp) (((hx_cont α₀).comp hδp_cont).add (by fun_prop))
        (by simp [δp]) (by simp [δp])
        (by rcases hsgn with rfl | rfl <;> (dsimp [zp, δp, ua_off]; ring_nf; linarith))
        (by rcases hsgn with rfl | rfl <;> (dsimp [zp, δp, ub_off]; ring_nf; linarith))
        fun t ht ↦ ?_
      have hδt_Icc := hδp_Icc t ht
      have hδt_ε₀ := hδ_lt_ε₀ (δp t) hδt_Icc
      have hδt_εm := hδ_lt_εm (δp t) hδt_Icc
      have hu_pos : 0 < (1 - t) * ua_off + t * ub_off := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · linarith
        · have h1 := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ ua_off from hua_pos.le)
          have h2 := mul_pos ht_pos (show 0 < ub_off from hub_pos)
          linarith
      have hu_lt : (1 - t) * ua_off + t * ub_off < 3 * τ / 4 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · linarith
        · have h1 := mul_le_mul_of_nonneg_left hua_lt.le (sub_nonneg.mpr ht.2)
          have h2 := mul_lt_mul_of_pos_left hub_lt ht_pos
          linarith
      have hzt_M : zp t ∈ Set.Icc (-M + 1) (M - 1) := by
        have hvar := abs_lt.mp (hx_var α₀ (δp t) δa hδt_ε₀ (hδ_lt_ε₀ δa hδa))
        have hza_M := hz_in_M za hzaK
        rcases hsgn with rfl | rfl <;> (dsimp [zp, ua_off] at *; constructor <;>
          linarith [hvar.1, hvar.2, hza_M.1, hza_M.2, hu_pos, hu_lt, hτ1, hua_pos, hua_lt])
      intro hmem_pre
      obtain ⟨β, hβ⟩ := (hx_cov (δp t) hδt_εm).1 ⟨hmem_pre, hzt_M⟩
      dsimp only at hβ
      by_cases hβα : β = α₀
      · subst hβα
        rcases hsgn with rfl | rfl <;> (dsimp [zp] at hβ; linarith)
      · have hs := hx_sep β α₀ (δp t) (δp t) hβα hδt_ε₀ hδt_ε₀
        rw [hβ] at hs
        rcases lt_abs.mp hs with hgt | hlt
        · rcases hsgn with rfl | rfl <;> (dsimp [zp] at hgt; linarith)
        · rcases hsgn with rfl | rfl <;> (dsimp [zp] at hlt; linarith)
    have hg1 : GoodPt ω₁ δ₁ y₁ z₁ := ⟨hω₁.2, hδ₁, hy₁_op, hz₁_eq, hz₁_K, by simpa using hτ⟩
    have hg2 : GoodPt ω₂ δ₂ y₂ z₂ := ⟨hω₂.2, hδ₂, hy₂_op, hz₂_eq, hz₂_K, hz₂_z₁⟩
    have hg3 : GoodPt ω₃ δ₃ y₃ z₃ := ⟨hω₃.2, hδ₃, hy₃_op, hz₃_eq, hz₃_K, hz₃_z₁⟩
    rcases lt_or_gt_of_ne (hne_α₀ z₁ δ₁ hδ₁ hz₁_av) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hne_α₀ z₂ δ₂ hδ₂ hz₂_av) with h2 | h2
    · exact h12 (hsame_side hg1 hg2 (-1) (Or.inr rfl) (by linarith) (by linarith))
    · rcases lt_or_gt_of_ne (hne_α₀ z₃ δ₃ hδ₃ hz₃_av) with h3 | h3
      · exact h13 (hsame_side hg1 hg3 (-1) (Or.inr rfl) (by linarith) (by linarith))
      · exact h23 (hsame_side hg2 hg3 1 (Or.inl rfl) (by linarith) (by linarith))
    · rcases lt_or_gt_of_ne (hne_α₀ z₃ δ₃ hδ₃ hz₃_av) with h3 | h3
      · exact h23 (hsame_side hg2 hg3 (-1) (Or.inr rfl) (by linarith) (by linarith))
      · exact h13 (hsame_side hg1 hg3 1 (Or.inl rfl) (by linarith) (by linarith))
    · exact h12 (hsame_side hg1 hg2 1 (Or.inl rfl) (by linarith) (by linarith))
  · push Not at hex_α₀
    let δp : ℝ → ℝ := fun t ↦ (1 - t) * δ₁ + t * δ₂
    let zp : ℝ → ℝ := fun t ↦ (1 - t) * z₁ + t * z₂
    have hω₁_eq_ω₂ : ω₁ = ω₂ := by
      refine itinerary_eq_of_suffix_path hk hΦ.isHyperbolicIFS ha hω₁.2 hω₂.2 hy₁_op hy₂_op
        (δ_path := δp) (z_path := zp) (by fun_prop) (by fun_prop)
        (by simp [δp]) (by simp [δp])
        (by dsimp [zp]; rw [hz₁_eq]; ring) (by dsimp [zp]; rw [hz₂_eq]; ring) fun t ht ↦ ?_
      have hδt_Icc : δp t ∈ Set.Icc (-ε) ε :=
        ⟨by dsimp [δp]; nlinarith [ht.1, ht.2, hδ₁.1, hδ₂.1],
         by dsimp [δp]; nlinarith [ht.1, ht.2, hδ₁.2, hδ₂.2]⟩
      have hzt_M : zp t ∈ Set.Icc (-M + 1) (M - 1) := by
        have hz1_M := hz_in_M z₁ hz₁_K
        have hz2_M := hz_in_M z₂ hz₂_K
        exact ⟨by dsimp [zp]; nlinarith [ht.1, ht.2, hz1_M.1, hz2_M.1],
          by dsimp [zp]; nlinarith [ht.1, ht.2, hz1_M.2, hz2_M.2]⟩
      intro hmem_pre
      obtain ⟨α, hα⟩ := (hx_cov (δp t) (hδ_lt_εm (δp t) hδt_Icc)).1 ⟨hmem_pre, hzt_M⟩
      have hfar := hex_α₀ α (δp t) hδt_Icc
      have hzt_z1 : |zp t - z₁| < τ / 4 := by
        rw [show zp t - z₁ = t * (z₂ - z₁) by dsimp [zp]; ring, abs_mul, abs_of_nonneg ht.1]
        nlinarith [ht.2, abs_nonneg (z₂ - z₁)]
      rw [← hα] at hzt_z1
      linarith
    exact h12 hω₁_eq_ω₂

private lemma ncard_thickenedItinerarySet_add_le_two_mul {k m : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) (hns : ¬ HasSingularConnection Φ a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ n₀ : ℕ, ∀ (ε : ℝ) (n : ℕ), 0 < ε → ε < ε₀ → n₀ ≤ n →
      (thickenedItinerarySet Φ a (n + m) ε).ncard ≤
        2 * (thickenedItinerarySet Φ a n ε).ncard := by
  classical
  let M₀ : ℝ := max (2 * ifsRadius Φ + 4)
    (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin (k - 1) ↦ |a j|) + 3)
  have hbad_fin : (⋃ i : Fin k, ({x : ℝ | Φ i (-x) ∈ preimageUnion Φ a m} ∪
       {x : ℝ | Φ i x ∈ preimageUnion Φ a m})).Finite :=
    Set.finite_iUnion fun i ↦ Set.Finite.union
      ((finite_preimageUnion hΦ a m).preimage ((hΦ.injective i).comp neg_injective).injOn)
      ((finite_preimageUnion hΦ a m).preimage (hΦ.injective i).injOn)
  obtain ⟨M, hM_gt, hM_good⟩ := (Set.Ioi_infinite M₀).sdiff hbad_fin |>.nonempty
  have hMr : 2 * ifsRadius Φ + 3 < M := by
    have : 2 * ifsRadius Φ + 4 ≤ M₀ := le_max_left _ _
    linarith [show M₀ < M from hM_gt]
  have hMa : ∀ j : Fin (k - 1), |a j| + 2 < M := fun j ↦ by
    have h1 := Finset.le_sup' (fun l : Fin (k - 1) ↦ |a l|) (Finset.mem_univ j)
    have h2 : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun l ↦ |a l|) + 3 ≤ M₀ :=
      le_max_right _ _
    linarith [show M₀ < M from hM_gt]
  have hMM : ∀ i : Fin k, Φ i (-M) ∉ preimageUnion Φ a m ∧ Φ i M ∉ preimageUnion Φ a m :=
    by simpa [Set.mem_iUnion] using hM_good
  obtain ⟨ε_m, hε_m_pos, _, Λ, hFin, x_c, hx_cont, hx_inj, hx_cov⟩ :=
    exists_branch_curves_preimageUnion hk hΦ ha hns hMr hMa hMM m le_rfl
  let : Fintype Λ := hFin
  let offDiag : Finset (Λ × Λ) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let d_sep : ℝ :=
    if hne : offDiag.Nonempty then offDiag.inf' hne fun p ↦ |x_c p.1 0 - x_c p.2 0| else 1
  have hd_sep_pos : 0 < d_sep := by
    dsimp [d_sep]
    split_ifs with hne
    · refine (Finset.lt_inf'_iff hne).mpr fun p hp ↦
        abs_pos.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_filter.mp hp).2 (hx_inj h))
    · norm_num
  let τ : ℝ := min (1 / 2) (d_sep / 2)
  have hτ_pos : 0 < τ := by positivity
  have hτ_lt_one : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ_sep0 : ∀ α β : Λ, α ≠ β → 2 * τ ≤ |x_c α 0 - x_c β 0| := fun α β hαβ ↦ by
    have hne : offDiag.Nonempty := ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαβ⟩⟩
    have hle : d_sep ≤ |x_c α 0 - x_c β 0| := by
      dsimp [d_sep]
      rw [dite_eq_left hne]
      exact Finset.inf'_le (fun p : Λ × Λ ↦ |x_c p.1 0 - x_c p.2 0|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (α, β), hαβ⟩)
    linarith [min_le_right (1 / 2 : ℝ) (d_sep / 2)]
  have hmod_exists : ∀ α : Λ, ∃ δ_α : ℝ, 0 < δ_α ∧
      ∀ δ : ℝ, |δ| < δ_α → |x_c α δ - x_c α 0| < τ / 8 := fun α ↦ by
    have hc := (hx_cont α).continuousAt (x := 0)
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ_α, hpos, hspec⟩ := hc (τ / 8) (by linarith)
    exact ⟨δ_α, hpos, fun δ hδ ↦
      by simpa [Real.dist_eq] using hspec (by simpa [Real.dist_eq] using hδ)⟩
  choose δ_mod hδ_mod_pos hδ_mod_spec using hmod_exists
  let ε₀ : ℝ := if hne : (Finset.univ : Finset Λ).Nonempty then
    min (ε_m / 2) ((Finset.univ : Finset Λ).inf' hne δ_mod) else ε_m / 2
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    split_ifs with hne
    · exact lt_min (by linarith) ((Finset.lt_inf'_iff hne).mpr fun α _ ↦ hδ_mod_pos α)
    · linarith
  have hε₀_lt_m : ε₀ < ε_m := by
    dsimp [ε₀]
    split_ifs with hne
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · linarith
  have hle_mod : ∀ γ : Λ, ε₀ ≤ δ_mod γ := fun γ ↦ by
    have hne : (Finset.univ : Finset Λ).Nonempty := ⟨γ, Finset.mem_univ γ⟩
    dsimp [ε₀]
    rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ γ))
  have hx_var : ∀ (α : Λ) (δ₁ δ₂ : ℝ), |δ₁| < ε₀ → |δ₂| < ε₀ →
      |x_c α δ₁ - x_c α δ₂| < τ / 4 := fun α δ₁ δ₂ hδ₁ hδ₂ ↦ by
    have h1 := hδ_mod_spec α δ₁ (lt_of_lt_of_le hδ₁ (hle_mod α))
    have h2 := hδ_mod_spec α δ₂ (lt_of_lt_of_le hδ₂ (hle_mod α))
    have htri := abs_add_le (x_c α δ₁ - x_c α 0) (x_c α 0 - x_c α δ₂)
    rw [sub_add_sub_cancel, abs_sub_comm (x_c α 0)] at htri
    linarith
  have hx_sep : ∀ (α β : Λ) (δ₁ δ₂ : ℝ), α ≠ β → |δ₁| < ε₀ → |δ₂| < ε₀ →
      τ < |x_c α δ₁ - x_c β δ₂| := fun α β δ₁ δ₂ hαβ hδ₁ hδ₂ ↦ by
    have h1 := hδ_mod_spec α δ₁ (lt_of_lt_of_le hδ₁ (hle_mod α))
    have h2 := hδ_mod_spec β δ₂ (lt_of_lt_of_le hδ₂ (hle_mod β))
    have hsep0 := hτ_sep0 α β hαβ
    have htri1 := abs_add_le (x_c α 0 - x_c α δ₁) (x_c α δ₁ - x_c β 0)
    have htri2 := abs_add_le (x_c α δ₁ - x_c β δ₂) (x_c β δ₂ - x_c β 0)
    rw [sub_add_sub_cancel, abs_sub_comm (x_c α 0) (x_c α δ₁)] at htri1
    rw [sub_add_sub_cancel] at htri2
    linarith
  have hdiam_pos : 0 < (τ / 4) / (4 * ifsRadius Φ + 1) :=
    div_pos (by linarith) (by have := ifsRadius_nonneg hΦ.isHyperbolicIFS; linarith)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hdiam_pos (ifsLambda_lt_one hΦ.isHyperbolicIFS)
  rw [lt_div_iff₀ (by have := ifsRadius_nonneg hΦ.isHyperbolicIFS; linarith)] at hn₀
  refine ⟨ε₀, hε₀_pos, n₀, fun ε n hε_pos hε_lt hn ↦ ?_⟩
  have hn_bound : 4 * ifsRadius Φ * ifsLambda Φ ^ n < τ / 4 := by
    have hpow_le :=
      pow_le_pow_of_le_one (ifsLambda_nonneg Φ) (ifsLambda_lt_one hΦ.isHyperbolicIFS).le hn
    have hr_nn := ifsRadius_nonneg hΦ.isHyperbolicIFS
    have hlam_nn := pow_nonneg (ifsLambda_nonneg Φ) n
    nlinarith
  let S_big := thickenedItinerarySet Φ a (n + m) ε
  let S_small := thickenedItinerarySet Φ a n ε
  let proj : (Fin (n + m) → Fin k) → (Fin n → Fin k) := fun ω j ↦ ω ⟨j.1, by omega⟩
  have hmaps_proj : MapsTo proj S_big S_small := fun ω hω ↦ by
    rw [mem_thickenedItinerarySet_iff] at hω ⊢
    obtain ⟨δ, hδ_Icc, hω_it⟩ := hω
    simp only [mem_itinerarySet_iff, isItinerary_iff, isRegularPt_iff] at hω_it ⊢
    obtain ⟨y, ⟨hyK, hy_reg⟩, hy_open⟩ := hω_it
    exact ⟨δ, hδ_Icc,
      ⟨y, ⟨hyK, fun j hj ↦ hy_reg j (by omega)⟩, fun j ↦ hy_open ⟨j.1, by omega⟩⟩⟩
  have hsub_fin : S_big.toFinset ⊆ S_small.toFinset.biUnion fun ω' ↦
      (S_big ∩ {ω | proj ω = ω'}).toFinset := fun ω hω ↦ Finset.mem_biUnion.mpr
    ⟨proj ω, Set.mem_toFinset.mpr (hmaps_proj (Set.mem_toFinset.mp hω)),
      Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hω, rfl⟩⟩
  calc S_big.ncard = S_big.toFinset.card := Set.ncard_eq_toFinset_card' S_big
    _ ≤ (S_small.toFinset.biUnion fun ω' ↦ (S_big ∩ {ω | proj ω = ω'}).toFinset).card :=
        Finset.card_le_card hsub_fin
    _ ≤ ∑ ω' ∈ S_small.toFinset, (S_big ∩ {ω | proj ω = ω'}).toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ω' ∈ S_small.toFinset, 2 := Finset.sum_le_sum fun ω' _ ↦ by
        rw [← Set.ncard_eq_toFinset_card']
        exact fiber_ncard_le_two_of_curve_cover hk hΦ ha hε_lt hε₀_lt_m
          hτ_pos hτ_lt_one hMr hn_bound x_c hx_cont hx_var hx_sep hx_cov ω'
    _ = 2 * S_small.ncard := by
        rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card' S_small, mul_comm]

/-! ### 2. Subexponential Itinerary Growth and Entropy Limit (Lemma 2.3) -/

/-- **Subexponential growth bound (Lemma 2.3, geometric form)**: If $(\Phi, a)$ has no singular
connections and $\rho > 1$, then there exist $\varepsilon > 0$, $C > 0$, and $n_0 \in \mathbb{N}$
such that $\#\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon) \le C \rho^n$ for all $n \ge n_0$. -/
theorem exists_pos_eventually_ncard_thickenedItinerarySet_le {k : ℕ}
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ}
    (hk : 2 ≤ k) (hΦ : IsInjectiveIFS Φ) (ha : a ∈ omegaSimplex k)
    (hns : ¬ HasSingularConnection Φ a) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((thickenedItinerarySet Φ a n ε).ncard : ℝ) ≤ C * ρ ^ n := by
  have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ
  let m : ℕ := ⌈Real.log 2 / Real.log ρ⌉₊ + 1
  have hm_pos : 1 ≤ m := by omega
  have h2_le_ρm : (2 : ℝ) ≤ ρ ^ m := by
    have hceil : Real.log 2 / Real.log ρ ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ hlog_pos, ← Real.log_pow] at hceil
    exact (Real.log_le_log_iff (by norm_num) (pow_pos (by linarith) m)).mp hceil
  obtain ⟨ε₀, hε₀_pos, n₀, hstep⟩ :=
    ncard_thickenedItinerarySet_add_le_two_mul (m := m) hk hΦ ha hns
  set ε := ε₀ / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < ε₀ := by dsimp [ε]; linarith
  let C : ℝ := (k : ℝ) ^ (n₀ + m)
  refine ⟨ε, hε_pos, C, by positivity, n₀, fun n hn ↦ ?_⟩
  have hiter_bound : ∀ (q r : ℕ), (thickenedItinerarySet Φ a (n₀ + q * m + r) ε).ncard ≤
      2 ^ q * (thickenedItinerarySet Φ a (n₀ + r) ε).ncard := fun q r ↦ by
    induction q with
    | zero => rw [Nat.zero_mul, add_zero]; simp
    | succ q ih =>
      rw [show n₀ + (q + 1) * m + r = (n₀ + q * m + r) + m by ring]
      calc (thickenedItinerarySet Φ a ((n₀ + q * m + r) + m) ε).ncard
          ≤ 2 * (thickenedItinerarySet Φ a (n₀ + q * m + r) ε).ncard :=
            hstep ε (n₀ + q * m + r) hε_pos hε_lt (by omega)
        _ ≤ 2 * (2 ^ q * (thickenedItinerarySet Φ a (n₀ + r) ε).ncard) :=
            Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (q + 1) * (thickenedItinerarySet Φ a (n₀ + r) ε).ncard := by ring
  let q := (n - n₀) / m
  let r := (n - n₀) % m
  have hr_lt : r < m := Nat.mod_lt _ hm_pos
  have hn_decomp : n = n₀ + q * m + r := by
    have hdm : q * m + r = n - n₀ := by
      dsimp [q, r]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    omega
  have hcard_base : ((thickenedItinerarySet Φ a (n₀ + r) ε).ncard : ℝ) ≤ C := by
    have hnat : (thickenedItinerarySet Φ a (n₀ + r) ε).ncard ≤ k ^ (n₀ + m) :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans
        ((by simp : (Set.univ : Set (Fin (n₀ + r) → Fin k)).ncard = k ^ (n₀ + r)).le.trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
    dsimp [C]
    exact_mod_cast hnat
  have h2q_le_ρn : (2 : ℝ) ^ q ≤ ρ ^ n := (pow_le_pow_left₀ (by norm_num) h2_le_ρm q).trans
      ((by rw [← pow_mul, Nat.mul_comm q m] : (ρ ^ m) ^ q = ρ ^ (q * m)).le.trans
        (pow_le_pow_right₀ hρ.le (by omega)))
  have hbound_nat := hiter_bound q r
  rw [← hn_decomp] at hbound_nat
  have hbound_real : ((thickenedItinerarySet Φ a n ε).ncard : ℝ) ≤
      (2 : ℝ) ^ q * ((thickenedItinerarySet Φ a (n₀ + r) ε).ncard : ℝ) := by
    exact_mod_cast hbound_nat
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q,
    (Nat.cast_nonneg (α := ℝ) (thickenedItinerarySet Φ a (n₀ + r) ε).ncard)]

private lemma nonempty_thickenedItinerarySet_of_pos {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (thickenedItinerarySet Φ a n ε).Nonempty := by
  classical
  rcases eq_or_lt_of_le (ifsRadius_nonneg hΦ.isHyperbolicIFS) with hr0 | hr_pos
  · have hbad : {δ : ℝ | (0 : ℝ) ∈ singularSet (shiftBreakpoints a δ)}.Finite :=
      ((finite_singularSet a).image fun s ↦ -s).subset fun δ hδ ↦ by
        obtain ⟨j, hj⟩ := mem_singularSet_iff.mp hδ
        rw [shiftBreakpoints_apply] at hj
        exact ⟨a j, mem_singularSet_iff.mpr ⟨j, rfl⟩, by linarith⟩
    obtain ⟨δ, hδ_Icc, h0_ns⟩ :=
      (Set.Icc_infinite (show -ε < ε by linarith)).sdiff hbad |>.nonempty
    have hfix0 : ∀ i : Fin k, Φ i 0 = 0 := fun i ↦ by
      have h0 := (ifsRadius_eq_zero_iff hΦ.isHyperbolicIFS).mp hr0.symm i
      have hsp := branchFixedPt_branch_spec hΦ.isHyperbolicIFS i
      rwa [h0] at hsp
    have hf0 : piecewiseContraction Φ (shiftBreakpoints a δ) 0 = 0 := by
      obtain ⟨i, hi⟩ :=
        exists_branch_eq_piecewiseContraction (by omega) Φ (shiftBreakpoints a δ) 0
      rw [hi, hfix0 i]
    have hf_iter0 :
        ∀ j : ℕ, (piecewiseContraction Φ (shiftBreakpoints a δ))^[j] 0 = 0 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hf0]
    have ha_sh := (shiftBreakpoints_mem_omegaSimplex_iff (a := a) (δ := δ)).mpr ha
    have h0_mem : (0 : ℝ) ∈ ⋃ i : Fin k, openPiece (shiftBreakpoints a δ) i := by
      rwa [iUnion_openPiece_eq_compl_singularSet hk ha_sh]
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp h0_mem
    refine ⟨fun _ ↦ i₀, mem_thickenedItinerarySet_iff.mpr ⟨δ, hδ_Icc, ?_⟩⟩
    simp only [mem_itinerarySet_iff, isItinerary_iff, isRegularPt_iff]
    exact ⟨0, ⟨zero_mem_attractingInterval hΦ.isHyperbolicIFS, fun j _ ↦ by rwa [hf_iter0 j]⟩,
      fun j ↦ by rwa [hf_iter0 j.1]⟩
  · have hinfK : (attractingInterval Φ).Infinite := by
      rw [attractingInterval_def]
      exact Set.Icc_infinite (by linarith)
    obtain ⟨x, hx⟩ := (hinfK.sdiff (finite_preimageUnion hΦ a n)).nonempty
    have hx_reg := isRegularPt_iff_mem_diff_preimageUnion.mpr hx
    obtain ⟨ω, hω_open, _⟩ :=
      exists_word_of_forall_notMem_singularSet hk Φ ha (y := x) (r := n)
        (isRegularPt_iff.mp hx_reg).2
    refine ⟨ω, mem_thickenedItinerarySet_iff.mpr ⟨0, ⟨by linarith, by linarith⟩, ?_⟩⟩
    rw [shiftBreakpoints_zero, mem_itinerarySet_iff, isItinerary_iff]
    exact ⟨x, hx_reg, hω_open⟩

/-- **Lemma 2.3 (`lem:entropy`)**: If $(\Phi, a)$ has no singular connections, then
$$\lim_{\varepsilon \to 0^+} \limsup_{n \to \infty}
\frac{1}{n} \log \#\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon) = 0.$$ -/
theorem tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet {k : ℕ}
    {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ}
    (hk : 2 ≤ k) (hΦ : IsInjectiveIFS Φ) (ha : a ∈ omegaSimplex k)
    (hns : ¬ HasSingularConnection Φ a) :
    Filter.Tendsto (fun ε : ℝ ↦ Filter.limsup (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) *
      Real.log ((thickenedItinerarySet Φ a n ε).ncard : ℝ)) Filter.atTop)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let g : ℝ → ℕ → ℝ := fun ε n ↦
    ((1 : ℝ) / (n : ℝ)) * Real.log ((thickenedItinerarySet Φ a n ε).ncard : ℝ)
  have hg_nonneg : ∀ (ε : ℝ) (n : ℕ), 0 < ε → 0 ≤ g ε n := fun ε n hε ↦ by
    have hpos : 1 ≤ (thickenedItinerarySet Φ a n ε).ncard := Nat.succ_le_of_lt
      ((Set.ncard_pos (Set.toFinite _)).mpr (nonempty_thickenedItinerarySet_of_pos hk hΦ ha n hε))
    dsimp [g]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpos))
  have hg_ub : ∀ (ε : ℝ), IsBoundedUnder (· ≤ ·) atTop (g ε) := fun ε ↦ by
    refine ⟨Real.log (k : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hcard : ((thickenedItinerarySet Φ a n ε).ncard : ℝ) ≤ (k : ℝ) ^ n := by
      exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _)).trans
        (by simp : (Set.univ : Set (Fin n → Fin k)).ncard = k ^ n).le
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (thickenedItinerarySet Φ a n ε).ncard) with
      h0 | hpos
    · dsimp [g]
      rw [← h0, Real.log_zero, mul_zero]
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    · dsimp [g]
      have hlog := Real.log_le_log hpos hcard
      rw [Real.log_pow] at hlog
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by field_simp)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let ρ : ℝ := Real.exp (η / 2)
  have hρ : 1 < ρ := Real.one_lt_exp_iff.mpr (by linarith)
  obtain ⟨ε₁, hε₁_pos, C, hC_pos, n₀, hbound⟩ :=
    exists_pos_eventually_ncard_thickenedItinerarySet_le hk hΦ ha hns hρ
  refine ⟨ε₁, hε₁_pos, fun {ε} hε_Ioi hdist ↦ ?_⟩
  have hε_pos : 0 < ε := hε_Ioi
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  have hε_lt : ε < ε₁ := by
    rw [abs_of_pos hε_pos] at hdist
    exact hdist
  have hlim_nonneg : 0 ≤ Filter.limsup (g ε) atTop := Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun n ↦ hg_nonneg ε n hε_pos).frequently (hg_ub ε)
  have hev_le : ∀ᶠ n in atTop, g ε n ≤ 3 * η / 4 := by
    have htend_rhs :
        Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ) + η / 2) atTop (nhds (η / 2)) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const (η / 2)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (htend_rhs.eventually (Iio_mem_nhds (show η / 2 < 3 * η / 4 by linarith)))
    refine Filter.eventually_atTop.mpr ⟨max (max n₀ 1) N₁, fun n hn ↦ ?_⟩
    have hn_n₀ : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hn_N₁ : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hcard_pos : (0 : ℝ) < ((thickenedItinerarySet Φ a n ε).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr
        (nonempty_thickenedItinerarySet_of_pos hk hΦ ha n hε_pos)
    have hmono : ((thickenedItinerarySet Φ a n ε).ncard : ℝ) ≤
        ((thickenedItinerarySet Φ a n ε₁).ncard : ℝ) := by
      exact_mod_cast
        Set.ncard_le_ncard (thickenedItinerarySet_mono Φ a n hε_lt.le) (Set.toFinite _)
    have hlog_le : Real.log ((thickenedItinerarySet Φ a n ε).ncard : ℝ) ≤
        Real.log C + (n : ℝ) * (η / 2) := by
      have h1 := Real.log_le_log hcard_pos (hmono.trans (hbound n hn_n₀))
      rwa [Real.log_mul hC_pos.ne' (pow_pos (by linarith) n).ne',
        Real.log_pow, Real.log_exp] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hg_le : g ε n ≤ Real.log C / (n : ℝ) + η / 2 := by
      dsimp [g]
      exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by field_simp)
    exact hg_le.trans (hN₁ n hn_N₁).le
  have hlim_le : Filter.limsup (g ε) atTop ≤ 3 * η / 4 := Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ (Filter.Eventually.of_forall fun n ↦
      hg_nonneg ε n hε_pos)) hev_le
  rw [abs_of_nonneg hlim_nonneg]
  linarith

end EntropyBoundLemma

/-! ### 3. Concrete Non-Vacuity Witness on `Dynamics.halfContractionIFS` -/

/-- Concrete intended-domain witness for Lemma 2.3 (`lem:entropy`): `Dynamics.halfContractionIFS`
with breakpoint $a = ![3]$ is an injective two-branch IFS with $a \in \Omega_2$ and no singular
connections, so its $\varepsilon$-thickened itinerary entropy vanishes as $\varepsilon \to 0^+$. -/
theorem tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet_halfContractionIFS :
    Filter.Tendsto (fun ε : ℝ ↦ Filter.limsup (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) *
      Real.log ((thickenedItinerarySet Dynamics.halfContractionIFS
        (![3] : Fin (2 - 1) → ℝ) n ε).ncard : ℝ)) Filter.atTop)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hbranch : ∀ (i : Fin 2) (x : ℝ), x ≤ 3 → Dynamics.halfContractionIFS i x < 3 := by
    intro i x hx
    fin_cases i <;> simp [Dynamics.halfContractionIFS_apply] <;> linarith
  have hword : ∀ (n : ℕ), 1 ≤ n → ∀ (ω : Fin n → Fin 2) (x : ℝ), x ≤ 3 →
      wordMap Dynamics.halfContractionIFS ω x < 3 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction m with
    | zero =>
      intro ω x hx
      rw [wordMap_one]
      exact hbranch (ω 0) x hx
    | succ m ih =>
      intro ω x hx
      rw [wordMap_succ_last]
      exact hbranch (ω (Fin.last (m + 1))) _ ((ih (by omega) (ω ∘ Fin.castSucc) x hx).le)
  have hns : ¬ HasSingularConnection Dynamics.halfContractionIFS (![3] : Fin (2 - 1) → ℝ) := by
    rw [hasSingularConnection_iff_exists_eq]
    rintro ⟨n, hn, ω, i, j, hij⟩
    fin_cases i
    fin_cases j
    change wordMap Dynamics.halfContractionIFS ω 3 = 3 at hij
    linarith [hword n hn ω 3 le_rfl]
  have ha : (![3] : Fin (2 - 1) → ℝ) ∈ omegaSimplex 2 := by
    rw [mem_omegaSimplex_iff]
    intro i j hij
    fin_cases i
    fin_cases j
    exact absurd hij (lt_irrefl _)
  exact tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet (by omega)
    isInjectiveIFS_halfContractionIFS ha hns

end Papers.arxiv_2211_14140
