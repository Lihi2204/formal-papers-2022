module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14142.Defs
import Papers.arxiv_2205_14142.Bregman
import Papers.arxiv_2205_14142.BregmanConvex
import Mathlib.Topology.Compactness.Compact

/-!
# 1D Arbitrary Convex Lemma D.2 and 2D Non-Open Non-Closed Counterexample

This module resolves the remaining boundary cases of Lemma D.2 (`lem:non-const_estim`) for
general Bregman divergences on non-open, non-closed convex parameter domains:

* `exists_admissible_ne_of_nonproportional_real`: Lemma D.2 holds on **arbitrary** convex subsets
  `Θ ⊆ ℝ` (open, closed, or half-open) without requiring `Θ` to be open or closed.
* `not_exists_admissible_ne_of_nonproportional_convex`: explicit counterexample in `ℝ²` showing
  that literal Lemma D.2 fails on the non-open, non-closed convex set
  `ceTheta = B(0, 1) ∪ {(-3/5, 4/5), (3/5, 4/5)}` with the cubic Bregman generator
  `ceGen(x, y) = (5/2) x² + (1/2) y² + (5/8) x² y`.
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Arbitrary 1D convex case (`Θ ⊆ ℝ`) of Lemma D.2 -/

/-- On any convex `Θ ⊆ ℝ`, any weighted sum of Bregman divergences against `pts : Fin k → ℝ` in
`Θ` attains a unique global minimum on `Θ` inside the compact interval `[inf pts, sup pts]`. -/
private theorem exists_unique_min_bregman_real {k : ℕ}
    {Θ : Set ℝ} {g gradg : ℝ → ℝ}
    (hg : IsBregmanGenerator Θ g gradg)
    {pts : Fin k → ℝ} (hpts : ∀ j, pts j ∈ Θ)
    {q : Fin k → ℝ} (hq_nn : ∀ j, 0 ≤ q j) {j₀ : Fin k} (hq₀ : 0 < q j₀) :
    let lo : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ pts
    let hi : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ pts
    ∃ xstar ∈ Set.Icc lo hi,
      xstar ∈ Θ ∧
      (∀ y ∈ Θ, ∑ j, q j * bregmanDiv g gradg xstar (pts j) ≤
        ∑ j, q j * bregmanDiv g gradg y (pts j)) ∧
      (∀ y ∈ Θ, ∑ j, q j * bregmanDiv g gradg y (pts j) ≤
        ∑ j, q j * bregmanDiv g gradg xstar (pts j) → y = xstar) := by
  classical
  let lo : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ pts
  let hi : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ pts
  obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' ⟨j₀, Finset.mem_univ j₀⟩ pts
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' ⟨j₀, Finset.mem_univ j₀⟩ pts
  have hlo_mem : lo ∈ Θ := by dsimp only [lo]; rw [hjmin]; exact hpts jmin
  have hhi_mem : hi ∈ Θ := by dsimp only [hi]; rw [hjmax]; exact hpts jmax
  have hlo_le : ∀ j, lo ≤ pts j := fun j => Finset.inf'_le pts (Finset.mem_univ j)
  have hle_hi : ∀ j, pts j ≤ hi := fun j => Finset.le_sup' pts (Finset.mem_univ j)
  have hIcc_sub : Set.Icc lo hi ⊆ Θ :=
    hg.convex.ordConnected.out hlo_mem hhi_mem
  have hIcc_ne : (Set.Icc lo hi).Nonempty := ⟨lo, le_rfl, (hlo_le jmin).trans (hle_hi jmin)⟩
  let f : ℝ → ℝ := fun x => ∑ j, q j * bregmanDiv g gradg x (pts j)
  have hf_cont : ContinuousOn f Θ := by
    have hsum : ∀ s : Finset (Fin k),
        ContinuousOn (fun x => ∑ j ∈ s, q j * bregmanDiv g gradg x (pts j)) Θ := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (continuousOn_const.mul (bregmanDiv_continuousOn_left hg (pts j))).add ih
    exact hsum Finset.univ
  obtain ⟨xstar, hxstar_Icc, hxstar_min⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne (hf_cont.mono hIcc_sub)
  have hxstar_Θ : xstar ∈ Θ := hIcc_sub hxstar_Icc
  have hB_mono_left : ∀ {y a z : ℝ}, y ∈ Θ → a ∈ Θ → z ∈ Θ → y ≤ a → a ≤ z →
      bregmanDiv g gradg a z ≤ bregmanDiv g gradg y z := by
    intro y a z hy ha hz hya haz
    by_cases hyz : y = z
    · have : a = z := le_antisymm haz (hyz ▸ hya)
      rw [hyz, this]
    · have hy_lt_z : y < z := lt_of_le_of_ne (hya.trans haz) hyz
      let t : ℝ := (a - y) / (z - y)
      have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hya) (sub_pos.mpr hy_lt_z).le
      have ht_le1 : t ≤ 1 := (div_le_one (sub_pos.mpr hy_lt_z)).mpr (sub_le_sub_right haz y)
      have ha_eq : a = (1 - t) • y + t • z := by
        dsimp only [t, smul_eq_mul]; field_simp [(sub_pos.mpr hy_lt_z).ne']; ring
      have hc := (bregmanDiv_strictConvexOn_left hg z).convexOn.2 hy hz
        (sub_nonneg.mpr ht_le1) ht_nn (by ring)
      dsimp only at hc
      rw [← ha_eq, smul_eq_mul, smul_eq_mul, bregmanDiv_self, mul_zero, add_zero] at hc
      exact hc.trans (mul_le_of_le_one_left (bregmanDiv_nonneg hg hy hz) (sub_le_self _ ht_nn))
  have hB_mono_right : ∀ {z b y : ℝ}, z ∈ Θ → b ∈ Θ → y ∈ Θ → z ≤ b → b ≤ y →
      bregmanDiv g gradg b z ≤ bregmanDiv g gradg y z := by
    intro z b y hz hb hy hzb hby
    by_cases hzy : z = y
    · subst hzy
      have : b = z := le_antisymm hby hzb
      rw [this]
    · have hz_lt_y : z < y := lt_of_le_of_ne (hzb.trans hby) hzy
      let t : ℝ := (b - z) / (y - z)
      have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hzb) (sub_pos.mpr hz_lt_y).le
      have ht_le1 : t ≤ 1 := (div_le_one (sub_pos.mpr hz_lt_y)).mpr (sub_le_sub_right hby z)
      have hb_eq : b = (1 - t) • z + t • y := by
        dsimp only [t, smul_eq_mul]; field_simp [(sub_pos.mpr hz_lt_y).ne']; ring
      have hc := (bregmanDiv_strictConvexOn_left hg z).convexOn.2 hz hy
        (sub_nonneg.mpr ht_le1) ht_nn (by ring)
      dsimp only at hc
      rw [← hb_eq, smul_eq_mul, smul_eq_mul, bregmanDiv_self, mul_zero, zero_add] at hc
      exact hc.trans (mul_le_of_le_one_left (bregmanDiv_nonneg hg hy hz) ht_le1)
  have hglob : ∀ y ∈ Θ, f xstar ≤ f y := fun y hy => by
    rcases le_total y lo with hylo | hloy
    · have h1 : f xstar ≤ f lo := hxstar_min ⟨le_rfl, (hlo_le jmin).trans (hle_hi jmin)⟩
      have h2 : f lo ≤ f y := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hB_mono_left hy hlo_mem (hpts j) hylo (hlo_le j)) (hq_nn j)
      exact h1.trans h2
    · rcases le_total y hi with hyhi | hhiy
      · exact hxstar_min ⟨hloy, hyhi⟩
      · have h1 : f xstar ≤ f hi := hxstar_min ⟨(hlo_le jmax).trans (hle_hi jmax), le_rfl⟩
        have h2 : f hi ≤ f y := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hB_mono_right (hpts j) hhi_mem hy (hle_hi j) hhiy) (hq_nn j)
        exact h1.trans h2
  have hf_sc : StrictConvexOn ℝ Θ f := by
    refine ⟨hg.convex, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab => ?_⟩
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have hc := (bregmanDiv_strictConvexOn_left hg (pts j)).convexOn.2 hx₁ hx₂ ha.le hb.le hab
      simp only [smul_eq_mul] at hc
      linarith [mul_le_mul_of_nonneg_left hc (hq_nn j)]
    · have hsc := (bregmanDiv_strictConvexOn_left hg (pts j₀)).2 hx₁ hx₂ hne ha hb hab
      simp only [smul_eq_mul] at hsc
      linarith [mul_lt_mul_of_pos_left hsc hq₀]
  have huniq : ∀ y ∈ Θ, f y ≤ f xstar → y = xstar := fun y hy hle => by
    by_contra hne
    let xm := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar
    have hxm : xm ∈ Θ := hg.convex hy hxstar_Θ (by norm_num) (by norm_num) (by norm_num)
    have hlt := hf_sc.2 hy hxstar_Θ hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have hg_xm := hglob xm hxm
    dsimp only [xm] at hg_xm
    simp only [smul_eq_mul] at hg_xm
    linarith
  exact ⟨xstar, hxstar_Icc, hxstar_Θ, hglob, huniq⟩

/-- **Lemma D.2 (`lem:non-const_estim`, arbitrary 1D convex Bregman case)**: on **any** convex
subset `Θ ⊆ ℝ` (open, closed, or half-open) with any Bregman divergence loss `B_g`, if
`p(θ₁, a₁) p(θ₂, a₂) ≠ p(θ₂, a₁) p(θ₁, a₂)` for some `θ₁, θ₂ ∈ Θ` and outcomes `a₁, a₂`, then
there exists an admissible `Θ`-valued estimator `est` with `est a₁ ≠ est a₂`. -/
theorem exists_admissible_ne_of_nonproportional_real {A : Type*} [Fintype A]
    {Θ : Set ℝ} {g gradg : ℝ → ℝ}
    (hg : IsBregmanGenerator Θ g gradg)
    {p : ℝ → A → ℝ} (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {a₁ a₂ : A} {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ)
    (hdet : p θ₁ a₁ * p θ₂ a₂ ≠ p θ₂ a₁ * p θ₁ a₂) :
    ∃ est : A → ℝ, IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est a₁ ≠ est a₂ := by
  classical
  have hθ_ne : θ₁ ≠ θ₂ := fun heq => hdet (by rw [heq, mul_comm])
  suffices hmain : ∀ (u₁ u₂ : ℝ), u₁ ∈ Θ → u₂ ∈ Θ → u₁ ≠ u₂ → 0 < p u₁ a₁ →
      p u₁ a₁ * p u₂ a₂ ≠ p u₂ a₁ * p u₁ a₂ →
      ∃ est : A → ℝ, IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est a₁ ≠ est a₂ by
    by_cases hp11 : 0 < p θ₁ a₁
    · exact hmain θ₁ θ₂ h1 h2 hθ_ne hp11 hdet
    · have hp11_0 : p θ₁ a₁ = 0 := le_antisymm (not_lt.mp hp11) (hp_nn θ₁ h1 a₁)
      have hp21_ne : p θ₂ a₁ ≠ 0 := fun h0 => by simp [hp11_0, h0] at hdet
      have hp21_pos : 0 < p θ₂ a₁ := lt_of_le_of_ne (hp_nn θ₂ h2 a₁) (Ne.symm hp21_ne)
      exact hmain θ₂ θ₁ h2 h1 hθ_ne.symm hp21_pos (fun h => hdet (by linarith))
  intro u₁ u₂ hu₁ hu₂ hu_ne hp11_pos hdet'
  let active : Finset A := Finset.univ.filter fun a => ∃ θ ∈ Θ, 0 < p θ a
  let extra : Finset A := active.filter fun a => p u₁ a = 0 ∧ p u₂ a = 0
  let eExtra : Fin extra.card ≃ {a : A // a ∈ extra} := (extra.equivFin).symm
  let k : ℕ := 2 + extra.card
  let extraPt : {a : A // a ∈ extra} → ℝ := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose
  have hextraPt_spec : ∀ a : {a : A // a ∈ extra},
      extraPt a ∈ Θ ∧ 0 < p (extraPt a) a.1 := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose_spec
  let pts : Fin k → ℝ := fun j =>
    if hj0 : j.1 = 0 then u₁
    else if hj1 : j.1 = 1 then u₂
    else extraPt (eExtra ⟨j.1 - 2, by omega⟩)
  have hpts_mem : ∀ j : Fin k, pts j ∈ Θ := fun j => by
    dsimp only [pts]; split_ifs
    · exact hu₁
    · exact hu₂
    · exact (hextraPt_spec _).1
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hpts0 : pts j0 = u₁ := by simp [pts, j0]
  have hpts1 : pts j1 = u₂ := by simp [pts, j1]
  have hact_ex : ∀ a ∈ active, ∃ j : Fin k, 0 < p (pts j) a := by
    intro a ha
    by_cases hp1 : 0 < p u₁ a
    · exact ⟨j0, by simpa [hpts0] using hp1⟩
    · by_cases hp2 : 0 < p u₂ a
      · exact ⟨j1, by simpa [hpts1] using hp2⟩
      · have hex : a ∈ extra := Finset.mem_filter.mpr ⟨ha,
          le_antisymm (not_lt.mp hp1) (hp_nn u₁ hu₁ a),
          le_antisymm (not_lt.mp hp2) (hp_nn u₂ hu₂ a)⟩
        let idx := eExtra.symm ⟨a, hex⟩
        refine ⟨⟨2 + idx.1, by omega⟩, ?_⟩
        have hpt : pts ⟨2 + idx.1, by omega⟩ = extraPt ⟨a, hex⟩ := by
          simp only [pts]
          have hne0 : 2 + idx.1 ≠ 0 := by omega
          have hne1 : 2 + idx.1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hfin : (⟨2 + idx.1 - 2, by omega⟩ : Fin extra.card) = idx := by ext; simp
          rw [hfin, Equiv.apply_symm_apply]
        rw [hpt]
        exact (hextraPt_spec ⟨a, hex⟩).2
  have ha₁_act : a₁ ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hp11_pos⟩
  have ha₂_act : a₂ ∈ active := by
    by_cases hp12 : 0 < p u₁ a₂
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hp12⟩
    · have hp12_0 : p u₁ a₂ = 0 := le_antisymm (not_lt.mp hp12) (hp_nn u₁ hu₁ a₂)
      have hp22_ne : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp12_0, h0] at hdet'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, hu₂,
        lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hp22_ne)⟩
  -- Compact interval `K_seg = [min u₁ u₂, max u₁ u₂]` for 2-point minimizers and `K_all = [lo, hi]`
  let twoPts : Fin 2 → ℝ := ![u₁, u₂]
  have htwoPts : ∀ j : Fin 2, twoPts j ∈ Θ := fun j => by fin_cases j <;> simp [twoPts, hu₁, hu₂]
  let K_seg : Set ℝ := Set.Icc (min u₁ u₂) (max u₁ u₂)
  have hK_seg_sub : K_seg ⊆ Θ := by
    have hmin_mem : min u₁ u₂ ∈ Θ := by rcases min_choice u₁ u₂ with h | h <;> rw [h] <;> assumption
    have hmax_mem : max u₁ u₂ ∈ Θ := by rcases max_choice u₁ u₂ with h | h <;> rw [h] <;> assumption
    exact hg.convex.ordConnected.out hmin_mem hmax_mem
  have hψ_ex : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ xstar ∈ K_seg,
      xstar ∈ Θ ∧
      (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg xstar u₁ + t * bregmanDiv g gradg xstar u₂ ≤
        (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂) ∧
      (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂ ≤
        (1 - t) * bregmanDiv g gradg xstar u₁ + t * bregmanDiv g gradg xstar u₂ →
        y = xstar) := fun t ht => by
    let q : Fin 2 → ℝ := ![1 - t, t]
    have hq_nn : ∀ j : Fin 2, 0 ≤ q j := fun j => by
      fin_cases j
      · exact sub_nonneg.mpr ht.2
      · exact ht.1
    have hpos_j : ∃ j₀ : Fin 2, 0 < q j₀ := by
      by_cases ht0 : t = 0
      · exact ⟨0, by simp [q, ht0]⟩
      · exact ⟨1, by simpa [q] using lt_of_le_of_ne ht.1 (Ne.symm ht0)⟩
    obtain ⟨j₀, hj₀⟩ := hpos_j
    obtain ⟨xstar, hxstar_I, hxstar_Θ, hmin, huniq⟩ :=
      exists_unique_min_bregman_real hg htwoPts hq_nn hj₀
    have hI_sub : Set.Icc (Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ twoPts)
        (Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ twoPts) ⊆ K_seg := by
      intro z hz
      have hlo : min u₁ u₂ ≤ Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ twoPts := by
        refine Finset.le_inf' _ _ fun j _ => ?_
        fin_cases j
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hhi : Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ twoPts ≤ max u₁ u₂ := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact ⟨hlo.trans hz.1, hz.2.trans hhi⟩
    refine ⟨xstar, hI_sub hxstar_I, hxstar_Θ, fun y hy => ?_, fun y hy => ?_⟩
    · simpa [q, twoPts, Fin.sum_univ_two] using hmin y hy
    · simpa [q, twoPts, Fin.sum_univ_two] using huniq y hy
  let ψ : ℝ → ℝ := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hψ_ex t ht).choose else u₁
  have hψ_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψ t ∈ K_seg ∧ ψ t ∈ Θ ∧
      (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg (ψ t) u₁ + t * bregmanDiv g gradg (ψ t) u₂ ≤
        (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂) ∧
      (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂ ≤
        (1 - t) * bregmanDiv g gradg (ψ t) u₁ + t * bregmanDiv g gradg (ψ t) u₂ →
        y = ψ t) := fun t ht => by
    simp only [ψ, ht, ↓reduceDIte]
    exact (hψ_ex t ht).choose_spec
  have hs_ex : ∃ s : ℝ, 0 < s ∧
      let x₁₀ := ψ (s * p u₂ a₁ / (p u₁ a₁ + s * p u₂ a₁))
      let x₂₀ := ψ (s * p u₂ a₂ / (p u₁ a₂ + s * p u₂ a₂))
      x₁₀ ∈ K_seg ∧ x₂₀ ∈ K_seg ∧ x₁₀ ∈ Θ ∧ x₂₀ ∈ Θ ∧ x₁₀ ≠ x₂₀ ∧
      (∀ y ∈ Θ, p u₁ a₁ * bregmanDiv g gradg x₁₀ u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x₁₀ u₂ ≤
        p u₁ a₁ * bregmanDiv g gradg y u₁ + (s * p u₂ a₁) * bregmanDiv g gradg y u₂) ∧
      (∀ y ∈ Θ, p u₁ a₁ * bregmanDiv g gradg y u₁ + (s * p u₂ a₁) * bregmanDiv g gradg y u₂ ≤
        p u₁ a₁ * bregmanDiv g gradg x₁₀ u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x₁₀ u₂ →
        y = x₁₀) ∧
      (∀ y ∈ Θ, p u₁ a₂ * bregmanDiv g gradg x₂₀ u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x₂₀ u₂ ≤
        p u₁ a₂ * bregmanDiv g gradg y u₁ + (s * p u₂ a₂) * bregmanDiv g gradg y u₂) ∧
      (∀ y ∈ Θ, p u₁ a₂ * bregmanDiv g gradg y u₁ + (s * p u₂ a₂) * bregmanDiv g gradg y u₂ ≤
        p u₁ a₂ * bregmanDiv g gradg x₂₀ u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x₂₀ u₂ →
        y = x₂₀) := by
    by_cases hp12 : 0 < p u₁ a₂
    · by_cases hp21 : p u₂ a₁ = 0
      · have hp22_pos : 0 < p u₂ a₂ := by
          have hne0 : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp21, h0] at hdet'
          exact lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hne0)
        refine ⟨1, zero_lt_one, ?_⟩
        have ht1_0 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) = 0 := by simp [hp21]
        have ht2_pos : 0 < (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) :=
          div_pos (by linarith) (by linarith)
        have ht2_lt1 : (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        obtain ⟨hx1_K, hx1_mem, hmin1, huniq1⟩ := hψ_spec 0 ⟨le_rfl, zero_le_one⟩
        obtain ⟨hx2_K, hx2_mem, hmin2, huniq2⟩ := hψ_spec _ ⟨ht2_pos.le, ht2_lt1.le⟩
        have hψ0_eq : ψ 0 = u₁ :=
          (huniq1 u₁ hu₁ (by simp [bregmanDiv_self, bregmanDiv_nonneg hg hx1_mem hu₁])).symm
        have hψ2_ne : ψ ((1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂)) ≠ u₁ :=
          twoPoint_min_ne_left hg hu₁ hu₂ hu_ne ⟨ht2_pos, ht2_lt1⟩ hmin2
        refine ⟨by rw [ht1_0]; exact hx1_K, hx2_K, by rw [ht1_0]; exact hx1_mem, hx2_mem,
          by rw [ht1_0, hψ0_eq]; exact hψ2_ne.symm, ?_, ?_, ?_, ?_⟩
        · intro y hy; rw [ht1_0, hψ0_eq]; rw [hp21]
          simp [mul_nonneg hp11_pos.le (bregmanDiv_nonneg hg hy hu₁)]
        · intro y hy hle; rw [ht1_0, hψ0_eq] at hle ⊢; rw [hp21] at hle
          simp only [mul_zero, zero_mul, add_zero] at hle
          have hB0 : bregmanDiv g gradg y u₁ ≤ 0 := by
            have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hp11_pos).le
            simpa [bregmanDiv_self, hp11_pos.ne'] using this
          exact (bregmanDiv_eq_zero_iff hg hy hu₁).mp
            (le_antisymm hB0 (bregmanDiv_nonneg hg hy hu₁))
        · intro y hy
          have hS : 0 < p u₁ a₂ + p u₂ a₂ := by linarith
          have hm := mul_le_mul_of_nonneg_left (hmin2 y hy) hS.le
          rw [one_mul, mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
          simpa only [one_mul] using hm
        · intro y hy hle
          have hS : 0 < p u₁ a₂ + p u₂ a₂ := by linarith
          have hle' : p u₁ a₂ * bregmanDiv g gradg y u₁ + p u₂ a₂ * bregmanDiv g gradg y u₂ ≤
              p u₁ a₂ * bregmanDiv g gradg (ψ ((1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂))) u₁ +
                p u₂ a₂ * bregmanDiv g gradg
                  (ψ ((1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂))) u₂ := by
            simpa only [one_mul] using hle
          have hm := mul_le_mul_of_nonneg_left hle' (inv_pos.mpr hS).le
          rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
          exact huniq2 y hy (by simpa only [one_mul] using hm)
      · by_cases hp22 : p u₂ a₂ = 0
        · have hp21_pos : 0 < p u₂ a₁ := lt_of_le_of_ne (hp_nn u₂ hu₂ a₁) (Ne.symm hp21)
          refine ⟨1, zero_lt_one, ?_⟩
          have ht2_0 : (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) = 0 := by simp [hp22]
          have ht1_pos : 0 < (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) :=
            div_pos (by linarith) (by linarith)
          have ht1_lt1 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) < 1 := by
            rw [div_lt_one (by linarith)]; linarith
          obtain ⟨hx1_K, hx1_mem, hmin1, huniq1⟩ := hψ_spec _ ⟨ht1_pos.le, ht1_lt1.le⟩
          obtain ⟨hx2_K, hx2_mem, hmin2, huniq2⟩ := hψ_spec 0 ⟨le_rfl, zero_le_one⟩
          have hψ0_eq : ψ 0 = u₁ :=
            (huniq2 u₁ hu₁ (by simp [bregmanDiv_self, bregmanDiv_nonneg hg hx2_mem hu₁])).symm
          have hψ1_ne : ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁)) ≠ u₁ :=
            twoPoint_min_ne_left hg hu₁ hu₂ hu_ne ⟨ht1_pos, ht1_lt1⟩ hmin1
          refine ⟨hx1_K, by rw [ht2_0]; exact hx2_K, hx1_mem, by rw [ht2_0]; exact hx2_mem,
            by rw [ht2_0, hψ0_eq]; exact hψ1_ne, ?_, ?_, ?_, ?_⟩
          · intro y hy
            have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith
            have hm := mul_le_mul_of_nonneg_left (hmin1 y hy) hS.le
            rw [one_mul, mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
            simpa only [one_mul] using hm
          · intro y hy hle
            have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith
            have hle' : p u₁ a₁ * bregmanDiv g gradg y u₁ + p u₂ a₁ * bregmanDiv g gradg y u₂ ≤
                p u₁ a₁ * bregmanDiv g gradg
                  (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₁ +
                  p u₂ a₁ * bregmanDiv g gradg
                    (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₂ := by
              simpa only [one_mul] using hle
            have hm := mul_le_mul_of_nonneg_left hle' (inv_pos.mpr hS).le
            rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
            exact huniq1 y hy (by simpa only [one_mul] using hm)
          · intro y hy; rw [ht2_0, hψ0_eq]; rw [hp22]
            simp [mul_nonneg hp12.le (bregmanDiv_nonneg hg hy hu₁)]
          · intro y hy hle; rw [ht2_0, hψ0_eq] at hle ⊢; rw [hp22] at hle
            simp only [mul_zero, zero_mul, add_zero] at hle
            have hB0 : bregmanDiv g gradg y u₁ ≤ 0 := by
              have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hp12).le
              simpa [bregmanDiv_self, hp12.ne'] using this
            exact (bregmanDiv_eq_zero_iff hg hy hu₁).mp
              (le_antisymm hB0 (bregmanDiv_nonneg hg hy hu₁))
        · have hp21_pos : 0 < p u₂ a₁ := lt_of_le_of_ne (hp_nn u₂ hu₂ a₁) (Ne.symm hp21)
          have hp22_pos : 0 < p u₂ a₂ := lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hp22)
          let r₁ : ℝ := p u₂ a₁ / p u₁ a₁
          let r₂ : ℝ := p u₂ a₂ / p u₁ a₂
          have hr₁_pos : 0 < r₁ := div_pos hp21_pos hp11_pos
          have hr₂_pos : 0 < r₂ := div_pos hp22_pos hp12
          have hr_ne : r₁ ≠ r₂ := fun heq => hdet' (by
            dsimp only [r₁, r₂] at heq
            field_simp [hp11_pos.ne', hp12.ne'] at heq
            linarith)
          have hu₁_Kseg : u₁ ∈ K_seg := ⟨min_le_left _ _, le_max_left _ _⟩
          obtain ⟨s, hs_pos, ht1_mem, ht2_mem, hψ_ne⟩ := exists_twoPoint_scale_ne hg hu₁ hu₂ hu_ne
            isCompact_Icc hK_seg_sub hu₁_Kseg ψ
            (fun t ht => (hψ_spec t ⟨ht.1, ht.2.trans (by norm_num)⟩).1)
            (fun t ht y hy => (hψ_spec t ⟨ht.1, ht.2.trans (by norm_num)⟩).2.2.1 y hy)
            hr₁_pos hr₂_pos hr_ne
          have ht1_eq : s * p u₂ a₁ / (p u₁ a₁ + s * p u₂ a₁) = r₁ * s / (1 + r₁ * s) := by
            dsimp only [r₁]; field_simp [hp11_pos.ne']
          have ht2_eq : s * p u₂ a₂ / (p u₁ a₂ + s * p u₂ a₂) = r₂ * s / (1 + r₂ * s) := by
            dsimp only [r₂]; field_simp [hp12.ne']
          rw [← ht1_eq] at ht1_mem hψ_ne
          rw [← ht2_eq] at ht2_mem hψ_ne
          obtain ⟨hx1_K, hx1_mem, hmin1, huniq1⟩ :=
            hψ_spec _ ⟨ht1_mem.1, ht1_mem.2.trans (by norm_num)⟩
          obtain ⟨hx2_K, hx2_mem, hmin2, huniq2⟩ :=
            hψ_spec _ ⟨ht2_mem.1, ht2_mem.2.trans (by norm_num)⟩
          refine ⟨s, hs_pos, hx1_K, hx2_K, hx1_mem, hx2_mem, hψ_ne, ?_, ?_, ?_, ?_⟩
          · intro y hy
            have hS : 0 < p u₁ a₁ + s * p u₂ a₁ := by positivity
            have hm := mul_le_mul_of_nonneg_left (hmin1 y hy) hS.le
            rwa [mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
          · intro y hy hle
            have hS : 0 < p u₁ a₁ + s * p u₂ a₁ := by positivity
            have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hS).le
            rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
            exact huniq1 y hy hm
          · intro y hy
            have hS : 0 < p u₁ a₂ + s * p u₂ a₂ := by positivity
            have hm := mul_le_mul_of_nonneg_left (hmin2 y hy) hS.le
            rwa [mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
          · intro y hy hle
            have hS : 0 < p u₁ a₂ + s * p u₂ a₂ := by positivity
            have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hS).le
            rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
            exact huniq2 y hy hm
    · have hp12_0 : p u₁ a₂ = 0 := le_antisymm (not_lt.mp hp12) (hp_nn u₁ hu₁ a₂)
      have hp22_pos : 0 < p u₂ a₂ := by
        have hne0 : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp12_0, h0] at hdet'
        exact lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hne0)
      refine ⟨1, zero_lt_one, ?_⟩
      have ht1_nn : 0 ≤ (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) :=
        div_nonneg (mul_nonneg zero_le_one (hp_nn u₂ hu₂ a₁)) (by linarith [hp_nn u₂ hu₂ a₁])
      have ht1_lt1 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) < 1 := by
        rw [div_lt_one (by linarith [hp_nn u₂ hu₂ a₁])]; linarith
      have ht2_1 : (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) = 1 := by
        rw [hp12_0, zero_add, one_mul, div_self hp22_pos.ne']
      obtain ⟨hx1_K, hx1_mem, hmin1, huniq1⟩ := hψ_spec _ ⟨ht1_nn, ht1_lt1.le⟩
      obtain ⟨hx2_K, hx2_mem, hmin2, huniq2⟩ := hψ_spec 1 ⟨zero_le_one, le_rfl⟩
      have hψ1_eq : ψ 1 = u₂ :=
        (huniq2 u₂ hu₂ (by simp [bregmanDiv_self, bregmanDiv_nonneg hg hx2_mem hu₂])).symm
      have hψ1_ne_u₂ : ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁)) ≠ u₂ := by
        by_cases hp21 : p u₂ a₁ = 0
        · have ht1_0 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) = 0 := by simp [hp21]
          have h0_mem := (hψ_spec 0 ⟨le_rfl, zero_le_one⟩).2.1
          have h0_eq : ψ 0 = u₁ := ((hψ_spec 0 ⟨le_rfl, zero_le_one⟩).2.2.2 u₁ hu₁
            (by simp [bregmanDiv_self, bregmanDiv_nonneg hg h0_mem hu₁])).symm
          rw [ht1_0, h0_eq]; exact hu_ne
        · have hp21_pos : 0 < p u₂ a₁ := lt_of_le_of_ne (hp_nn u₂ hu₂ a₁) (Ne.symm hp21)
          have ht1_pos : 0 < (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) :=
            div_pos (by linarith) (by linarith)
          have h1sub_pos : 0 < 1 - (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) := by linarith
          refine twoPoint_min_ne_left hg hu₂ hu₁ hu_ne.symm ⟨h1sub_pos, by linarith⟩ ?_
          intro y hy; linarith [hmin1 y hy]
      refine ⟨hx1_K, by rw [ht2_1]; exact hx2_K, hx1_mem, by rw [ht2_1]; exact hx2_mem,
        by rw [ht2_1, hψ1_eq]; exact hψ1_ne_u₂, ?_, ?_, ?_, ?_⟩
      · intro y hy
        have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith [hp_nn u₂ hu₂ a₁]
        have hm := mul_le_mul_of_nonneg_left (hmin1 y hy) hS.le
        rw [one_mul, mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
        simpa only [one_mul] using hm
      · intro y hy hle
        have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith [hp_nn u₂ hu₂ a₁]
        have hle' : p u₁ a₁ * bregmanDiv g gradg y u₁ + p u₂ a₁ * bregmanDiv g gradg y u₂ ≤
            p u₁ a₁ * bregmanDiv g gradg
              (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₁ +
              p u₂ a₁ * bregmanDiv g gradg
                (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₂ := by
          simpa only [one_mul] using hle
        have hm := mul_le_mul_of_nonneg_left hle' (inv_pos.mpr hS).le
        rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
        exact huniq1 y hy (by simpa only [one_mul] using hm)
      · intro y hy; rw [ht2_1, hψ1_eq]; rw [hp12_0]
        simp [mul_nonneg hp22_pos.le (bregmanDiv_nonneg hg hy hu₂)]
      · intro y hy hle; rw [ht2_1, hψ1_eq] at hle ⊢; rw [hp12_0] at hle
        simp only [zero_mul, one_mul, zero_add, bregmanDiv_self, mul_zero] at hle
        have hB0 : bregmanDiv g gradg y u₂ ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hp22_pos).le
          simpa [hp22_pos.ne'] using this
        exact (bregmanDiv_eq_zero_iff hg hy hu₂).mp
          (le_antisymm hB0 (bregmanDiv_nonneg hg hy hu₂))
  obtain ⟨s, hs_pos, hx₁₀_Kseg, hx₂₀_Kseg, hx₁₀_mem, hx₂₀_mem, hx_ne,
    hmin₁₀, huniq₁₀, hmin₂₀, huniq₂₀⟩ := hs_ex
  let x₁₀ : ℝ := ψ (s * p u₂ a₁ / (p u₁ a₁ + s * p u₂ a₁))
  let x₂₀ : ℝ := ψ (s * p u₂ a₂ / (p u₁ a₂ + s * p u₂ a₂))
  let lo : ℝ := Finset.univ.inf' ⟨j0, Finset.mem_univ j0⟩ pts
  let hi : ℝ := Finset.univ.sup' ⟨j0, Finset.mem_univ j0⟩ pts
  obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' ⟨j0, Finset.mem_univ j0⟩ pts
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' ⟨j0, Finset.mem_univ j0⟩ pts
  have hlo_mem : lo ∈ Θ := by dsimp only [lo]; rw [hjmin]; exact hpts_mem jmin
  have hhi_mem : hi ∈ Θ := by dsimp only [hi]; rw [hjmax]; exact hpts_mem jmax
  have hK_all_sub : Set.Icc lo hi ⊆ Θ := hg.convex.ordConnected.out hlo_mem hhi_mem
  have hKseg_le : K_seg ⊆ Set.Icc lo hi := fun z hz => by
    have hlo1 : lo ≤ u₁ := by simpa [hpts0] using Finset.inf'_le pts (Finset.mem_univ j0)
    have hlo2 : lo ≤ u₂ := by simpa [hpts1] using Finset.inf'_le pts (Finset.mem_univ j1)
    have hhi1 : u₁ ≤ hi := by simpa [hpts0] using Finset.le_sup' pts (Finset.mem_univ j0)
    have hhi2 : u₂ ≤ hi := by simpa [hpts1] using Finset.le_sup' pts (Finset.mem_univ j1)
    exact ⟨(le_min hlo1 hlo2).trans hz.1, hz.2.trans (max_le hhi1 hhi2)⟩
  have hx₁₀_Icc : x₁₀ ∈ Set.Icc lo hi := hKseg_le hx₁₀_Kseg
  have hx₂₀_Icc : x₂₀ ∈ Set.Icc lo hi := hKseg_le hx₂₀_Kseg
  let tailFn : A → ℝ → ℝ := fun a x =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1), p (pts j) a * bregmanDiv g gradg x (pts j)
  have htail_nn : ∀ a, ∀ x ∈ Θ, 0 ≤ tailFn a x := fun a x hx =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp_nn (pts j) (hpts_mem j) a) (bregmanDiv_nonneg hg hx (hpts_mem j))
  have hε_sep : 0 < dist x₁₀ x₂₀ / 2 := half_pos (dist_pos.mpr hx_ne)
  have hf₀₁_cont : ContinuousOn (fun x =>
      p u₁ a₁ * bregmanDiv g gradg x u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x u₂)
      (Set.Icc lo hi) :=
    ((continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₁).mono hK_all_sub)).add
      (continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₂).mono hK_all_sub)))
  have hf₀₂_cont : ContinuousOn (fun x =>
      p u₁ a₂ * bregmanDiv g gradg x u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x u₂)
      (Set.Icc lo hi) :=
    ((continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₁).mono hK_all_sub)).add
      (continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₂).mono hK_all_sub)))
  obtain ⟨δ₁, hδ₁_pos, hclose₁⟩ := argmin_close_of_perturbation isCompact_Icc hf₀₁_cont
    (fun x hx => htail_nn a₁ x (hK_all_sub hx)) hx₁₀_Icc
    (fun y hy => hmin₁₀ y (hK_all_sub hy)) (fun y hy => huniq₁₀ y (hK_all_sub hy)) hε_sep
  obtain ⟨δ₂, hδ₂_pos, hclose₂⟩ := argmin_close_of_perturbation isCompact_Icc hf₀₂_cont
    (fun x hx => htail_nn a₂ x (hK_all_sub hx)) hx₂₀_Icc
    (fun y hy => hmin₂₀ y (hK_all_sub hy)) (fun y hy => huniq₂₀ y (hK_all_sub hy)) hε_sep
  let δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
  have hδ_le1' : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le2' : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let W : Fin k → ℝ := fun j =>
    if j.1 = 0 then 1 else if j.1 = 1 then s else δ
  have hW_pos : ∀ j : Fin k, 0 < W j := fun j => by
    dsimp only [W]; split_ifs
    · exact zero_lt_one
    · exact hs_pos
    · exact hδ_pos
  have hsum_split : ∀ (a : A) (x : ℝ),
      ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg x (pts j) =
        (p u₁ a * bregmanDiv g gradg x u₁ + (s * p u₂ a) * bregmanDiv g gradg x u₂) +
          δ * tailFn a x := fun a x => by
    have hpart : Finset.univ = ({j0, j1} : Finset (Fin k)) ∪
        Finset.univ.filter (fun j : Fin k => 2 ≤ j.1) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : j.1 = 0
      · left; left; exact Fin.ext h0
      · by_cases h1' : j.1 = 1
        · left; right; exact Fin.ext h1'
        · right; omega
    have hdisj : Disjoint ({j0, j1} : Finset (Fin k))
        (Finset.univ.filter (fun j : Fin k => 2 ≤ j.1)) := by
      rw [Finset.disjoint_left]
      intro j hj h2'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2'
      rcases hj with rfl | rfl <;> simp [j0, j1] at h2'
    have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_pair hj01]
    have hW0 : W j0 = 1 := by simp [W, j0]
    have hW1 : W j1 = s := by simp [W, j1]
    rw [hW0, hW1, hpts0, hpts1, one_mul]
    have htail_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
        (W j * p (pts j) a) * bregmanDiv g gradg x (pts j) = δ * tailFn a x := by
      dsimp only [tailFn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hWj : W j = δ := by
        dsimp only [W]; split_ifs <;> first | omega | rfl
      rw [hWj]; ring
    rw [htail_eq]
  have hopt_act : ∀ a ∈ active, ∃ xstar ∈ Set.Icc lo hi,
      xstar ∈ Θ ∧
      (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j)) ∧
      (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) → y = xstar) := by
    intro a ha
    obtain ⟨j₀, hj₀_pos⟩ := hact_ex a ha
    exact exists_unique_min_bregman_real hg hpts_mem
      (fun j => mul_nonneg (hW_pos j).le (hp_nn (pts j) (hpts_mem j) a))
      (mul_pos (hW_pos j₀) hj₀_pos)
  let est : A → ℝ := fun a => if ha : a ∈ active then (hopt_act a ha).choose else u₁
  have hest_mem : ∀ a, est a ∈ Θ := fun a => by
    dsimp only [est]; split_ifs with ha
    · exact (hopt_act a ha).choose_spec.2.1
    · exact hu₁
  have hadm : IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est :=
    admissible_of_unique_active_min' hp_nn hpts_mem hW_pos hest_mem
      (fun a ha y hy => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simpa only [est, ha', ↓reduceDIte] using (hopt_act a ha').choose_spec.2.2.1 y hy)
      (fun a ha y hy hle => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simp only [est, ha', ↓reduceDIte] at hle ⊢
        exact (hopt_act a ha').choose_spec.2.2.2 y hy hle)
  have hne_est : est a₁ ≠ est a₂ := by
    have he1_Icc : est a₁ ∈ Set.Icc lo hi := by
      simpa only [est, ha₁_act, ↓reduceDIte] using (hopt_act a₁ ha₁_act).choose_spec.1
    have he2_Icc : est a₂ ∈ Set.Icc lo hi := by
      simpa only [est, ha₂_act, ↓reduceDIte] using (hopt_act a₂ ha₂_act).choose_spec.1
    have hmin1_sp : ∀ y ∈ Set.Icc lo hi,
        (p u₁ a₁ * bregmanDiv g gradg (est a₁) u₁ +
            (s * p u₂ a₁) * bregmanDiv g gradg (est a₁) u₂) + δ * tailFn a₁ (est a₁) ≤
          (p u₁ a₁ * bregmanDiv g gradg y u₁ +
            (s * p u₂ a₁) * bregmanDiv g gradg y u₂) + δ * tailFn a₁ y := fun y hy => by
      simpa only [est, ha₁_act, ↓reduceDIte, hsum_split] using
        (hopt_act a₁ ha₁_act).choose_spec.2.2.1 y (hK_all_sub hy)
    have hmin2_sp : ∀ y ∈ Set.Icc lo hi,
        (p u₁ a₂ * bregmanDiv g gradg (est a₂) u₁ +
            (s * p u₂ a₂) * bregmanDiv g gradg (est a₂) u₂) + δ * tailFn a₂ (est a₂) ≤
          (p u₁ a₂ * bregmanDiv g gradg y u₁ +
            (s * p u₂ a₂) * bregmanDiv g gradg y u₂) + δ * tailFn a₂ y := fun y hy => by
      simpa only [est, ha₂_act, ↓reduceDIte, hsum_split] using
        (hopt_act a₂ ha₂_act).choose_spec.2.2.1 y (hK_all_sub hy)
    have hd1 : dist (est a₁) x₁₀ < dist x₁₀ x₂₀ / 2 :=
      hclose₁ δ hδ_pos hδ_le1' (est a₁) he1_Icc hmin1_sp
    have hd2 : dist (est a₂) x₂₀ < dist x₁₀ x₂₀ / 2 :=
      hclose₂ δ hδ_pos hδ_le2' (est a₂) he2_Icc hmin2_sp
    intro heq
    have htri := dist_triangle x₁₀ (est a₁) x₂₀
    rw [heq] at hd1 htri
    rw [dist_comm x₁₀ (est a₂)] at htri
    linarith
  exact ⟨est, hadm, hne_est⟩

/-! ### Counterexample to literal Lemma D.2 on non-open, non-closed convex `Θ ⊆ ℝ²` -/

/-- First boundary witness `(-3/5, 4/5)` in the 2D non-open, non-closed convex domain `ceTheta`. -/
@[expose] noncomputable def ceU1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-3 / 5, 4 / 5]

/-- Second boundary witness `(3/5, 4/5)` in the 2D non-open, non-closed convex domain `ceTheta`. -/
@[expose] noncomputable def ceU2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 5, 4 / 5]

/-- Non-open, non-closed convex subset `B(0, 1) ∪ {(-3/5, 4/5), (3/5, 4/5)} ⊆ ℝ²`. -/
@[expose] noncomputable def ceTheta : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1 ∪ {ceU1, ceU2}

/-- Smooth strictly convex cubic Bregman generator `g(x, y) = (5/2) x² + (1/2) y² + (5/8) x² y`
on `ceTheta`. -/
@[expose] noncomputable def ceGen (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (5 / 2 : ℝ) * (z 0) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2 + (5 / 8 : ℝ) * (z 0) ^ 2 * z 1

/-- Gradient `∇ceGen(x, y) = (5x + (5/4)xy, y + (5/8)x²)` of `ceGen`. -/
@[expose] noncomputable def ceGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 * z 0 + (5 / 4 : ℝ) * z 0 * z 1, z 1 + (5 / 8 : ℝ) * (z 0) ^ 2]

/-- Three-outcome probability family `ceProb` that is non-proportional on `ceU1, ceU2` and puts
full probability on outcome `2` on the interior `B(0, 1)`. -/
@[expose] noncomputable def ceProb (θ : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  if θ = ceU1 then ![2 / 3, 1 / 3, 0]
  else if θ = ceU2 then ![1 / 3, 2 / 3, 0]
  else ![0, 0, 1]

private theorem norm_sq_euclid2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem inner_euclid2 (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem ceTheta_subset_closedBall :
    ceTheta ⊆ Metric.closedBall 0 1 := by
  intro z hz
  rcases hz with hz_ball | hpt
  · exact Metric.ball_subset_closedBall hz_ball
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hsq1 : ‖ceU1‖ ^ 2 = 1 := by
      rw [norm_sq_euclid2]; simp [ceU1]; norm_num
    have hsq2 : ‖ceU2‖ ^ 2 = 1 := by
      rw [norm_sq_euclid2]; simp [ceU2]; norm_num
    rcases hpt with rfl | rfl
    · nlinarith [norm_nonneg ceU1]
    · nlinarith [norm_nonneg ceU2]

private theorem ceTheta_convex : Convex ℝ ceTheta := by
  intro x hx y hy a b ha hb hab
  by_cases hxy : x = y
  · subst hxy
    have hcomb : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    rwa [hcomb]
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hy
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        simpa [hb0, ha1] using hx
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        left
        rw [Metric.mem_ball, dist_zero_right]
        have hx1 : ‖x‖ ≤ 1 := by
          have := Metric.mem_closedBall.mp (ceTheta_subset_closedBall hx)
          rwa [dist_zero_right] at this
        have hy1 : ‖y‖ ≤ 1 := by
          have := Metric.mem_closedBall.mp (ceTheta_subset_closedBall hy)
          rwa [dist_zero_right] at this
        have hsq : ‖a • x + b • y‖ ^ 2 < 1 := by
          have hsub : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
          have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
              Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right,
              norm_sub_sq_real]
            have ha' : a ^ 2 = a - a * b := by nlinarith
            have hb' : b ^ 2 = b - a * b := by nlinarith
            nlinarith
          have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
          have hysq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
          have h1 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 ≤ 1 := by nlinarith
          have h2 : 0 < a * b * ‖x - y‖ ^ 2 := mul_pos (mul_pos ha_pos hb_pos) hsub
          linarith
        nlinarith [norm_nonneg (a • x + b • y)]

private theorem bregmanDiv_ceGen_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    bregmanDiv ceGen ceGrad p q =
      (5 / 2 + 5 / 8 * p 1) * (p 0 - q 0) ^ 2 +
        (5 / 4 : ℝ) * q 0 * (p 0 - q 0) * (p 1 - q 1) +
        (1 / 2 : ℝ) * (p 1 - q 1) ^ 2 := by
  simp only [bregmanDiv, ceGen, inner_euclid2]
  have hg0 : ceGrad q 0 = 5 * q 0 + 5 / 4 * q 0 * q 1 := by simp [ceGrad]
  have hg1 : ceGrad q 1 = q 1 + 5 / 8 * q 0 ^ 2 := by simp [ceGrad]
  have hs0 : (p - q) 0 = p 0 - q 0 := rfl
  have hs1 : (p - q) 1 = p 1 - q 1 := rfl
  rw [hg0, hg1, hs0, hs1]
  ring

private theorem bregmanDiv_ceGen_pos {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.closedBall 0 1) (hq : q ∈ Metric.closedBall 0 1) (hne : p ≠ q) :
    0 < bregmanDiv ceGen ceGrad p q := by
  rw [bregmanDiv_ceGen_eq]
  have hp_sq : (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := by
    rw [← norm_sq_euclid2]; have h := Metric.mem_closedBall.mp hp; rw [dist_zero_right] at h
    nlinarith [norm_nonneg p]
  have hq_sq : (q 0) ^ 2 + (q 1) ^ 2 ≤ 1 := by
    rw [← norm_sq_euclid2]; have h := Metric.mem_closedBall.mp hq; rw [dist_zero_right] at h
    nlinarith [norm_nonneg q]
  have hp1_ge : -1 ≤ p 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 1)]
  have hq0_sq : (q 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 1)]
  have hid : (5 / 2 + 5 / 8 * p 1) * (p 0 - q 0) ^ 2 +
      (5 / 4 : ℝ) * q 0 * (p 0 - q 0) * (p 1 - q 1) + (1 / 2 : ℝ) * (p 1 - q 1) ^ 2 =
      (1 / 2 : ℝ) * ((p 1 - q 1) + (5 / 4 : ℝ) * q 0 * (p 0 - q 0)) ^ 2 +
        (5 / 2 + 5 / 8 * p 1 - 25 / 32 * (q 0) ^ 2) * (p 0 - q 0) ^ 2 := by ring
  rw [hid]
  have hcoef : (35 / 32 : ℝ) ≤ 5 / 2 + 5 / 8 * p 1 - 25 / 32 * (q 0) ^ 2 := by linarith
  by_cases hx : p 0 - q 0 = 0
  · have hy : p 1 - q 1 ≠ 0 := by
      intro hy0
      apply hne
      ext i; fin_cases i
      · exact sub_eq_zero.mp hx
      · exact sub_eq_zero.mp hy0
    rw [hx]; simp [sq_pos_of_ne_zero hy]
  · have hsqx : 0 < (p 0 - q 0) ^ 2 := sq_pos_of_ne_zero hx
    have hsq1 : 0 ≤ (1 / 2 : ℝ) * ((p 1 - q 1) + (5 / 4 : ℝ) * q 0 * (p 0 - q 0)) ^ 2 := by
      positivity
    nlinarith

private theorem isBregmanGenerator_ceGen : IsBregmanGenerator ceTheta ceGen ceGrad := by
  have hhasGrad : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt ceGen (ceGrad z) z := fun z => by
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let M : ℝ := 5 / 2 + 5 / 8 * (|z 1| + 1) + 5 / 4 * |z 0| + 1 / 2
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min 1 (c / M)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc hM_pos)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hδ_pos)
      fun h hh => ?_
    rw [Metric.mem_ball, dist_zero_right] at hh
    have h0_sq : (h 0) ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [norm_sq_euclid2]; linarith [sq_nonneg (h 1)]
    have h1_sq : (h 1) ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [norm_sq_euclid2]; linarith [sq_nonneg (h 0)]
    have hh_le1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
    have hh1_abs : |h 1| ≤ 1 := by
      have : (h 1) ^ 2 ≤ 1 := h1_sq.trans (by nlinarith [norm_nonneg h])
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hrem : ceGen (z + h) - ceGen z - (InnerProductSpace.toDual ℝ _ (ceGrad z)) h =
        (5 / 2 + 5 / 8 * (z 1 + h 1)) * (h 0) ^ 2 +
          (5 / 4 : ℝ) * z 0 * h 0 * h 1 + (1 / 2 : ℝ) * (h 1) ^ 2 := by
      rw [InnerProductSpace.toDual_apply_apply]
      have hB := bregmanDiv_ceGen_eq (z + h) z
      simp only [bregmanDiv, add_sub_cancel_left] at hB
      have hz0 : (z + h) 0 - z 0 = h 0 := by simp
      have hz1 : (z + h) 1 - z 1 = h 1 := by simp
      have hz1' : (z + h) 1 = z 1 + h 1 := rfl
      rw [hz0, hz1, hz1'] at hB
      exact hB
    have habs_rem : ‖ceGen (z + h) - ceGen z - (InnerProductSpace.toDual ℝ _ (ceGrad z)) h‖ ≤
        M * ‖h‖ ^ 2 := by
      rw [hrem, Real.norm_eq_abs]
      have h1 : |5 / 2 + 5 / 8 * (z 1 + h 1)| ≤ 5 / 2 + 5 / 8 * (|z 1| + 1) := by
        calc |5 / 2 + 5 / 8 * (z 1 + h 1)|
            ≤ |5 / 2| + |5 / 8 * (z 1 + h 1)| := abs_add_le _ _
          _ = 5 / 2 + 5 / 8 * |z 1 + h 1| := by
              rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
          _ ≤ 5 / 2 + 5 / 8 * (|z 1| + |h 1|) := by
              linarith [abs_add_le (z 1) (h 1)]
          _ ≤ 5 / 2 + 5 / 8 * (|z 1| + 1) := by linarith
      have h2 : |(5 / 4 : ℝ) * z 0 * h 0 * h 1| ≤ (5 / 4 * |z 0|) * ‖h‖ ^ 2 := by
        have hprod : |h 0| * |h 1| ≤ ‖h‖ ^ 2 := by
          have : (|h 0| * |h 1|) ^ 2 ≤ (‖h‖ ^ 2) ^ 2 := by
            calc (|h 0| * |h 1|) ^ 2 = (h 0) ^ 2 * (h 1) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
              _ ≤ ‖h‖ ^ 2 * ‖h‖ ^ 2 := mul_le_mul h0_sq h1_sq (sq_nonneg _) (sq_nonneg _)
              _ = (‖h‖ ^ 2) ^ 2 := by ring
          nlinarith [abs_nonneg (h 0), abs_nonneg (h 1), sq_nonneg ‖h‖]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)]
        have : 5 / 4 * |z 0| * |h 0| * |h 1| = (5 / 4 * |z 0|) * (|h 0| * |h 1|) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      have h1a : |(5 / 2 + 5 / 8 * (z 1 + h 1)) * (h 0) ^ 2| =
          |5 / 2 + 5 / 8 * (z 1 + h 1)| * (h 0) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (h 0))]
      have h2a : |(1 / 2 : ℝ) * (h 1) ^ 2| = (1 / 2 : ℝ) * (h 1) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
      calc |(5 / 2 + 5 / 8 * (z 1 + h 1)) * (h 0) ^ 2 +
              (5 / 4 : ℝ) * z 0 * h 0 * h 1 + (1 / 2 : ℝ) * (h 1) ^ 2|
          ≤ |(5 / 2 + 5 / 8 * (z 1 + h 1)) * (h 0) ^ 2 + (5 / 4 : ℝ) * z 0 * h 0 * h 1| +
              |(1 / 2 : ℝ) * (h 1) ^ 2| := abs_add_le _ _
        _ ≤ |(5 / 2 + 5 / 8 * (z 1 + h 1)) * (h 0) ^ 2| + |(5 / 4 : ℝ) * z 0 * h 0 * h 1| +
              |(1 / 2 : ℝ) * (h 1) ^ 2| := by
            have := abs_add_le
              ((5 / 2 + 5 / 8 * (z 1 + h 1)) * (h 0) ^ 2) ((5 / 4 : ℝ) * z 0 * h 0 * h 1)
            linarith
        _ = |5 / 2 + 5 / 8 * (z 1 + h 1)| * (h 0) ^ 2 + |(5 / 4 : ℝ) * z 0 * h 0 * h 1| +
              (1 / 2 : ℝ) * (h 1) ^ 2 := by rw [h1a, h2a]
        _ ≤ (5 / 2 + 5 / 8 * (|z 1| + 1)) * ‖h‖ ^ 2 + (5 / 4 * |z 0|) * ‖h‖ ^ 2 +
              (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
              have ha := mul_le_mul h1 h0_sq (sq_nonneg _) (by positivity)
              have hb : (1 / 2 : ℝ) * (h 1) ^ 2 ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by linarith
              linarith
        _ = M * ‖h‖ ^ 2 := by dsimp only [M]; ring
    have hM_le : M * ‖h‖ ≤ c := by
      have : ‖h‖ ≤ c / M := (hh.trans_le (min_le_right _ _)).le
      have := mul_le_mul_of_nonneg_left this hM_pos.le
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
    calc ‖ceGen (z + h) - ceGen z - (InnerProductSpace.toDual ℝ _ (ceGrad z)) h‖
        ≤ M * ‖h‖ ^ 2 := habs_rem
      _ = (M * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
  refine ⟨ceTheta_convex, ?_, fun x _ => hhasGrad x, ?_⟩
  · refine ⟨ceTheta_convex, fun x hx y hy hne a b ha hb hab => ?_⟩
    let m : EuclideanSpace ℝ (Fin 2) := a • x + b • y
    have hm_mem : m ∈ ceTheta := ceTheta_convex hx hy ha.le hb.le hab
    have hBx : 0 < bregmanDiv ceGen ceGrad x m :=
      bregmanDiv_ceGen_pos (ceTheta_subset_closedBall hx) (ceTheta_subset_closedBall hm_mem)
        (fun hxm => by
          have : b • (y - x) = 0 := by
            have h0 : m - x = 0 := sub_eq_zero.mpr hxm.symm
            have h1 : m - x = b • (y - x) := by
              dsimp only [m]
              have : x = (a + b) • x := by rw [hab, one_smul]
              calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [← this]
                _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
            rwa [h1] at h0
          rcases smul_eq_zero.mp this with hb0 | hyx
          · linarith
          · exact hne (sub_eq_zero.mp hyx).symm)
    have hBy : 0 < bregmanDiv ceGen ceGrad y m :=
      bregmanDiv_ceGen_pos (ceTheta_subset_closedBall hy) (ceTheta_subset_closedBall hm_mem)
        (fun hym => by
          have : a • (x - y) = 0 := by
            have h0 : m - y = 0 := sub_eq_zero.mpr hym.symm
            have h1 : m - y = a • (x - y) := by
              dsimp only [m]
              have : y = (a + b) • y := by rw [hab, one_smul]
              calc a • x + b • y - y = a • x + b • y - (a + b) • y := by rw [← this]
                _ = a • (x - y) := by rw [add_smul, smul_sub]; abel
            rwa [h1] at h0
          rcases smul_eq_zero.mp this with ha0 | hxy
          · linarith
          · exact hne (sub_eq_zero.mp hxy))
    have hlin : a • (x - m) + b • (y - m) = 0 := by
      calc a • (x - m) + b • (y - m)
          = a • x - a • m + (b • y - b • m) := by rw [smul_sub, smul_sub]
        _ = (a • x + b • y) - (a + b) • m := by rw [add_smul]; abel
        _ = 0 := by dsimp only [m]; rw [hab, one_smul, sub_self]
    have hcomb : a * bregmanDiv ceGen ceGrad x m + b * bregmanDiv ceGen ceGrad y m =
        a * ceGen x + b * ceGen y - ceGen m := by
      simp only [bregmanDiv]
      have hinner : a * ⟪ceGrad m, x - m⟫ + b * ⟪ceGrad m, y - m⟫ = 0 := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
          inner_zero_right]
      have hsum_m : (a + b) * ceGen m = ceGen m := by rw [hab, one_mul]
      linarith
    have hpos_sum : 0 < a * bregmanDiv ceGen ceGrad x m + b * bregmanDiv ceGen ceGrad y m := by
      nlinarith
    simp only [smul_eq_mul]
    linarith
  · have hcont : Continuous ceGrad := by
      rw [Metric.continuous_iff]
      intro z ε hε
      let K : ℝ := 8 + 3 * |z 0| + 2 * |z 1|
      have hK_pos : 0 < K := by positivity
      let δ : ℝ := min 1 (ε / K)
      refine ⟨δ, lt_min zero_lt_one (div_pos hε hK_pos), fun w hw => ?_⟩
      rw [dist_eq_norm] at hw ⊢
      have hsub0 : (w - z) 0 = w 0 - z 0 := rfl
      have hsub1 : (w - z) 1 = w 1 - z 1 := rfl
      have hw0 : |w 0 - z 0| ≤ ‖w - z‖ := by
        have hsq : (w 0 - z 0) ^ 2 ≤ ‖w - z‖ ^ 2 := by
          rw [norm_sq_euclid2, hsub0, hsub1]; linarith [sq_nonneg (w 1 - z 1)]
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
      have hw1 : |w 1 - z 1| ≤ ‖w - z‖ := by
        have hsq : (w 1 - z 1) ^ 2 ≤ ‖w - z‖ ^ 2 := by
          rw [norm_sq_euclid2, hsub0, hsub1]; linarith [sq_nonneg (w 0 - z 0)]
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
      have hw_le1 : ‖w - z‖ ≤ 1 := (hw.trans_le (min_le_left _ _)).le
      have hw0_abs : |w 0| ≤ 1 + |z 0| := by
        calc |w 0| = |(w 0 - z 0) + z 0| := by ring_nf
          _ ≤ |w 0 - z 0| + |z 0| := abs_add_le _ _
          _ ≤ 1 + |z 0| := by linarith
      have hg0 : ∀ u : EuclideanSpace ℝ (Fin 2), ceGrad u 0 = 5 * u 0 + 5 / 4 * u 0 * u 1 :=
        fun u => by simp [ceGrad]
      have hg1 : ∀ u : EuclideanSpace ℝ (Fin 2), ceGrad u 1 = u 1 + 5 / 8 * (u 0) ^ 2 :=
        fun u => by simp [ceGrad]
      have hd0 : |ceGrad w 0 - ceGrad z 0| ≤
          (25 / 4 + 5 / 4 * |z 0| + 5 / 4 * |z 1|) * ‖w - z‖ := by
        have hid : ceGrad w 0 - ceGrad z 0 =
            (5 + 5 / 4 * z 1) * (w 0 - z 0) + (5 / 4 * w 0) * (w 1 - z 1) := by
          rw [hg0, hg0]; ring
        rw [hid]
        have h1 : |5 + 5 / 4 * z 1| ≤ 5 + 5 / 4 * |z 1| := by
          calc |5 + 5 / 4 * z 1| ≤ |5| + |5 / 4 * z 1| := abs_add_le _ _
            _ = 5 + 5 / 4 * |z 1| := by
                rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
        have h2 : |5 / 4 * w 0| ≤ 5 / 4 * (1 + |z 0|) := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
        calc |(5 + 5 / 4 * z 1) * (w 0 - z 0) + (5 / 4 * w 0) * (w 1 - z 1)|
            ≤ |(5 + 5 / 4 * z 1) * (w 0 - z 0)| + |(5 / 4 * w 0) * (w 1 - z 1)| :=
              abs_add_le _ _
          _ = |5 + 5 / 4 * z 1| * |w 0 - z 0| + |5 / 4 * w 0| * |w 1 - z 1| := by
              rw [abs_mul, abs_mul]
          _ ≤ (5 + 5 / 4 * |z 1|) * ‖w - z‖ + (5 / 4 * (1 + |z 0|)) * ‖w - z‖ :=
              add_le_add (mul_le_mul h1 hw0 (abs_nonneg _) (by positivity))
                (mul_le_mul h2 hw1 (abs_nonneg _) (by positivity))
          _ = (25 / 4 + 5 / 4 * |z 0| + 5 / 4 * |z 1|) * ‖w - z‖ := by ring
      have hd1 : |ceGrad w 1 - ceGrad z 1| ≤ (13 / 8 + 5 / 4 * |z 0|) * ‖w - z‖ := by
        have hid : ceGrad w 1 - ceGrad z 1 =
            (w 1 - z 1) + (5 / 8 * (w 0 + z 0)) * (w 0 - z 0) := by
          rw [hg1, hg1]; ring
        rw [hid]
        have h1 : |5 / 8 * (w 0 + z 0)| ≤ 5 / 8 * (1 + 2 * |z 0|) := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have := abs_add_le (w 0) (z 0)
          linarith
        calc |(w 1 - z 1) + (5 / 8 * (w 0 + z 0)) * (w 0 - z 0)|
            ≤ |w 1 - z 1| + |(5 / 8 * (w 0 + z 0)) * (w 0 - z 0)| := abs_add_le _ _
          _ = |w 1 - z 1| + |5 / 8 * (w 0 + z 0)| * |w 0 - z 0| := by rw [abs_mul]
          _ ≤ ‖w - z‖ + (5 / 8 * (1 + 2 * |z 0|)) * ‖w - z‖ :=
              add_le_add hw1 (mul_le_mul h1 hw0 (abs_nonneg _) (by positivity))
          _ = (13 / 8 + 5 / 4 * |z 0|) * ‖w - z‖ := by ring
      have hsum_le : |ceGrad w 0 - ceGrad z 0| + |ceGrad w 1 - ceGrad z 1| < ε := by
        have hK_le : (25 / 4 + 5 / 4 * |z 0| + 5 / 4 * |z 1|) + (13 / 8 + 5 / 4 * |z 0|) ≤ K := by
          dsimp only [K]; linarith [abs_nonneg (z 0), abs_nonneg (z 1)]
        have hK_lt : K * ‖w - z‖ < ε := by
          have : ‖w - z‖ < ε / K := lt_of_lt_of_le hw (min_le_right _ _)
          have := mul_lt_mul_of_pos_left this hK_pos
          rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
        have h1 : |ceGrad w 0 - ceGrad z 0| + |ceGrad w 1 - ceGrad z 1| ≤
            ((25 / 4 + 5 / 4 * |z 0| + 5 / 4 * |z 1|) + (13 / 8 + 5 / 4 * |z 0|)) * ‖w - z‖ := by
          linarith
        have h2 := mul_le_mul_of_nonneg_right hK_le (norm_nonneg (w - z))
        linarith
      have hsq : ‖ceGrad w - ceGrad z‖ ^ 2 ≤
          (|ceGrad w 0 - ceGrad z 0| + |ceGrad w 1 - ceGrad z 1|) ^ 2 := by
        have hc0 : (ceGrad w - ceGrad z) 0 = ceGrad w 0 - ceGrad z 0 := rfl
        have hc1 : (ceGrad w - ceGrad z) 1 = ceGrad w 1 - ceGrad z 1 := rfl
        rw [norm_sq_euclid2, hc0, hc1, add_pow_two, sq_abs, sq_abs]
        linarith [mul_nonneg (abs_nonneg (ceGrad w 0 - ceGrad z 0))
          (abs_nonneg (ceGrad w 1 - ceGrad z 1))]
      have hle_sum : ‖ceGrad w - ceGrad z‖ ≤
          |ceGrad w 0 - ceGrad z 0| + |ceGrad w 1 - ceGrad z 1| :=
        (abs_le_of_sq_le_sq' hsq (by positivity)).2
      exact hle_sum.trans_lt hsum_le
    exact hcont.continuousOn

/-- **Counterexample to literal Lemma D.2 (`lem:non-const_estim`) on non-open, non-closed convex
domains**: on the convex set `ceTheta = B(0, 1) ∪ {(-3/5, 4/5), (3/5, 4/5)} ⊆ ℝ²` with the
cubic Bregman generator `ceGen(x, y) = (5/2) x² + (1/2) y² + (5/8) x² y` and probability family
`ceProb`, `ceProb` is non-proportional on `ceU1, ceU2 ∈ ceTheta`, yet **no** admissible
`ceTheta`-valued estimator `est` satisfies `est 0 ≠ est 1`. -/
theorem not_exists_admissible_ne_of_nonproportional_convex :
    ceU1 ∈ ceTheta ∧ ceU2 ∈ ceTheta ∧ Convex ℝ ceTheta ∧
    IsBregmanGenerator ceTheta ceGen ceGrad ∧
    (∀ θ ∈ ceTheta, ∀ a, 0 ≤ ceProb θ a) ∧
    (∀ θ ∈ ceTheta, ∑ a, ceProb θ a = 1) ∧
    ceProb ceU1 0 * ceProb ceU2 1 ≠ ceProb ceU2 0 * ceProb ceU1 1 ∧
    ¬ ∃ est : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsAdmissibleEstimator ceProb ceTheta (bregmanDiv ceGen ceGrad) est ∧ est 0 ≠ est 1 := by
  have hu1_mem : ceU1 ∈ ceTheta := Or.inr (Set.mem_insert _ _)
  have hu2_mem : ceU2 ∈ ceTheta := Or.inr (Set.mem_insert_of_mem _ rfl)
  have hu12_ne : ceU1 ≠ ceU2 := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    simp [ceU1, ceU2] at this; norm_num at this
  have hp_nn : ∀ θ ∈ ceTheta, ∀ a, 0 ≤ ceProb θ a := fun θ _ a => by
    dsimp only [ceProb]; split_ifs <;> fin_cases a <;> norm_num
  have hp_sum : ∀ θ ∈ ceTheta, ∑ a, ceProb θ a = 1 := fun θ _ => by
    dsimp only [ceProb]; split_ifs <;> simp [Fin.sum_univ_three] <;> norm_num
  have hp_u1 : ceProb ceU1 = ![2 / 3, 1 / 3, 0] := by simp [ceProb]
  have hp_u2 : ceProb ceU2 = ![1 / 3, 2 / 3, 0] := by simp [ceProb, hu12_ne.symm]
  have hdet : ceProb ceU1 0 * ceProb ceU2 1 ≠ ceProb ceU2 0 * ceProb ceU1 1 := by
    rw [hp_u1, hp_u2]; norm_num
  refine ⟨hu1_mem, hu2_mem, ceTheta_convex, isBregmanGenerator_ceGen, hp_nn, hp_sum, hdet, ?_⟩
  rintro ⟨est, hadm, hne⟩
  have hest_mem : ∀ a, est a ∈ ceTheta := hadm.1
  have hp_else : ∀ θ, θ ≠ ceU1 → θ ≠ ceU2 → ceProb θ = ![0, 0, 1] := fun θ h1 h2 => by
    simp [ceProb, h1, h2]
  -- Helper: if `x ∈ Metric.ball 0 1`, pushing `x` slightly in the `+y` direction strictly decreases
  -- both `bregmanDiv ceGen ceGrad · ceU1` and `bregmanDiv ceGen ceGrad · ceU2`
  have hpush_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ x' ∈ ceTheta,
        bregmanDiv ceGen ceGrad x' ceU1 < bregmanDiv ceGen ceGrad x ceU1 ∧
        bregmanDiv ceGen ceGrad x' ceU2 < bregmanDiv ceGen ceGrad x ceU2 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hxsq : (x 0) ^ 2 + (x 1) ^ 2 < 1 := by
      rw [← norm_sq_euclid2]; nlinarith [norm_nonneg x]
    have hgap : 0 < 41 / 40 - (x 1 + 5 / 8 * (x 0) ^ 2) := by
      have hid : 41 / 40 - (x 1 + 5 / 8 * (x 0) ^ 2) =
          5 / 8 * (1 - (x 0) ^ 2 - (x 1) ^ 2) + 5 / 8 * (x 1 - 4 / 5) ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (x 1 - 4 / 5)]
    let δ₁ : ℝ := 1 - ‖x‖
    have hδ₁ : 0 < δ₁ := sub_pos.mpr hx
    let ε : ℝ := min (δ₁ / 2) (41 / 40 - (x 1 + 5 / 8 * (x 0) ^ 2))
    have hε : 0 < ε := lt_min (by linarith) hgap
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1 + ε]
    have hx'_ball : x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      have hdiff : ‖x' - x‖ = ε := by
        have hsq : ‖x' - x‖ ^ 2 = ε ^ 2 := by
          rw [norm_sq_euclid2]
          have h0 : (x' - x) 0 = 0 := by simp [x']
          have h1 : (x' - x) 1 = ε := by simp [x']
          rw [h0, h1]; ring
        nlinarith [norm_nonneg (x' - x), hε]
      have htri : ‖x'‖ ≤ ‖x‖ + ‖x' - x‖ := by
        calc ‖x'‖ = ‖x + (x' - x)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x' - x‖ := norm_add_le _ _
      have hε_le : ε ≤ δ₁ / 2 := min_le_left _ _
      linarith
    have hx'0 : x' 0 = x 0 := by simp [x']
    have hx'1 : x' 1 = x 1 + ε := by simp [x']
    have hdiff_u : ∀ u : EuclideanSpace ℝ (Fin 2), u 1 = 4 / 5 → (u 0) ^ 2 = 9 / 25 →
        bregmanDiv ceGen ceGrad x' u - bregmanDiv ceGen ceGrad x u =
          ε * (x 1 + 5 / 8 * (x 0) ^ 2 - 41 / 40 + ε / 2) := fun u hu1 hu0 => by
      simp only [bregmanDiv, ceGen, inner_euclid2]
      have hg0 : ceGrad u 0 = 5 * u 0 + 5 / 4 * u 0 * u 1 := by simp [ceGrad]
      have hg1 : ceGrad u 1 = u 1 + 5 / 8 * u 0 ^ 2 := by simp [ceGrad]
      have hs0' : (x' - u) 0 = x 0 - u 0 := by simp [hx'0]
      have hs1' : (x' - u) 1 = x 1 + ε - u 1 := by simp [hx'1]
      have hs0 : (x - u) 0 = x 0 - u 0 := rfl
      have hs1 : (x - u) 1 = x 1 - u 1 := rfl
      rw [hx'0, hx'1, hg0, hg1, hs0', hs1', hs0, hs1, hu1, hu0]
      ring
    have hneg : ε * (x 1 + 5 / 8 * (x 0) ^ 2 - 41 / 40 + ε / 2) < 0 := by
      have hle : ε ≤ 41 / 40 - (x 1 + 5 / 8 * (x 0) ^ 2) := min_le_right _ _
      have h2 : x 1 + 5 / 8 * (x 0) ^ 2 - 41 / 40 + ε / 2 ≤ -(ε / 2) := by linarith
      nlinarith
    refine ⟨x', Or.inl hx'_ball, ?_, ?_⟩
    · have := hdiff_u ceU1 (by simp [ceU1]) (by simp [ceU1]; norm_num)
      linarith
    · have := hdiff_u ceU2 (by simp [ceU2]) (by simp [ceU2]; norm_num)
      linarith
  -- Helper: dominating `(est 0, est 1)` strictly at `ceU1` and `ceU2` without changing `est 2`
  have hdom_of : ∀ (y₀ y₁ : EuclideanSpace ℝ (Fin 2)), y₀ ∈ ceTheta → y₁ ∈ ceTheta →
      ((2 / 3 : ℝ) * bregmanDiv ceGen ceGrad y₀ ceU1 +
          (1 / 3 : ℝ) * bregmanDiv ceGen ceGrad y₁ ceU1 <
        (2 / 3 : ℝ) * bregmanDiv ceGen ceGrad (est 0) ceU1 +
          (1 / 3 : ℝ) * bregmanDiv ceGen ceGrad (est 1) ceU1) →
      ((1 / 3 : ℝ) * bregmanDiv ceGen ceGrad y₀ ceU2 +
          (2 / 3 : ℝ) * bregmanDiv ceGen ceGrad y₁ ceU2 <
        (1 / 3 : ℝ) * bregmanDiv ceGen ceGrad (est 0) ceU2 +
          (2 / 3 : ℝ) * bregmanDiv ceGen ceGrad (est 1) ceU2) →
      False := by
    intro y₀ y₁ hy₀ hy₁ hlt1 hlt2
    let est' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![y₀, y₁, est 2]
    have hest' : ∀ a, est' a ∈ ceTheta := fun a => by
      fin_cases a <;> simp [est', hy₀, hy₁, hest_mem 2]
    apply hadm.2 est' hest'
    refine ⟨fun θ hθ => ?_, ceU1, hu1_mem, ?_⟩
    · by_cases hθ1 : θ = ceU1
      · subst hθ1
        simp only [classicalRisk_eq_sum, Fin.sum_univ_three, hp_u1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, est']
        exact hlt1.le
      · by_cases hθ2 : θ = ceU2
        · subst hθ2
          simp only [classicalRisk_eq_sum, Fin.sum_univ_three, hp_u2, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, est']
          exact hlt2.le
        · simp only [classicalRisk_eq_sum, Fin.sum_univ_three, hp_else θ hθ1 hθ2,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add,
            one_mul, est', le_rfl]
    · simp only [classicalRisk_eq_sum, Fin.sum_univ_three, hp_u1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, est']
      exact hlt1
  rcases hest_mem 0 with h0_ball | h0_pt
  · obtain ⟨y₀, hy₀, hlt1, hlt2⟩ := hpush_ball (est 0) h0_ball
    exact hdom_of y₀ (est 1) hy₀ (hest_mem 1) (by linarith) (by linarith)
  · rcases hest_mem 1 with h1_ball | h1_pt
    · obtain ⟨y₁, hy₁, hlt1, hlt2⟩ := hpush_ball (est 1) h1_ball
      exact hdom_of (est 0) y₁ (hest_mem 0) hy₁ (by linarith) (by linarith)
    · -- Both `est 0, est 1 ∈ {ceU1, ceU2}` and `est 0 ≠ est 1`
      have h01_cases : (est 0 = ceU1 ∧ est 1 = ceU2) ∨ (est 0 = ceU2 ∧ est 1 = ceU1) := by
        rcases h0_pt with h01 | h02 <;> rcases h1_pt with h11 | h12
        · exact absurd (h01.trans h11.symm) hne
        · exact Or.inl ⟨h01, h12⟩
        · exact Or.inr ⟨h02, h11⟩
        · exact absurd (h02.trans h12.symm) hne
      rcases h01_cases with ⟨he0, he1⟩ | ⟨he0, he1⟩
      · -- `(ceU1, ceU2)` is dominated by `((-1/5, 4/5), (1/5, 4/5))`
        let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 5, 4 / 5]
        let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 4 / 5]
        have hy₀ : y₀ ∈ ceTheta := Or.inl (by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖y₀‖ ^ 2 = 17 / 25 := by rw [norm_sq_euclid2]; simp [y₀]; norm_num
          nlinarith [norm_nonneg y₀])
        have hy₁ : y₁ ∈ ceTheta := Or.inl (by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖y₁‖ ^ 2 = 17 / 25 := by rw [norm_sq_euclid2]; simp [y₁]; norm_num
          nlinarith [norm_nonneg y₁])
        refine hdom_of y₀ y₁ hy₀ hy₁ ?_ ?_
        · rw [he0, he1, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq,
            bregmanDiv_ceGen_eq]
          simp [y₀, y₁, ceU1, ceU2]; norm_num
        · rw [he0, he1, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq,
            bregmanDiv_ceGen_eq]
          simp [y₀, y₁, ceU1, ceU2]; norm_num
      · -- `(ceU2, ceU1)` is dominated by `(0, 4/5)` for both outcomes
        let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4 / 5]
        have hm : m ∈ ceTheta := Or.inl (by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖m‖ ^ 2 = 16 / 25 := by rw [norm_sq_euclid2]; simp [m]; norm_num
          nlinarith [norm_nonneg m])
        refine hdom_of m m hm hm ?_ ?_
        · rw [he0, he1, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq]
          simp [m, ceU1, ceU2]; norm_num
        · rw [he0, he1, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq, bregmanDiv_ceGen_eq]
          simp [m, ceU1, ceU2]; norm_num

end Papers.arxiv_2205_14142
