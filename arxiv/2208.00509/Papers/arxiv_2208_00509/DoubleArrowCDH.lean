module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00509.Defs
public import Papers.arxiv_2208_00509.DoubleArrowBoxDecomp
import Papers.arxiv_2208_00509.ClopenBoxHelpers

/-!
# Failure of Countable Dense Homogeneity for ${}^m\mathbb{A}$ (`Corollary 2.7`)

This module proves `Corollary 2.7` of `arXiv:2208.00509`:

- `corollary_2_7_not_countableDenseHomogeneous`: for every $m \ge 1$, the finite power
  ${}^m\mathbb{A}$ of Alexandroff's double arrow space is not countable dense homogeneous
  (extending Arhangel'skiĭ–van Mill for $m = 1$ and Hernández-Gutiérrez 2013 for $m \ge 2$).

## Source correspondence

- `main.tex` Section 2 (`lines 231–233`): `corollary_2_7_not_countableDenseHomogeneous`.
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-- `Corollary 2.7` (`main.tex` lines 231–233, citing Hernández-Gutiérrez 2013): for every
$m \ge 1$, the finite power ${}^m\mathbb{A}$ is not countable dense homogeneous. -/
theorem corollary_2_7_not_countableDenseHomogeneous {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsCountableDenseHomogeneous (Fin m → DoubleArrow) := by
  classical
  intro hcdh
  let Q₀ := {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < 1}
  have hQ₀_cnt : Countable Q₀ := Subtype.countable
  let mkPt₁ : (Fin m → Q₀) → (Fin m → DoubleArrow) := fun f j ↦
    DoubleArrow.mkLeft ⟨(f j).1, (f j).2.1, (f j).2.2.le⟩
  let D₁ : Set (Fin m → DoubleArrow) := Set.range mkPt₁
  have hD₁_cnt : D₁.Countable := Set.countable_range mkPt₁
  have hD₁_dense : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x₀, hx₀U⟩ := hUne
    obtain ⟨lo, hi, hlo, hlohi, hhi, _, hBsub⟩ := exists_clopenBox_mem_subset hU hx₀U
    have hex_q : ∀ j : Fin m, ∃ q : ℚ, lo j < (q : ℝ) ∧ (q : ℝ) < hi j := fun j ↦
      exists_rat_btwn (hlohi j)
    choose q hq1 hq2 using hex_q
    let f : Fin m → Q₀ := fun j ↦
      ⟨q j, (hlo j).trans_lt (hq1 j), (hq2 j).trans_le (hhi j)⟩
    refine ⟨mkPt₁ f, hBsub fun j _ ↦ ?_, ⟨f, rfl⟩⟩
    exact ⟨DoubleArrow.le_iff.mpr (.inl (hq1 j)), DoubleArrow.le_iff.mpr (.inl (hq2 j))⟩
  let s₂ : ℚ → Bool := fun q ↦ decide (q.den % 2 = 1)
  let pt₂ : Q₀ → DoubleArrow := fun q ↦
    if s₂ q.1 then DoubleArrow.mkRight ⟨q.1, q.2.1.le, q.2.2⟩
    else DoubleArrow.mkLeft ⟨q.1, q.2.1, q.2.2.le⟩
  let mkPt₂ : (Fin m → Q₀) → (Fin m → DoubleArrow) := fun f j ↦ pt₂ (f j)
  let D₂ : Set (Fin m → DoubleArrow) := Set.range mkPt₂
  have hD₂_cnt : D₂.Countable := Set.countable_range mkPt₂
  have hD₂_dense : Dense D₂ := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x₀, hx₀U⟩ := hUne
    obtain ⟨lo, hi, hlo, hlohi, hhi, _, hBsub⟩ := exists_clopenBox_mem_subset hU hx₀U
    have hex_q : ∀ j : Fin m, ∃ q : ℚ, lo j < (q : ℝ) ∧ (q : ℝ) < hi j := fun j ↦
      exists_rat_btwn (hlohi j)
    choose q hq1 hq2 using hex_q
    let f : Fin m → Q₀ := fun j ↦
      ⟨q j, (hlo j).trans_lt (hq1 j), (hq2 j).trans_le (hhi j)⟩
    refine ⟨mkPt₂ f, hBsub fun j _ ↦ ?_, ⟨f, rfl⟩⟩
    simp only [mkPt₂, pt₂]
    split_ifs
    · exact ⟨DoubleArrow.le_iff.mpr (.inl (hq1 j)), DoubleArrow.le_iff.mpr (.inl (hq2 j))⟩
    · exact ⟨DoubleArrow.le_iff.mpr (.inl (hq1 j)), DoubleArrow.le_iff.mpr (.inl (hq2 j))⟩
  obtain ⟨_, hcdh'⟩ := hcdh
  obtain ⟨h, hh⟩ := hcdh' D₁ D₂ hD₁_cnt hD₁_dense hD₂_cnt hD₂_dense
  obtain ⟨a, b, ha, hab, hb, u, v, hu, huv, hv, σ, g, _, hdense, hmono, hdecomp⟩ :=
    theorem_2_6_autohomeo_decomposition hm h
  let U₀ : Set (Fin m → DoubleArrow) :=
    Set.pi Set.univ fun j ↦ DoubleArrow.clopenInterval (a 0 j) (b 0 j) (ha 0 j) (hab 0 j) (hb 0 j)
  have hU₀_open : IsOpen U₀ :=
    isOpen_set_pi Set.finite_univ fun j _ ↦
      (DoubleArrow.isClopen_clopenInterval (ha 0 j) (hab 0 j) (hb 0 j)).2
  have hU₀_ne : U₀.Nonempty :=
    ClopenBox.nonempty (fun j ↦ ⟨a 0 j, b 0 j, ha 0 j, hab 0 j, hb 0 j⟩)
  have hhU₀_open : IsOpen (h '' U₀) := h.isOpenMap U₀ hU₀_open
  have hhU₀_ne : (h '' U₀).Nonempty := hU₀_ne.image h
  obtain ⟨z, ⟨x, hxU₀, rfl⟩, hzD₂⟩ :=
    dense_iff_inter_open.mp hD₂_dense (h '' U₀) hhU₀_open hhU₀_ne
  let i₀ : Fin m := ⟨0, hm⟩
  let jstar : Fin m := σ 0 i₀
  let K₀ := DoubleArrow.clopenInterval (u 0 i₀) (v 0 i₀) (hu 0 i₀) (huv 0 i₀) (hv 0 i₀)
  have hex_q_odd : ∃ q : ℚ, (u 0 i₀) < (q : ℝ) ∧ (q : ℝ) < (v 0 i₀) ∧ s₂ q = true := by
    have hvu : 0 < v 0 i₀ - u 0 i₀ := sub_pos.mpr (huv 0 i₀)
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / (v 0 i₀ - u 0 i₀))
    let d : ℕ := 2 * k + 1
    have hd_pos : (0 : ℝ) < d := by positivity
    let m₀ : ℤ := ⌊(u 0 i₀) * (d : ℝ)⌋
    let q : ℚ := ((m₀ + 1 : ℤ) : ℚ) / (d : ℚ)
    have hq_gt : u 0 i₀ < (q : ℝ) := by
      have h1 : (u 0 i₀) * (d : ℝ) < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : ((q : ℝ)) = ((m₀ : ℝ) + 1) / (d : ℝ) := by push_cast [q]; ring
      rw [h2, lt_div_iff₀ hd_pos]
      linarith
    have hq_lt : (q : ℝ) < v 0 i₀ := by
      have h1 : (m₀ : ℝ) ≤ (u 0 i₀) * (d : ℝ) := Int.floor_le _
      have h2 : ((q : ℝ)) = ((m₀ : ℝ) + 1) / (d : ℝ) := by push_cast [q]; ring
      rw [h2, div_lt_iff₀ hd_pos]
      have hk' : 2 < (k : ℝ) * (v 0 i₀ - u 0 i₀) := (div_lt_iff₀ hvu).mp hk
      have hd_eq : (d : ℝ) = 2 * (k : ℝ) + 1 := by push_cast [d]; ring
      nlinarith [huv 0 i₀]
    have hden_odd : q.den % 2 = 1 := by
      have hdvd : q.den ∣ d := by
        have hq_mk : q = Rat.divInt (m₀ + 1) (d : ℤ) := by
          simp [q, Rat.divInt_eq_div]
        rw [hq_mk]
        exact Int.ofNat_dvd.mp (Rat.den_dvd (m₀ + 1) (d : ℤ))
      obtain ⟨c, hc⟩ := hdvd
      have hd_mod : d % 2 = 1 := by omega
      rw [hc, Nat.mul_mod] at hd_mod
      rcases Nat.mod_two_eq_zero_or_one q.den with h0 | h1
      · simp [h0] at hd_mod
      · exact h1
    exact ⟨q, hq_gt, hq_lt, decide_eq_true hden_odd⟩
  have hex_q_even : ∃ q : ℚ, (u 0 i₀) < (q : ℝ) ∧ (q : ℝ) < (v 0 i₀) ∧ s₂ q = false := by
    have hvu : 0 < v 0 i₀ - u 0 i₀ := sub_pos.mpr (huv 0 i₀)
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / (v 0 i₀ - u 0 i₀))
    let p2 : ℕ := 2 ^ (k + 1)
    have hp2_pos : (0 : ℝ) < p2 := by positivity
    let m₀ : ℤ := ⌊(u 0 i₀) * (p2 : ℝ)⌋
    let num : ℤ := if m₀ % 2 = 0 then m₀ + 1 else m₀ + 2
    have hnum_odd : num % 2 = 1 := by
      simp only [num]; split_ifs with hm0 <;> omega
    let q : ℚ := (num : ℚ) / (p2 : ℚ)
    have hnum_ge : (m₀ : ℝ) + 1 ≤ (num : ℝ) := by
      simp only [num]; split_ifs <;> push_cast <;> linarith
    have hnum_le : (num : ℝ) ≤ (m₀ : ℝ) + 2 := by
      simp only [num]; split_ifs <;> push_cast <;> linarith
    have hq_gt : u 0 i₀ < (q : ℝ) := by
      have h1 : (u 0 i₀) * (p2 : ℝ) < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : ((q : ℝ)) = (num : ℝ) / (p2 : ℝ) := by push_cast [q]; ring
      rw [h2, lt_div_iff₀ hp2_pos]
      linarith
    have hq_lt : (q : ℝ) < v 0 i₀ := by
      have h1 : (m₀ : ℝ) ≤ (u 0 i₀) * (p2 : ℝ) := Int.floor_le _
      have h2 : ((q : ℝ)) = (num : ℝ) / (p2 : ℝ) := by push_cast [q]; ring
      rw [h2, div_lt_iff₀ hp2_pos]
      have hk' : 3 < (k : ℝ) * (v 0 i₀ - u 0 i₀) := (div_lt_iff₀ hvu).mp hk
      have hp2_ge : (k : ℝ) + 1 ≤ (p2 : ℝ) := by
        have : k + 1 ≤ p2 := (Nat.lt_two_pow_self (n := k + 1)).le
        exact_mod_cast this
      nlinarith [huv 0 i₀]
    have hden_even : q.den % 2 = 0 := by
      have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (num : ℚ) / (p2 : ℚ) := Rat.num_div_den q
      have hcross_q : (q.num : ℚ) * (p2 : ℚ) = (num : ℚ) * (q.den : ℚ) := by
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hp20 : (p2 : ℚ) ≠ 0 := by positivity
        field_simp [hden0, hp20] at hq_eq
        exact hq_eq.trans (mul_comm _ _)
      have hcross : q.num * (p2 : ℤ) = num * (q.den : ℤ) := by exact_mod_cast hcross_q
      have hp2_even : (p2 : ℤ) % 2 = 0 := by
        have : p2 % 2 = 0 := by simp [p2, Nat.pow_succ]
        omega
      have hmod := congrArg (· % 2) hcross
      rw [Int.mul_emod, hp2_even, mul_zero, Int.zero_emod, Int.mul_emod, hnum_odd, one_mul,
        Int.emod_emod] at hmod
      omega
    exact ⟨q, hq_gt, hq_lt, decide_eq_false (by omega)⟩
  have hpullback : ∀ (q : Q₀) (hqK : pt₂ q ∈ K₀),
      ∃ (x' : Fin m → DoubleArrow) (hx'U₀ : x' ∈ U₀),
        x' ∈ D₁ ∧ (g 0 i₀ ⟨x' i₀, hx'U₀ i₀ trivial⟩ : DoubleArrow) = pt₂ q := by
    intro q hqK
    let w := (g 0 i₀).symm ⟨pt₂ q, hqK⟩
    have hgw : (g 0 i₀ w : DoubleArrow) = pt₂ q :=
      congrArg Subtype.val ((g 0 i₀).apply_symm_apply ⟨pt₂ q, hqK⟩)
    let x' := Function.update x i₀ w.1
    have hx'U₀ : x' ∈ U₀ := by
      intro j _
      by_cases hji : j = i₀
      · subst hji; simp [x']
      · simpa [x', Function.update_of_ne hji] using hxU₀ j trivial
    have hhx' : h x' = Function.update (h x) jstar (pt₂ q) := by
      funext l
      by_cases hlj : l = jstar
      · subst hlj
        have h1 := hdecomp 0 x' hx'U₀ i₀
        have hw_eq : (⟨x' i₀, hx'U₀ i₀ trivial⟩ :
            DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀) (hb 0 i₀)) = w :=
          Subtype.ext (by simp [x'])
        rw [hw_eq, hgw] at h1
        simpa [jstar] using h1
      · have hne_i : (σ 0).symm l ≠ i₀ := fun heq ↦ hlj (by simp [jstar, ← heq])
        have h1 := hdecomp 0 x' hx'U₀ ((σ 0).symm l)
        have h2 := hdecomp 0 x hxU₀ ((σ 0).symm l)
        simp only [Equiv.apply_symm_apply] at h1 h2
        have harg : (⟨x' ((σ 0).symm l), hx'U₀ ((σ 0).symm l) trivial⟩ :
            DoubleArrow.clopenInterval (a 0 ((σ 0).symm l)) (b 0 ((σ 0).symm l))
              (ha 0 ((σ 0).symm l)) (hab 0 ((σ 0).symm l)) (hb 0 ((σ 0).symm l))) =
            ⟨x ((σ 0).symm l), hxU₀ ((σ 0).symm l) trivial⟩ :=
          Subtype.ext (by simp [x', Function.update_of_ne hne_i])
        rw [h1, harg, ← h2, Function.update_of_ne hlj]
    have hhx'_D₂ : h x' ∈ D₂ := by
      obtain ⟨g₂, hg₂⟩ := hzD₂
      refine ⟨Function.update g₂ jstar q, ?_⟩
      funext l
      rw [hhx']
      by_cases hlj : l = jstar
      · subst hlj; simp [mkPt₂]
      · simp only [Function.update_of_ne hlj, mkPt₂]
        exact congrFun hg₂ l
    have hx'_D₁ : x' ∈ D₁ := by
      rw [← hh] at hhx'_D₂
      obtain ⟨y, hyD₁, hy_eq⟩ := hhx'_D₂
      rwa [h.injective hy_eq] at hyD₁
    refine ⟨x', hx'U₀, hx'_D₁, ?_⟩
    have hw_eq : (⟨x' i₀, hx'U₀ i₀ trivial⟩ :
        DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀) (hb 0 i₀)) = w :=
      Subtype.ext (by simp [x'])
    rw [hw_eq, hgw]
  have hD₁_side : ∀ y ∈ D₁, (y i₀).side = false := by
    rintro _ ⟨g₁, rfl⟩
    rfl
  rcases hmono 0 i₀ with hsm | hsa
  · obtain ⟨q_odd, hq1, hq2, hs_odd⟩ := hex_q_odd
    let q₀ : Q₀ := ⟨q_odd, (hu 0 i₀).trans_lt hq1, hq2.trans_le (hv 0 i₀)⟩
    have hpt_odd : pt₂ q₀ = DoubleArrow.mkRight ⟨q₀.1, q₀.2.1.le, q₀.2.2⟩ := by
      simp [pt₂, q₀, hs_odd]
    have hmem_odd : pt₂ q₀ ∈ K₀ := by
      rw [hpt_odd]
      exact ⟨DoubleArrow.le_iff.mpr (.inl hq1), DoubleArrow.le_iff.mpr (.inl hq2)⟩
    let y_pred := DoubleArrow.mkLeft ⟨q₀.1, q₀.2.1, q₀.2.2.le⟩
    have hmem_pred : y_pred ∈ K₀ :=
      ⟨DoubleArrow.le_iff.mpr (.inl hq1), DoubleArrow.le_iff.mpr (.inl hq2)⟩
    obtain ⟨x_odd, hx_odd_U, hx_odd_D₁, hfx_odd⟩ := hpullback q₀ hmem_odd
    let w_pred := (g 0 i₀).symm ⟨y_pred, hmem_pred⟩
    have hfw_pred : (g 0 i₀ w_pred : DoubleArrow) = y_pred :=
      congrArg Subtype.val ((g 0 i₀).apply_symm_apply ⟨y_pred, hmem_pred⟩)
    have hlt_y : y_pred < pt₂ q₀ := by
      rw [hpt_odd]; exact DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
    have hlt_w : w_pred.1 < x_odd i₀ := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · have hw_eq : (⟨x_odd i₀, hx_odd_U i₀ trivial⟩ :
            DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀) (hb 0 i₀)) =
            w_pred := Subtype.ext heq
        exact hlt_y.ne (hfw_pred.symm.trans (hw_eq ▸ hfx_odd))
      · have hlt_sub : (⟨x_odd i₀, hx_odd_U i₀ trivial⟩ :
            DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀) (hb 0 i₀)) <
            w_pred := hgt
        exact lt_asymm hlt_y (hfw_pred ▸ hfx_odd ▸ (Subtype.coe_lt_coe.mpr (hsm hlt_sub)))
    have hside_true : (x_odd i₀).side = true :=
      side_true_of_no_between_in_clopenInterval (I := ⟨a 0 i₀, b 0 i₀, ha 0 i₀, hab 0 i₀, hb 0 i₀⟩)
        w_pred.2 (hx_odd_U i₀ trivial) hlt_w (fun z hzI ⟨hz1, hz2⟩ ↦ by
          let z_sub : DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀)
              (hb 0 i₀) := ⟨z, hzI⟩
          have hf1 : y_pred < (g 0 i₀ z_sub : DoubleArrow) :=
            hfw_pred ▸ Subtype.coe_lt_coe.mpr (hsm (show w_pred < z_sub from hz1))
          have hf2 : (g 0 i₀ z_sub : DoubleArrow) < pt₂ q₀ :=
            hfx_odd ▸ Subtype.coe_lt_coe.mpr
              (hsm (show z_sub < ⟨x_odd i₀, hx_odd_U i₀ trivial⟩ from hz2))
          rw [hpt_odd] at hf2
          rcases DoubleArrow.lt_iff.mp hf1 with h1 | ⟨heq1, hs1⟩ <;>
            rcases DoubleArrow.lt_iff.mp hf2 with h2 | ⟨heq2, hs2⟩
          · exact lt_asymm h1 h2
          · have : (q₀.1 : ℝ) < ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) := h1
            have : ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) = (q₀.1 : ℝ) :=
              congrArg Subtype.val heq2
            linarith
          · have : (q₀.1 : ℝ) = ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) :=
              congrArg Subtype.val heq1
            have : ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) < (q₀.1 : ℝ) := h2
            linarith
          · cases hsideu : (g 0 i₀ z_sub : DoubleArrow).side <;> simp [y_pred, hsideu] at hs1 hs2)
    have hside_false := hD₁_side x_odd hx_odd_D₁
    rw [hside_true] at hside_false
    cases hside_false
  · obtain ⟨q_even, hq1, hq2, hs_even⟩ := hex_q_even
    let q₀ : Q₀ := ⟨q_even, (hu 0 i₀).trans_lt hq1, hq2.trans_le (hv 0 i₀)⟩
    have hpt_even : pt₂ q₀ = DoubleArrow.mkLeft ⟨q₀.1, q₀.2.1, q₀.2.2.le⟩ := by
      simp [pt₂, q₀, hs_even]
    have hmem_even : pt₂ q₀ ∈ K₀ := by
      rw [hpt_even]
      exact ⟨DoubleArrow.le_iff.mpr (.inl hq1), DoubleArrow.le_iff.mpr (.inl hq2)⟩
    let y_succ := DoubleArrow.mkRight ⟨q₀.1, q₀.2.1.le, q₀.2.2⟩
    have hmem_succ : y_succ ∈ K₀ :=
      ⟨DoubleArrow.le_iff.mpr (.inl hq1), DoubleArrow.le_iff.mpr (.inl hq2)⟩
    obtain ⟨x_even, hx_even_U, hx_even_D₁, hfx_even⟩ := hpullback q₀ hmem_even
    let w_succ := (g 0 i₀).symm ⟨y_succ, hmem_succ⟩
    have hfw_succ : (g 0 i₀ w_succ : DoubleArrow) = y_succ :=
      congrArg Subtype.val ((g 0 i₀).apply_symm_apply ⟨y_succ, hmem_succ⟩)
    have hlt_y : pt₂ q₀ < y_succ := by
      rw [hpt_even]; exact DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
    have hlt_w : w_succ.1 < x_even i₀ := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · have hw_eq : (⟨x_even i₀, hx_even_U i₀ trivial⟩ :
            DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀) (hb 0 i₀)) =
            w_succ := Subtype.ext heq
        exact hlt_y.ne (hfx_even.symm.trans ((hw_eq ▸ hfw_succ)))
      · have hlt_sub : (⟨x_even i₀, hx_even_U i₀ trivial⟩ :
            DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀) (hb 0 i₀)) <
            w_succ := hgt
        exact lt_asymm hlt_y (hfw_succ ▸ hfx_even ▸ (Subtype.coe_lt_coe.mpr (hsa hlt_sub)))
    have hside_true : (x_even i₀).side = true :=
      side_true_of_no_between_in_clopenInterval (I := ⟨a 0 i₀, b 0 i₀, ha 0 i₀, hab 0 i₀, hb 0 i₀⟩)
        w_succ.2 (hx_even_U i₀ trivial) hlt_w (fun z hzI ⟨hz1, hz2⟩ ↦ by
          let z_sub : DoubleArrow.clopenInterval (a 0 i₀) (b 0 i₀) (ha 0 i₀) (hab 0 i₀)
              (hb 0 i₀) := ⟨z, hzI⟩
          have hf1 : pt₂ q₀ < (g 0 i₀ z_sub : DoubleArrow) :=
            hfx_even ▸ Subtype.coe_lt_coe.mpr
              (hsa (show z_sub < ⟨x_even i₀, hx_even_U i₀ trivial⟩ from hz2))
          have hf2 : (g 0 i₀ z_sub : DoubleArrow) < y_succ :=
            hfw_succ ▸ Subtype.coe_lt_coe.mpr (hsa (show w_succ < z_sub from hz1))
          rw [hpt_even] at hf1
          rcases DoubleArrow.lt_iff.mp hf1 with h1 | ⟨heq1, hs1⟩ <;>
            rcases DoubleArrow.lt_iff.mp hf2 with h2 | ⟨heq2, hs2⟩
          · exact lt_asymm h1 h2
          · have : (q₀.1 : ℝ) < ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) := h1
            have : ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) = (q₀.1 : ℝ) :=
              congrArg Subtype.val heq2
            linarith
          · have : (q₀.1 : ℝ) = ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) :=
              congrArg Subtype.val heq1
            have : ((g 0 i₀ z_sub : DoubleArrow).pi : ℝ) < (q₀.1 : ℝ) := h2
            linarith
          · cases hsideu : (g 0 i₀ z_sub : DoubleArrow).side <;> simp [y_succ, hsideu] at hs1 hs2)
    have hside_false := hD₁_side x_even hx_even_D₁
    rw [hside_true] at hside_false
    cases hside_false

end Papers.arxiv_2208_00509
