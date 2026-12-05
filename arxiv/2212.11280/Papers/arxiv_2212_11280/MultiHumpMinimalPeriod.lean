module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2212_11280.SingleHumpSubharmonics
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Multi-Hump Factorization, Subharmonic Multiplicity, and Minimal Periodicity

Multi-hump `k = ℓ = m` partition factorization,
and `\label{pr2.3}` (`\eqref{ii.23}`–`\eqref{ii.32}` of `arXiv:2212.11280v1`, `LG-MH-Z4.tex`). -/

public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral MeasureTheory Real Set

/-! ### 1. Multi-Hump Partition Factorization and Lemma 2.1 -/

/-- Multi-hump `AB` support decomposition (`\eqref{ii.23}`): `α` and `β` decompose on `[0, T]` into
`m ≥ 1` alternating nonnegative continuous humps `αᵢ` on `[t0 i, t1 i]` and `βᵢ` on `[t2 i, t3 i]`
ordered along `[0, T]`. -/
@[expose] def IsMultiHumpAB (T : ℝ) (α β : ℝ → ℝ) (m : ℕ) (αᵢ βᵢ : Fin m → ℝ → ℝ)
    (t0 t1 t2 t3 : Fin m → ℝ) : Prop :=
  1 ≤ m ∧
    (∀ i : Fin m, ContinuousOn (αᵢ i) (Icc 0 T) ∧ ContinuousOn (βᵢ i) (Icc 0 T)) ∧
    (∀ i : Fin m, ∀ t ∈ Icc 0 T, 0 ≤ αᵢ i t ∧ 0 ≤ βᵢ i t) ∧
    (∀ t ∈ Icc 0 T, α t = ∑ i : Fin m, αᵢ i t ∧ β t = ∑ i : Fin m, βᵢ i t) ∧
    (∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T) ∧
    (∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩) ∧
    (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0) ∧
    (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → βᵢ i t = 0)

theorem isMultiHumpAB_def (T : ℝ) (α β : ℝ → ℝ) (m : ℕ) (αᵢ βᵢ : Fin m → ℝ → ℝ)
    (t0 t1 t2 t3 : Fin m → ℝ) : IsMultiHumpAB T α β m αᵢ βᵢ t0 t1 t2 t3 = (1 ≤ m ∧
      (∀ i : Fin m, ContinuousOn (αᵢ i) (Icc 0 T) ∧ ContinuousOn (βᵢ i) (Icc 0 T)) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, 0 ≤ αᵢ i t ∧ 0 ≤ βᵢ i t) ∧
      (∀ t ∈ Icc 0 T, α t = ∑ i : Fin m, αᵢ i t ∧ β t = ∑ i : Fin m, βᵢ i t) ∧
      (∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → βᵢ i t = 0)) := rfl

@[simp, grind =] theorem isMultiHumpAB_iff {T : ℝ} {α β : ℝ → ℝ} {m : ℕ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ} :
    IsMultiHumpAB T α β m αᵢ βᵢ t0 t1 t2 t3 ↔ 1 ≤ m ∧
      (∀ i : Fin m, ContinuousOn (αᵢ i) (Icc 0 T) ∧ ContinuousOn (βᵢ i) (Icc 0 T)) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, 0 ≤ αᵢ i t ∧ 0 ≤ βᵢ i t) ∧
      (∀ t ∈ Icc 0 T, α t = ∑ i : Fin m, αᵢ i t ∧ β t = ∑ i : Fin m, βᵢ i t) ∧
      (∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → βᵢ i t = 0) := Iff.rfl

/-- Multi-hump `BA` support decomposition (`\eqref{ii.24}`): `α` and `β` decompose on `[0, T]` into
`m ≥ 1` alternating nonnegative continuous humps `βᵢ` on `[t0 i, t1 i]` and `αᵢ` on `[t2 i, t3 i]`
ordered along `[0, T]`. -/
@[expose] def IsMultiHumpBA (T : ℝ) (α β : ℝ → ℝ) (m : ℕ) (αᵢ βᵢ : Fin m → ℝ → ℝ)
    (t0 t1 t2 t3 : Fin m → ℝ) : Prop :=
  1 ≤ m ∧
    (∀ i : Fin m, ContinuousOn (αᵢ i) (Icc 0 T) ∧ ContinuousOn (βᵢ i) (Icc 0 T)) ∧
    (∀ i : Fin m, ∀ t ∈ Icc 0 T, 0 ≤ αᵢ i t ∧ 0 ≤ βᵢ i t) ∧
    (∀ t ∈ Icc 0 T, α t = ∑ i : Fin m, αᵢ i t ∧ β t = ∑ i : Fin m, βᵢ i t) ∧
    (∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T) ∧
    (∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩) ∧
    (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → βᵢ i t = 0) ∧
    (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0)

theorem isMultiHumpBA_def (T : ℝ) (α β : ℝ → ℝ) (m : ℕ) (αᵢ βᵢ : Fin m → ℝ → ℝ)
    (t0 t1 t2 t3 : Fin m → ℝ) : IsMultiHumpBA T α β m αᵢ βᵢ t0 t1 t2 t3 = (1 ≤ m ∧
      (∀ i : Fin m, ContinuousOn (αᵢ i) (Icc 0 T) ∧ ContinuousOn (βᵢ i) (Icc 0 T)) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, 0 ≤ αᵢ i t ∧ 0 ≤ βᵢ i t) ∧
      (∀ t ∈ Icc 0 T, α t = ∑ i : Fin m, αᵢ i t ∧ β t = ∑ i : Fin m, βᵢ i t) ∧
      (∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → βᵢ i t = 0) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0)) := rfl

@[simp, grind =] theorem isMultiHumpBA_iff {T : ℝ} {α β : ℝ → ℝ} {m : ℕ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ} :
    IsMultiHumpBA T α β m αᵢ βᵢ t0 t1 t2 t3 ↔ 1 ≤ m ∧
      (∀ i : Fin m, ContinuousOn (αᵢ i) (Icc 0 T) ∧ ContinuousOn (βᵢ i) (Icc 0 T)) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, 0 ≤ αᵢ i t ∧ 0 ≤ βᵢ i t) ∧
      (∀ t ∈ Icc 0 T, α t = ∑ i : Fin m, αᵢ i t ∧ β t = ∑ i : Fin m, βᵢ i t) ∧
      (∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → βᵢ i t = 0) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0) := Iff.rfl

private lemma mono_t3_t0 {T : ℝ} {m : ℕ} {t0 t1 t2 t3 : Fin m → ℝ}
    (hstep : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (hnext : ∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩)
    {i j : Fin m} (hij : i < j) : t3 i ≤ t0 j := by
  have aux : ∀ d : ℕ, ∀ (i j : Fin m), j.1 = i.1 + d + 1 → t3 i ≤ t0 j := by
    intro d; induction d with
    | zero =>
      intro i j hj
      simpa [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hj] using hnext i (by omega)
    | succ d ih =>
      intro i j hj
      let k : Fin m := ⟨i.1 + d + 1, by omega⟩
      have hik := ih i k rfl
      have hkj : j = ⟨k.1 + 1, by dsimp [k]; omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hk_ord := hstep k; have hknext := hnext k (by dsimp [k]; omega)
      rw [← hkj] at hknext; linarith [hk_ord.2.1, hk_ord.2.2.1, hk_ord.2.2.2.1]
  exact aux (j.1 - i.1 - 1) i j (by have := Fin.lt_def.mp hij; omega)

private lemma eq_zero_of_eqOn_Ioo {w : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Continuous w)
    (h : ∀ s ∈ Ioo a b, w s = 0) : ∀ s ∈ uIcc a b, w s = 0 := fun _ hs ↦
  closure_minimal (t := w ⁻¹' {0}) h (isClosed_singleton.preimage hc)
    (closure_Ioo hab.ne ▸ uIcc_of_le hab.le ▸ hs)

private lemma intervalIntegral_eq_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo a b, f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae' ?_ ?_
  · filter_upwards [MeasureTheory.Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)] with x hx hmem
    exact h x (hx.mpr hmem)
  · exact Filter.Eventually.of_forall fun x hmem ↦
      (not_lt.mpr hab (lt_of_lt_of_le hmem.1 hmem.2)).elim

private lemma intervalIntegral_eq_full_of_supp {T a b c d : ℝ} {φ ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc 0 T)) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hdT : d ≤ T) (hφψ : ∀ t ∈ Ioo a d, φ t = ψ t)
    (hsupp : ∀ t ∈ Icc 0 T, t ∉ Icc b c → ψ t = 0) :
    ∫ s in a..d, φ s = ∫ s in 0..T, ψ s := by
  have hi0 : IntervalIntegrable ψ volume 0 a :=
    (hc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc ha0
  have hia : IntervalIntegrable ψ volume a d :=
    (hc.mono (Icc_subset_Icc ha0 hdT)).intervalIntegrable_of_Icc (by linarith)
  have hiT : IntervalIntegrable ψ volume d T :=
    (hc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hdT
  have hL : ∫ s in 0..a, ψ s = 0 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo ha0 (g := fun _ ↦ 0) fun t ht ↦
      hsupp t ⟨ht.1.le, by linarith [ht.2]⟩ fun h ↦ by linarith [h.1, ht.2, hab]]; simp
  have hR : ∫ s in d..T, ψ s = 0 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hdT (g := fun _ ↦ 0) fun t ht ↦
      hsupp t ⟨by linarith [ht.1], ht.2.le⟩ fun h ↦ by linarith [h.2, ht.1, hcd]]; simp
  rw [intervalIntegral_eq_of_eqOn_Ioo (by linarith) hφψ]
  linarith [integral_add_adjacent_intervals hi0 hia,
    integral_add_adjacent_intervals (hi0.trans hia) hiT]

private lemma multiHump_split_interval {T : ℝ} {u v : ℝ → ℝ} {m : ℕ} {uᵢ vᵢ : Fin m → ℝ → ℝ}
    {t0 t1 t2 t3 : Fin m → ℝ} (huc : Continuous u) (hvc : Continuous v)
    (huic : ∀ j : Fin m, ContinuousOn (uᵢ j) (Icc 0 T))
    (hvic : ∀ j : Fin m, ContinuousOn (vᵢ j) (Icc 0 T))
    (hu_sum : ∀ t ∈ Icc 0 T, u t = ∑ j : Fin m, uᵢ j t)
    (hv_sum : ∀ t ∈ Icc 0 T, v t = ∑ j : Fin m, vᵢ j t)
    (hstep : ∀ j : Fin m, 0 ≤ t0 j ∧ t0 j < t1 j ∧ t1 j ≤ t2 j ∧ t2 j < t3 j ∧ t3 j ≤ T)
    (hnext : ∀ (j : Fin m) (hj : j.1 + 1 < m), t3 j ≤ t0 ⟨j.1 + 1, hj⟩)
    (hu_supp : ∀ j : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → uᵢ j t = 0)
    (hv_supp : ∀ j : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → vᵢ j t = 0)
    {i : Fin m} {a : ℝ} (ha0 : 0 ≤ a) (hat0 : a ≤ t0 i) (hprev : ∀ j : Fin m, j < i → t3 j ≤ a) :
    ((∀ s ∈ uIcc a (t1 i), v s = 0) ∧ ∫ s in a..t1 i, u s = ∫ s in 0..T, uᵢ i s) ∧
      ((∀ s ∈ uIcc (t1 i) (t3 i), u s = 0) ∧ ∫ s in t1 i..t3 i, v s = ∫ s in 0..T, vᵢ i s) := by
  have hi := hstep i
  have hmono {j k : Fin m} (hjk : j < k) : t3 j ≤ t0 k := mono_t3_t0 hstep hnext hjk
  have hv0 : ∀ s ∈ uIcc a (t1 i), v s = 0 :=
    eq_zero_of_eqOn_Ioo (by linarith [hi.2.1]) hvc fun s hs ↦ by
      have hsT : s ∈ Icc 0 T :=
        ⟨by linarith [hs.1], by linarith [hs.2, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]⟩
      rw [hv_sum s hsT]
      refine Finset.sum_eq_zero fun j _ ↦ hv_supp j s hsT fun hmem ↦ ?_
      rcases lt_trichotomy j i with hji | rfl | hij
      · linarith [hprev j hji, hs.1, hmem.2]
      · linarith [hs.2, hi.2.2.1, hmem.1]
      · have hj := hstep j
        linarith [hmono hij, hs.2, hi.2.2.1, hi.2.2.2.1, hj.2.1, hj.2.2.1, hmem.1]
  have hu0 : ∀ s ∈ uIcc (t1 i) (t3 i), u s = 0 :=
    eq_zero_of_eqOn_Ioo (by linarith [hi.2.2.1, hi.2.2.2.1]) huc fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨by linarith [hs.1, hi.1, hi.2.1], by linarith [hs.2, hi.2.2.2.2]⟩
      rw [hu_sum s hsT]
      refine Finset.sum_eq_zero fun j _ ↦ hu_supp j s hsT fun hmem ↦ ?_
      rcases lt_trichotomy j i with hji | rfl | hij
      · have hj := hstep j; linarith [hmono hji, hj.2.2.1, hj.2.2.2.1, hi.2.1, hs.1, hmem.2]
      · linarith [hs.1, hmem.2]
      · linarith [hmono hij, hs.2, hmem.1]
  have huI : ∫ s in a..t1 i, u s = ∫ s in 0..T, uᵢ i s := by
    refine intervalIntegral_eq_full_of_supp (huic i) ha0 hat0 hi.2.1.le le_rfl
      (by linarith [hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]) (fun s hs ↦ ?_) (hu_supp i)
    have hsT : s ∈ Icc 0 T :=
      ⟨by linarith [hs.1], by linarith [hs.2, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]⟩
    rw [hu_sum s hsT]
    refine Finset.sum_eq_single i (fun j _ hne ↦ hu_supp j s hsT fun hmem ↦ ?_) (by simp)
    rcases lt_or_gt_of_ne hne with hji | hij
    · have hj := hstep j; linarith [hprev j hji, hj.2.2.1, hj.2.2.2.1, hs.1, hmem.2]
    · linarith [hmono hij, hi.2.2.1, hi.2.2.2.1, hs.2, hmem.1]
  have hvI : ∫ s in t1 i..t3 i, v s = ∫ s in 0..T, vᵢ i s := by
    refine intervalIntegral_eq_full_of_supp (hvic i) (by linarith [hi.1, hi.2.1])
      hi.2.2.1 hi.2.2.2.1.le le_rfl hi.2.2.2.2 (fun s hs ↦ ?_) (hv_supp i)
    have hsT : s ∈ Icc 0 T := ⟨by linarith [hs.1, hi.1, hi.2.1], by linarith [hs.2, hi.2.2.2.2]⟩
    rw [hv_sum s hsT]
    refine Finset.sum_eq_single i (fun j _ hne ↦ hv_supp j s hsT fun hmem ↦ ?_) (by simp)
    rcases lt_or_gt_of_ne hne with hji | hij
    · linarith [hmono hji, hi.2.1, hs.1, hmem.2]
    · have hj := hstep j; linarith [hmono hij, hj.2.1, hj.2.2.1, hs.2, hmem.1]
  exact ⟨⟨hv0, huI⟩, hu0, hvI⟩

private lemma volterraFlow_multiHump_prefix_AB {T lam A₁ B₁ : ℝ} {α β : ℝ → ℝ} {m : ℕ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ} (hlam : 0 ≤ lam)
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpAB T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = B₁) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β 0 (t3 ⟨k - 1, by omega⟩) p = (singleHumpMapAB lam A₁ B₁)^[k] p := by
  have hstep_AB : ∀ (i : Fin m) (a : ℝ) (ha0 : 0 ≤ a) (hat0 : a ≤ t0 i)
      (hprev : ∀ j : Fin m, j < i → t3 j ≤ a) {q : ℝ × ℝ} (hq : 0 < q.1 ∧ 0 < q.2),
      volterraFlow lam α β a (t3 i) q = singleHumpMapAB lam A₁ B₁ q := by
    intro i a ha0 hat0 hprev q hq
    obtain ⟨⟨hv0, huI⟩, hu0, hvI⟩ := multiHump_split_interval hw.2.1 hw.2.2.1
      (fun j ↦ (hmh.2.1 j).1) (fun j ↦ (hmh.2.1 j).2) (fun t ht ↦ (hmh.2.2.2.1 t ht).1)
      (fun t ht ↦ (hmh.2.2.2.1 t ht).2) hmh.2.2.2.2.1 hmh.2.2.2.2.2.1
      hmh.2.2.2.2.2.2.1 hmh.2.2.2.2.2.2.2 ha0 hat0 hprev
    rw [← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg a (t1 i) (t3 i),
      volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 hu0 (volterraFlow_pos lam α β a (t1 i) q),
      volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 hv0 hq, huI, hvI, hA i, hB i]; rfl
  induction k, hk using Nat.le_induction with
  | base =>
    exact hstep_AB ⟨0, by omega⟩ 0 le_rfl (hmh.2.2.2.2.1 _).1
      (fun j hj ↦ (Nat.not_lt_zero j.1 (Fin.lt_def.mp hj)).elim) hp
  | succ k hk ih =>
    let i : Fin m := ⟨k, by omega⟩; let ip : Fin m := ⟨k - 1, by omega⟩
    have hprev : ∀ j : Fin m, j < i → t3 j ≤ t3 ip := fun j hj ↦ by
      rcases eq_or_lt_of_le (Fin.le_def.mpr (by
        change j.1 < k at hj; dsimp [ip]; omega : j.1 ≤ ip.1)) with hjeq | hlt
      · rw [hjeq]
      · have h1 := hmh.2.2.2.2.1 ip; have h2 := mono_t3_t0 hmh.2.2.2.2.1 hmh.2.2.2.2.2.1 hlt
        linarith [h1.2.1, h1.2.2.1, h1.2.2.2.1]
    have hiq := ih (by omega)
    have h0ip : 0 ≤ t3 ip := by
      have h := hmh.2.2.2.2.1 ip; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
    rw [show (⟨k + 1 - 1, _⟩ : Fin m) = i from Fin.ext (by simp [i]),
      ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg 0 (t3 ip) (t3 i),
      hiq, hstep_AB i (t3 ip) h0ip
        (mono_t3_t0 hmh.2.2.2.2.1 hmh.2.2.2.2.2.1 (Fin.lt_def.mpr (by dsimp [ip, i]; omega)))
        hprev (hiq ▸ volterraFlow_pos lam α β 0 (t3 ip) p), iterate_succ_apply']

private lemma volterraFlow_multiHump_prefix_BA {T lam A₁ B₁ : ℝ} {α β : ℝ → ℝ} {m : ℕ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ} (hlam : 0 ≤ lam)
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpBA T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = B₁) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β 0 (t3 ⟨k - 1, by omega⟩) p = (singleHumpMapBA lam A₁ B₁)^[k] p := by
  have hstep_BA : ∀ (i : Fin m) (a : ℝ) (ha0 : 0 ≤ a) (hat0 : a ≤ t0 i)
      (hprev : ∀ j : Fin m, j < i → t3 j ≤ a) {q : ℝ × ℝ} (hq : 0 < q.1 ∧ 0 < q.2),
      volterraFlow lam α β a (t3 i) q = singleHumpMapBA lam A₁ B₁ q := by
    intro i a ha0 hat0 hprev q hq
    obtain ⟨⟨hu0, hvI⟩, hv0, huI⟩ := multiHump_split_interval hw.2.2.1 hw.2.1
      (fun j ↦ (hmh.2.1 j).2) (fun j ↦ (hmh.2.1 j).1) (fun t ht ↦ (hmh.2.2.2.1 t ht).2)
      (fun t ht ↦ (hmh.2.2.2.1 t ht).1) hmh.2.2.2.2.1 hmh.2.2.2.2.2.1
      hmh.2.2.2.2.2.2.1 hmh.2.2.2.2.2.2.2 ha0 hat0 hprev
    rw [← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg a (t1 i) (t3 i),
      volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 hv0 (volterraFlow_pos lam α β a (t1 i) q),
      volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 hu0 hq, huI, hvI, hA i, hB i]; rfl
  induction k, hk using Nat.le_induction with
  | base =>
    exact hstep_BA ⟨0, by omega⟩ 0 le_rfl (hmh.2.2.2.2.1 _).1
      (fun j hj ↦ (Nat.not_lt_zero j.1 (Fin.lt_def.mp hj)).elim) hp
  | succ k hk ih =>
    let i : Fin m := ⟨k, by omega⟩; let ip : Fin m := ⟨k - 1, by omega⟩
    have hprev : ∀ j : Fin m, j < i → t3 j ≤ t3 ip := fun j hj ↦ by
      rcases eq_or_lt_of_le (Fin.le_def.mpr (by
        change j.1 < k at hj; dsimp [ip]; omega : j.1 ≤ ip.1)) with hjeq | hlt
      · rw [hjeq]
      · have h1 := hmh.2.2.2.2.1 ip; have h2 := mono_t3_t0 hmh.2.2.2.2.1 hmh.2.2.2.2.2.1 hlt
        linarith [h1.2.1, h1.2.2.1, h1.2.2.2.1]
    have hiq := ih (by omega)
    have h0ip : 0 ≤ t3 ip := by
      have h := hmh.2.2.2.2.1 ip; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
    rw [show (⟨k + 1 - 1, _⟩ : Fin m) = i from Fin.ext (by simp [i]),
      ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg 0 (t3 ip) (t3 i),
      hiq, hstep_BA i (t3 ip) h0ip
        (mono_t3_t0 hmh.2.2.2.2.1 hmh.2.2.2.2.2.1 (Fin.lt_def.mpr (by dsimp [ip, i]; omega)))
        hprev (hiq ▸ volterraFlow_pos lam α β 0 (t3 ip) p), iterate_succ_apply']

private lemma volterraFlow_tail_zero {T : ℝ} {u v : ℝ → ℝ} {m : ℕ} {uᵢ vᵢ : Fin m → ℝ → ℝ}
    {t0 t1 t2 t3 : Fin m → ℝ} (hm : 1 ≤ m)
    (hsum : ∀ t ∈ Icc 0 T, u t = ∑ i : Fin m, uᵢ i t ∧ v t = ∑ i : Fin m, vᵢ i t)
    (hstep : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (hnext : ∀ (i : Fin m) (hi : i.1 + 1 < m), t3 i ≤ t0 ⟨i.1 + 1, hi⟩)
    (hs1 : ∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → uᵢ i t = 0)
    (hs2 : ∀ i : Fin m, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → vᵢ i t = 0) :
    ∀ s ∈ Ioo (t3 ⟨m - 1, by omega⟩) T, u s = 0 ∧ v s = 0 := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast := hstep last
  have hle_last (j : Fin m) : t3 j ≤ t3 last := by
    rcases eq_or_lt_of_le (Fin.le_def.mpr (by dsimp [last]; omega : j.1 ≤ last.1)) with
      hjeq | hjl
    · rw [hjeq]
    · linarith [mono_t3_t0 hstep hnext hjl, hlast.2.1, hlast.2.2.1, hlast.2.2.2.1]
  intro s hs
  have hsT : s ∈ Icc 0 T :=
    ⟨by linarith [hlast.1, hlast.2.1, hlast.2.2.1, hlast.2.2.2.1, hs.1], hs.2.le⟩
  rw [(hsum s hsT).1, (hsum s hsT).2]
  refine ⟨Finset.sum_eq_zero fun j _ ↦ hs1 j s hsT fun hmem ↦ ?_,
    Finset.sum_eq_zero fun j _ ↦ hs2 j s hsT fun hmem ↦ ?_⟩
  · have hj := hstep j; linarith [hle_last j, hj.2.2.1, hj.2.2.2.1, hs.1, hmem.2]
  · linarith [hle_last j, hs.1, hmem.2]

private lemma volterraFlow_eq_self_of_zero (lam : ℝ) {a T : ℝ} {α β : ℝ → ℝ} (haT : a ≤ T)
    (hα : Continuous α) (hβ : Continuous β) (hzero : ∀ s ∈ Ioo a T, α s = 0 ∧ β s = 0)
    {q : ℝ × ℝ} (hq : 0 < q.1 ∧ 0 < q.2) : volterraFlow lam α β a T q = q := by
  rcases eq_or_lt_of_le haT with rfl | hlt
  · exact volterraFlow_init lam α β a hq
  · rw [volterraFlow_on_alpha_zero hα hβ (eq_zero_of_eqOn_Ioo hlt hα fun s hs ↦ (hzero s hs).1) hq,
      integral_congr (a := a) (b := T) (g := fun _ ↦ 0)
        (eq_zero_of_eqOn_Ioo hlt hβ fun s hs ↦ (hzero s hs).2)]
    ext <;> simp [betaShear_apply]

/-- Multi-hump `AB` Poincaré factorization (`\eqref{ii.23}`): for `m` alternating `α`/`β` humps
with common integrals `A₁` and `B₁`, `volterraPoincareMap T lam α β` equals
`(singleHumpMapAB lam A₁ B₁)^[m]` on the positive quadrant. -/
theorem volterraPoincareMap_eq_iterate_singleHumpMapAB {T lam A₁ B₁ : ℝ} {α β : ℝ → ℝ} {m : ℕ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ} (hlam : 0 ≤ lam)
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpAB T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = B₁) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraPoincareMap T lam α β p = (singleHumpMapAB lam A₁ B₁)^[m] p := by
  have hm : 1 ≤ m := hmh.1
  have hpref := volterraFlow_multiHump_prefix_AB hlam hw hmh hA hB m hm le_rfl hp
  have hzero := volterraFlow_tail_zero hm hmh.2.2.2.1 hmh.2.2.2.2.1 hmh.2.2.2.2.2.1
    hmh.2.2.2.2.2.2.1 hmh.2.2.2.2.2.2.2
  have htail := volterraFlow_eq_self_of_zero lam (hmh.2.2.2.2.1 ⟨m - 1, by omega⟩).2.2.2.2
    hw.2.1 hw.2.2.1 hzero (hpref ▸ volterraFlow_pos lam α β 0 (t3 ⟨m - 1, by omega⟩) p)
  rw [volterraPoincareMap_apply,
    ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg 0
      (t3 ⟨m - 1, by omega⟩) T p, hpref, htail]

/-- Multi-hump `BA` Poincaré factorization (`\eqref{ii.24}`): for `m` alternating `β`/`α` humps
with common integrals `A₁` and `B₁`, `volterraPoincareMap T lam α β` equals
`(singleHumpMapBA lam A₁ B₁)^[m]` on the positive quadrant. -/
theorem volterraPoincareMap_eq_iterate_singleHumpMapBA {T lam A₁ B₁ : ℝ} {α β : ℝ → ℝ} {m : ℕ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ} (hlam : 0 ≤ lam)
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpBA T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = B₁) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraPoincareMap T lam α β p = (singleHumpMapBA lam A₁ B₁)^[m] p := by
  have hm : 1 ≤ m := hmh.1
  have hpref := volterraFlow_multiHump_prefix_BA hlam hw hmh hA hB m hm le_rfl hp
  have hzero := volterraFlow_tail_zero hm
    (fun t ht ↦ ⟨(hmh.2.2.2.1 t ht).2, (hmh.2.2.2.1 t ht).1⟩) hmh.2.2.2.2.1 hmh.2.2.2.2.2.1
    hmh.2.2.2.2.2.2.1 hmh.2.2.2.2.2.2.2
  have htail := volterraFlow_eq_self_of_zero lam (hmh.2.2.2.2.1 ⟨m - 1, by omega⟩).2.2.2.2
    hw.2.1 hw.2.2.1 (fun s hs ↦ (hzero s hs).symm)
    (hpref ▸ volterraFlow_pos lam α β 0 (t3 ⟨m - 1, by omega⟩) p)
  rw [volterraPoincareMap_apply,
    ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg 0
      (t3 ⟨m - 1, by omega⟩) T p, hpref, htail]

/-- Lemma 2.1 (`\label{le2.1}`, `AB` case): whenever `n * m = q * r` (`n, m, q, r ≥ 1`) and two
admissible multi-hump `AB` weight families share common hump integrals `A₁` and `B₁`, their iterated
Poincaré maps coincide on the positive quadrant. -/
theorem lemma2_1_AB {n m q r : ℕ} (hnm : n * m = q * r) {T T' lam A₁ B₁ : ℝ}
    {α β α' β' : ℝ → ℝ} {αᵢ βᵢ : Fin m → ℝ → ℝ} {αᵢ' βᵢ' : Fin r → ℝ → ℝ}
    {t0 t1 t2 t3 : Fin m → ℝ} {s0 s1 s2 s3 : Fin r → ℝ} (hlam : 0 ≤ lam)
    (hw : AdmissibleWeights T α β) (hw' : AdmissibleWeights T' α' β')
    (hmh : IsMultiHumpAB T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hmh' : IsMultiHumpAB T' α' β' r αᵢ' βᵢ' s0 s1 s2 s3)
    (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁) (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = B₁)
    (hA' : ∀ j : Fin r, ∫ s in 0..T', αᵢ' j s = A₁)
    (hB' : ∀ j : Fin r, ∫ s in 0..T', βᵢ' j s = B₁) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    (volterraPoincareMap T lam α β)^[n] p = (volterraPoincareMap T' lam α' β')^[q] p := by
  have h1 := poincare_iterate_eq_of_eq_on_pos
    ((bijOn_singleHumpMapAB_posQuadrant lam A₁ B₁).mapsTo.iterate m)
    (fun _ hq ↦ volterraPoincareMap_eq_iterate_singleHumpMapAB hlam hw hmh hA hB hq) n hp
  have h2 := poincare_iterate_eq_of_eq_on_pos
    ((bijOn_singleHumpMapAB_posQuadrant lam A₁ B₁).mapsTo.iterate r)
    (fun _ hq ↦ volterraPoincareMap_eq_iterate_singleHumpMapAB hlam hw' hmh' hA' hB' hq) q hp
  rw [h1, h2, ← iterate_mul, ← iterate_mul, mul_comm m n, mul_comm r q, hnm]

/-- Lemma 2.1 (`\label{le2.1}`, `BA` case): whenever `n * m = q * r` (`n, m, q, r ≥ 1`) and two
admissible multi-hump `BA` weight families share common hump integrals `A₁` and `B₁`, their iterated
Poincaré maps coincide on the positive quadrant. -/
theorem lemma2_1_BA {n m q r : ℕ} (hnm : n * m = q * r) {T T' lam A₁ B₁ : ℝ}
    {α β α' β' : ℝ → ℝ} {αᵢ βᵢ : Fin m → ℝ → ℝ} {αᵢ' βᵢ' : Fin r → ℝ → ℝ}
    {t0 t1 t2 t3 : Fin m → ℝ} {s0 s1 s2 s3 : Fin r → ℝ} (hlam : 0 ≤ lam)
    (hw : AdmissibleWeights T α β) (hw' : AdmissibleWeights T' α' β')
    (hmh : IsMultiHumpBA T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hmh' : IsMultiHumpBA T' α' β' r αᵢ' βᵢ' s0 s1 s2 s3)
    (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁) (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = B₁)
    (hA' : ∀ j : Fin r, ∫ s in 0..T', αᵢ' j s = A₁)
    (hB' : ∀ j : Fin r, ∫ s in 0..T', βᵢ' j s = B₁) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    (volterraPoincareMap T lam α β)^[n] p = (volterraPoincareMap T' lam α' β')^[q] p := by
  have h1 := poincare_iterate_eq_of_eq_on_pos
    ((bijOn_singleHumpMapBA_posQuadrant lam A₁ B₁).mapsTo.iterate m)
    (fun _ hq ↦ volterraPoincareMap_eq_iterate_singleHumpMapBA hlam hw hmh hA hB hq) n hp
  have h2 := poincare_iterate_eq_of_eq_on_pos
    ((bijOn_singleHumpMapBA_posQuadrant lam A₁ B₁).mapsTo.iterate r)
    (fun _ hq ↦ volterraPoincareMap_eq_iterate_singleHumpMapBA hlam hw' hmh' hA' hB' hq) q hp
  rw [h1, h2, ← iterate_mul, ← iterate_mul, mul_comm m n, mul_comm r q, hnm]

/-! ### 2. Multi-Hump Subharmonic Multiplicity (Theorem 2.3) -/

private noncomputable def scaledHumpMap (b : Bool) (r : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  if b then singleHumpMapAB 1 r r else singleHumpMapBA 1 r r

private lemma mapsTo_scaledHumpMap (b : Bool) (r : ℝ) :
    MapsTo (scaledHumpMap b r) posQuadrant posQuadrant := by
  cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true]
  · exact (bijOn_singleHumpMapBA_posQuadrant 1 r r).mapsTo
  · exact (bijOn_singleHumpMapAB_posQuadrant 1 r r).mapsTo

private lemma poincare_eq_iterate_scaledHumpMap {b : Bool} {m : ℕ} {T lam A₁ : ℝ} {α β : ℝ → ℝ}
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁)^[m] p)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraPoincareMap T lam α β p = (scaledHumpMap b (lam * A₁))^[m] p := by
  rw [hPF p hp]; cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true]
  · rw [singleHumpMapBA_eq_one_mul]
  · rw [singleHumpMapAB_eq_one_mul]

private lemma multiHump_diag_subharmonics_of_indexFinset {b : Bool} {n m : ℕ} (hn : 1 ≤ n)
    {T lam A₁ : ℝ} (hlam : 0 < lam) {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁)^[m] p)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j ∧ (j : ℝ) * π < linStepAngle b (lam * A₁) (n * m) (1, 1))
    (hA0 : 0 < A₁) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = 2 * J.card ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 = (z 0).2 ∧
        ∃ X ≠ 0, ∃ j ∈ J, z 0 = (exp X, exp X) ∧
          halfStepAngle b (lam * A₁) (n * m) X = (j : ℝ) * π := by
  classical
  set r := lam * A₁
  have hr0 : 0 ≤ r := by positivity
  have hfix (X : ℝ) (hX : X ≠ 0) (j : ℕ) (hj : halfStepAngle b r (n * m) X = (j : ℝ) * π) :
      (scaledHumpMap b r)^[n * m] (exp X, exp X) = (exp X, exp X) := by
    cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true]
    · exact (singleHumpMapBA_iterate_expCoord_diag_iff_angle (n * m) hr0 hX).mpr ⟨j, hj⟩
    · exact (singleHumpMapAB_iterate_expCoord_diag_iff_angle (n * m) hr0 hX).mpr ⟨j, hj⟩
  have hroots (j : ℕ) :
      (∃ Xpos > 0, halfStepAngle b r (n * m) Xpos = (j : ℝ) * π) ∧
        (∃ Xneg < 0, halfStepAngle b r (n * m) Xneg = (j : ℝ) * π) →
      ∃ p : ℝ × ℝ, 0 < p.1 ∧ p.2 < 0 ∧ halfStepAngle b r (n * m) p.1 = (j : ℝ) * π ∧
        halfStepAngle b r (n * m) p.2 = (j : ℝ) * π := by
    rintro ⟨⟨xp, hxp, hpx⟩, ⟨xn, hxn, hnx⟩⟩; exact ⟨(xp, xn), hxp, hxn, hpx, hnx⟩
  let pick (j : ℕ) : ℝ × ℝ :=
    if h : j ∈ J then
      Classical.choose (hroots j (exists_pos_and_neg_halfStepAngle_of_linStepAngle hr0
        (hJ j h).2 (hJ j h).1 le_rfl))
    else (1, -1)
  have hpick {j : ℕ} (hj : j ∈ J) : 0 < (pick j).1 ∧ (pick j).2 < 0 ∧
      halfStepAngle b r (n * m) (pick j).1 = (j : ℝ) * π ∧
      halfStepAngle b r (n * m) (pick j).2 = (j : ℝ) * π := by
    simpa [pick, hj] using Classical.choose_spec (hroots j
      (exists_pos_and_neg_halfStepAngle_of_linStepAngle hr0 (hJ j hj).2 (hJ j hj).1 le_rfl))
  let Xof : ℕ × Bool → ℝ := fun p ↦ if p.2 then (pick p.1).1 else (pick p.1).2
  have hX_inj : InjOn Xof ↑(J ×ˢ ({true, false} : Finset Bool)) := by
    rintro ⟨j₁, b₁⟩ h₁ ⟨j₂, b₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hj₁ := hpick h₁.1; have hj₂ := hpick h₂.1
    cases b₁ <;> cases b₂ <;> dsimp [Xof] at heq
    · have hpi : (j₁ : ℝ) * π = (j₂ : ℝ) * π := by rw [← hj₁.2.2.2, ← hj₂.2.2.2, heq]
      have hj : j₁ = j₂ := by exact_mod_cast mul_right_cancel₀ pi_ne_zero hpi
      subst hj; rfl
    · linarith [hj₁.2.1, hj₂.1]
    · linarith [hj₁.1, hj₂.2.1]
    · have hpi : (j₁ : ℝ) * π = (j₂ : ℝ) * π := by rw [← hj₁.2.2.1, ← hj₂.2.2.1, heq]
      have hj : j₁ = j₂ := by exact_mod_cast mul_right_cancel₀ pi_ne_zero hpi
      subst hj; rfl
  let Φ : ℕ × Bool → (ℝ → ℝ × ℝ) :=
    fun p t ↦ volterraFlow lam α β 0 t (exp (Xof p), exp (Xof p))
  have hΦ_inj : InjOn Φ ↑(J ×ˢ ({true, false} : Finset Bool)) := fun u hu v hv heq ↦
    hX_inj hu hv <| exp_injective <| by
      have h0 := congrArg Prod.fst (congrFun heq 0); dsimp only [Φ] at h0
      rwa [volterraFlow_init lam α β 0 ⟨exp_pos _, exp_pos _⟩,
        volterraFlow_init lam α β 0 ⟨exp_pos _, exp_pos _⟩] at h0
  refine ⟨(J ×ˢ ({true, false} : Finset Bool)).image Φ, ?_, fun z hz ↦ ?_⟩
  · rw [Finset.card_image_of_injOn hΦ_inj, Finset.card_product, Finset.card_pair (by decide),
      mul_comm]
  · obtain ⟨⟨j, pos⟩, hjmem, rfl⟩ := Finset.mem_image.mp hz
    have hjJ : j ∈ J := (Finset.mem_product.mp hjmem).1
    have hpj := hpick hjJ
    have hX_ne : Xof (j, pos) ≠ 0 := by
      cases pos <;> simp only [Xof, ↓reduceIte, Bool.false_eq_true]
      exacts [hpj.2.1.ne, hpj.1.ne']
    have hang : halfStepAngle b r (n * m) (Xof (j, pos)) = (j : ℝ) * π := by
      cases pos <;> simp only [Xof, ↓reduceIte, Bool.false_eq_true]
      exacts [hpj.2.2.2, hpj.2.2.1]
    have h0 : Φ (j, pos) 0 = (exp (Xof (j, pos)), exp (Xof (j, pos))) :=
      volterraFlow_init lam α β 0 ⟨exp_pos _, exp_pos _⟩
    have hfix_it : ((scaledHumpMap b r)^[m])^[n] (exp (Xof (j, pos)), exp (Xof (j, pos))) =
        (exp (Xof (j, pos)), exp (Xof (j, pos))) := by
      rw [← iterate_mul, mul_comm m n]; exact hfix _ hX_ne j hang
    have hcoex : IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β (Φ (j, pos)) :=
      ⟨(isCoexistenceState_iff_mapFixed hn hlam.le hw ((mapsTo_scaledHumpMap b r).iterate m)
        (fun _ hp ↦ poincare_eq_iterate_scaledHumpMap hPF hp)).mpr
        ⟨fun _ ↦ by rw [h0], h0 ▸ ⟨exp_pos _, exp_pos _⟩, h0 ▸ hfix_it⟩,
        fun he ↦ hX_ne ((exp_eq_one_iff _).mp (congrArg Prod.fst (h0.symm.trans he)))⟩
    exact ⟨hcoex, by rw [h0], Xof (j, pos), hX_ne, j, hjJ, h0, hang⟩

/-- Theorem 2.3 (`\label{th2.3}`, `AB` case): under `\eqref{ii.23}` and `\eqref{ii.25}`
(`A₁ = B₁ > 0`), for `n ≥ 1` and `lam > 2 / A₁`, there exist at least `nuCount (n * m)` distinct
nontrivial diagonal `nT`-periodic coexistence states. -/
theorem theorem2_3_AB {n m : ℕ} (hn : 1 ≤ n) {T lam A₁ : ℝ} {α β : ℝ → ℝ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ}
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpAB T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA0 : 0 < A₁) (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = A₁) (hlam : 2 / A₁ < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = nuCount (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 = (z 0).2 := by
  have hm : 1 ≤ m := hmh.1
  by_cases hnm : 2 ≤ n * m
  · have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA0) hlam
    have hr : 2 < lam * A₁ := by linarith [(div_lt_iff₀ hA0).mp hlam]
    obtain ⟨S, hcard, hmem⟩ := multiHump_diag_subharmonics_of_indexFinset (b := true) hn
      hlam_pos hw (fun p hp ↦ by
        simpa using volterraPoincareMap_eq_iterate_singleHumpMapAB hlam_pos.le hw hmh hA hB hp)
      (Finset.Icc 1 (n * m / 2)) (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨hj.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2) pi_pos.le)
          (linStepAngle_AB_gt hnm hr)⟩) hA0
    refine ⟨S, ?_, fun z hz ↦ ⟨(hmem z hz).1, (hmem z hz).2.1⟩⟩
    rw [hcard, Nat.card_Icc, nuCount_eq]; omega
  · have hpos : 1 ≤ n * m := Nat.mul_pos hn hm
    have h1 : n * m = 1 := by omega
    exact ⟨∅, by simp [h1, nuCount_eq], by simp⟩

/-- Theorem 2.3 (`\label{th2.3}`, `BA` case): under `\eqref{ii.24}` and `\eqref{ii.25}`
(`A₁ = B₁ > 0`), for `n ≥ 1` and `lam > 2 / A₁`, there exist at least `muCount (n * m)` distinct
nontrivial diagonal `nT`-periodic coexistence states, plus `2` antidiagonal states when
`Even (n * m)`, yielding `nuCount (n * m)` total nontrivial `nT`-periodic coexistence states. -/
theorem theorem2_3_BA {n m : ℕ} (hn : 1 ≤ n) {T lam A₁ : ℝ} {α β : ℝ → ℝ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ}
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpBA T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA0 : 0 < A₁) (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = A₁) (hlam : 2 / A₁ < lam) :
    (∃ S : Finset (ℝ → ℝ × ℝ), S.card = muCount (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 = (z 0).2) ∧
    (Even (n * m) → ∃ S_anti : Finset (ℝ → ℝ × ℝ), S_anti.card = 2 ∧
      ∀ z ∈ S_anti, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        (z 0).1 + (z 0).2 = 2) ∧
    (∃ S_tot : Finset (ℝ → ℝ × ℝ), S_tot.card = nuCount (n * m) ∧
      ∀ z ∈ S_tot, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z) := by
  classical
  have hm : 1 ≤ m := hmh.1
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA0) hlam
  have hdiag : ∃ S : Finset (ℝ → ℝ × ℝ), S.card = muCount (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 = (z 0).2 := by
    by_cases hnm : 3 ≤ n * m
    · have hr : 2 < lam * A₁ := by linarith [(div_lt_iff₀ hA0).mp hlam]
      obtain ⟨S, hcard, hmem⟩ := multiHump_diag_subharmonics_of_indexFinset (b := false) hn
        hlam_pos hw (fun p hp ↦ by
          simpa using volterraPoincareMap_eq_iterate_singleHumpMapBA hlam_pos.le hw hmh hA hB hp)
        (Finset.Icc 1 ((n * m - 1) / 2)) (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact ⟨hj.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2)
            pi_pos.le) (linStepAngle_BA_gt hnm hr)⟩) hA0
      refine ⟨S, ?_, fun z hz ↦ ⟨(hmem z hz).1, (hmem z hz).2.1⟩⟩
      rw [hcard, Nat.card_Icc, muCount_eq]; omega
    · have hpos : 1 ≤ n * m := Nat.mul_pos hn hm
      have hmu0 : muCount (n * m) = 0 := by
        rcases (by omega : n * m = 1 ∨ n * m = 2) with h | h <;> simp [h, muCount_eq]
      exact ⟨∅, by simp [hmu0], by simp⟩
  have hanti : Even (n * m) → ∃ S_anti : Finset (ℝ → ℝ × ℝ), S_anti.card = 2 ∧
      ∀ z ∈ S_anti, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        (z 0).1 + (z 0).2 = 2 := fun heven ↦ by
    have hlam' : 2 / √(A₁ * A₁) < lam := by rwa [sqrt_mul_self hA0.le]
    obtain ⟨p₁, p₂, hpne, hpair⟩ :=
      Set.ncard_eq_two.mp (ncard_singleHumpMapBA_sq_fixed hA0 hA0 hlam')
    have hp1 : p₁ ∈ {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧
        (singleHumpMapBA lam A₁ A₁)^[2] q = q} := hpair ▸ Or.inl rfl
    have hp2 : p₂ ∈ {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧
        (singleHumpMapBA lam A₁ A₁)^[2] q = q} := hpair ▸ Or.inr rfl
    let z₁ : ℝ → ℝ × ℝ := fun t ↦ volterraFlow lam α β 0 t p₁
    let z₂ : ℝ → ℝ × ℝ := fun t ↦ volterraFlow lam α β 0 t p₂
    have hz_ne : z₁ ≠ z₂ := fun h ↦ hpne <| by
      simpa [z₁, z₂, volterraFlow_init lam α β 0 hp1.1,
        volterraFlow_init lam α β 0 hp2.1] using congrFun h 0
    have hmem {p : ℝ × ℝ} (hp : (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧
        (singleHumpMapBA lam A₁ A₁)^[2] p = p) :
        IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β (fun t ↦ volterraFlow lam α β 0 t p) ∧
          ((fun t ↦ volterraFlow lam α β 0 t p) 0).1 +
            ((fun t ↦ volterraFlow lam α β 0 t p) 0).2 = 2 := by
      have h0 : volterraFlow lam α β 0 0 p = p := volterraFlow_init lam α β 0 hp.1
      obtain ⟨k, hk⟩ := heven
      have hfix_nm : ((singleHumpMapBA lam A₁ A₁)^[m])^[n] p = p := by
        rw [← iterate_mul, mul_comm m n, hk, ← two_mul, iterate_mul, iterate_fixed hp.2.2]
      refine ⟨⟨(isCoexistenceState_iff_mapFixed hn hlam_pos.le hw
          ((bijOn_singleHumpMapBA_posQuadrant lam A₁ A₁).mapsTo.iterate m)
          (fun _ hq ↦ volterraPoincareMap_eq_iterate_singleHumpMapBA hlam_pos.le hw hmh hA hB
            hq)).mpr ⟨fun _ ↦ by rw [h0], by rw [h0]; exact hp.1, by rw [h0]; exact hfix_nm⟩,
          fun he ↦ hp.2.1 (by dsimp only at he; rw [h0] at he; exact he)⟩, ?_⟩
      dsimp only; rw [h0]; exact singleHumpMapBA_sq_fixed_antidiag hlam_pos hA0 hp.1 hp.2.2
    refine ⟨{z₁, z₂}, Finset.card_pair hz_ne, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    exacts [hmem hp1, (Finset.mem_singleton.mp hz') ▸ hmem hp2]
  refine ⟨hdiag, hanti, ?_⟩
  rcases Nat.even_or_odd (n * m) with heven | hodd
  · obtain ⟨S, hSc, hSm⟩ := hdiag
    obtain ⟨S_anti, hAc, hAm⟩ := hanti heven
    have hdisj : Disjoint S S_anti := Finset.disjoint_left.mpr fun z hzS hzA ↦
      (hSm z hzS).1.2 (Prod.ext (by linarith [(hSm z hzS).2, (hAm z hzA).2])
        (by linarith [(hSm z hzS).2, (hAm z hzA).2]))
    have hnm2 : 2 ≤ n * m := by obtain ⟨k, hk⟩ := heven; have := Nat.mul_pos hn hm; omega
    refine ⟨S ∪ S_anti, ?_, fun z hz ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hSc, hAc, muCount_def, nuCount_def,
        ite_eq_left_iff.mpr fun h ↦ absurd heven h, ite_eq_left_iff.mpr fun h ↦ absurd heven h]
      omega
    · rcases Finset.mem_union.mp hz with h | h; exacts [(hSm z h).1, (hAm z h).1]
  · obtain ⟨S, hSc, hSm⟩ := hdiag
    have hne : ¬ Even (n * m) := Nat.not_even_iff_odd.mpr hodd
    exact ⟨S, by rw [hSc, muCount_def, nuCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne], fun z hz ↦ (hSm z hz).1⟩

/-! ### 3. Minimal-Period Subharmonic Multiplicity (Theorem 2.4) -/

private lemma two_mul_card_coprime_half_eq_totient {N : ℕ} (hN : 2 < N) :
    2 * ((Finset.Icc 1 ((N - 1) / 2)).filter (Nat.Coprime · N)).card = Nat.totient N := by
  let J := (Finset.Icc 1 ((N - 1) / 2)).filter (Nat.Coprime · N)
  let J' := J.image (fun j ↦ N - j)
  have hsub_cop {x : ℕ} (hx : x ≤ N) : N.Coprime (N - x) ↔ N.Coprime x := by
    have h1 : N - (N - x) = x := by omega
    calc N.Coprime (N - x) ↔ (N - x).Coprime N := Nat.coprime_comm
      _ ↔ (N - x).Coprime (N - (N - x)) := (Nat.coprime_sub_self_right (by omega)).symm
      _ ↔ (N - x).Coprime x := by rw [h1]
      _ ↔ N.Coprime x := Nat.coprime_sub_self_left hx
  have hpart : (Finset.range N).filter N.Coprime = J ∪ J' := by
    ext a; simp only [J, J', Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨haN, hcop⟩ ↦ ?_, fun h ↦ ?_⟩
    · have ha0 : a ≠ 0 := fun h0 ↦ by subst h0; simp only [Nat.coprime_zero_right] at hcop; omega
      rcases le_or_gt a ((N - 1) / 2) with hle | hgt
      · exact Or.inl ⟨⟨by omega, hle⟩, hcop.symm⟩
      · have hne_half : 2 * a ≠ N := fun h2 ↦ by
          have ha1 := Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩)
          omega
        refine Or.inr ⟨N - a, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [Nat.coprime_comm]; exact (hsub_cop (by omega)).mpr hcop
    · rcases h with ⟨⟨_, hle⟩, hcop⟩ | ⟨j, ⟨⟨hj1, hjle⟩, hcop⟩, rfl⟩
      · exact ⟨by omega, hcop.symm⟩
      · refine ⟨by omega, (hsub_cop (by omega)).mpr hcop.symm⟩
  have hdisj : Disjoint J J' := Finset.disjoint_left.mpr fun a ha ha' ↦ by
    simp only [J, J', Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at ha ha'
    obtain ⟨j, ⟨⟨_, hjle⟩, _⟩, rfl⟩ := ha'; omega
  have hinj : InjOn (fun j ↦ N - j) ↑J := fun a ha b hb h ↦ by
    simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    dsimp only at h; omega
  rw [Nat.totient_eq_card_coprime, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj, two_mul]

private lemma multiHump_minimalPeriod_of_coprime {b : Bool} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {T lam A₁ : ℝ} (hlam : 0 < lam) (hA : 0 < A₁) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁)^[m] p)
    (hstep0 : ∀ p, 0 < p.1 ∧ 0 < p.2 → ∃ t₀ : ℝ, volterraFlow lam α β 0 t₀ p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁) p)
    {z : ℝ → ℝ × ℝ} (hz : IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z)
    {X : ℝ} (hX : X ≠ 0) (hz0 : z 0 = (exp X, exp X)) {j : ℕ}
    (hang : halfStepAngle b (lam * A₁) (n * m) X = (j : ℝ) * π)
    (hcop : Nat.Coprime j (n * m)) : HasMinimalPeriodMultiple n T z := by
  set r := lam * A₁
  have hr0 : 0 ≤ r := by positivity
  have hflow_all (t : ℝ) : z t = volterraFlow lam α β 0 t (z 0) :=
    eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz.1.2 hz.1.1.2 0 t
  have hnonconst : IsNonconstantSol z := by
    obtain ⟨t₀, ht₀⟩ := hstep0 (z 0) (hz.1.2 0)
    have ht₀' : z t₀ = scaledHumpMap b r (z 0) := by
      rw [hflow_all t₀, ht₀]; cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true]
      · rw [singleHumpMapBA_eq_one_mul]
      · rw [singleHumpMapAB_eq_one_mul]
    refine ⟨t₀, fun hcon ↦ hz.2 ?_⟩
    have hfix1 : scaledHumpMap b r (z 0) = z 0 := ht₀'.symm.trans hcon
    cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true] at hfix1
    · exact (singleHumpMapBA_fixed_iff one_ne_zero (mul_ne_zero hlam.ne' hA.ne')
        (mul_ne_zero hlam.ne' hA.ne') (hz.1.2 0)).mp hfix1
    · exact (singleHumpMapAB_fixed_iff one_ne_zero (mul_ne_zero hlam.ne' hA.ne')
        (mul_ne_zero hlam.ne' hA.ne') (hz.1.2 0)).mp hfix1
  refine ⟨hn, hnonconst, hz.1.1.1, fun d hd1 hdn hper ↦ ?_⟩
  have hz_d : z ((d : ℝ) * T) = z 0 := by simpa only [zero_add] using hper 0
  rw [hflow_all ((d : ℝ) * T), ← volterraPoincareMap_iterate hlam.le hw d (hz.1.2 0),
    poincare_iterate_eq_of_eq_on_pos ((mapsTo_scaledHumpMap b r).iterate m)
      (fun _ hp ↦ poincare_eq_iterate_scaledHumpMap hPF hp) d (hz.1.2 0),
    ← iterate_mul, mul_comm m d, hz0] at hz_d
  have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm
  have hdm_lt : d * m < n * m := Nat.mul_lt_mul_of_pos_right hdn hm
  cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true] at hz_d
  · exact halfStepAngleBA_minimalPeriod_of_coprime hr0 hX hang hcop (d * m) hdm1 hdm_lt hz_d
  · exact halfStepAngleAB_minimalPeriod_of_coprime hr0 hX hang hcop (d * m) hdm1 hdm_lt hz_d

private lemma theorem2_4_aux {b : Bool} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : 2 < n * m)
    {T lam A₁ : ℝ} {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (hA0 : 0 < A₁)
    (hlam : 2 / A₁ < lam)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁)^[m] p)
    (hstep0 : ∀ p, 0 < p.1 ∧ 0 < p.2 → ∃ t₀ : ℝ, volterraFlow lam α β 0 t₀ p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁) p) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z ∧ (z 0).1 = (z 0).2 := by
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA0) hlam
  have hr : 2 < lam * A₁ := by linarith [(div_lt_iff₀ hA0).mp hlam]
  let J := (Finset.Icc 1 ((n * m - 1) / 2)).filter (Nat.Coprime · (n * m))
  obtain ⟨S, hcard, hmem⟩ := multiHump_diag_subharmonics_of_indexFinset hn hlam_pos hw hPF J
    (fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hjle : j ≤ (n * m) / 2 := by omega
      refine ⟨hjI.1, ?_⟩
      cases b
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hjI.2) pi_pos.le)
          (linStepAngle_BA_gt hnm hr)
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hjle) pi_pos.le)
          (linStepAngle_AB_gt (by omega) hr)) hA0
  refine ⟨S, hcard.trans (two_mul_card_coprime_half_eq_totient hnm), fun z hz ↦ ?_⟩
  obtain ⟨hcoex, hdiag, X, hX, j, hjJ, hz0, hang⟩ := hmem z hz
  exact ⟨hcoex, multiHump_minimalPeriod_of_coprime hn hm hlam_pos hA0 hw hPF hstep0 hcoex hX hz0
    hang (Finset.mem_filter.mp hjJ).2, hdiag⟩

/-- Theorem 2.4 (`\label{th2.4}`, `AB` case): under `\eqref{ii.23}` and `\eqref{ii.25}`
(`A₁ = B₁ > 0`), for `n, m ≥ 1` with `2 < n * m` and `lam > 2 / A₁`, there exist at least
`Nat.totient (n * m)` distinct nontrivial diagonal `nT`-periodic coexistence states of minimal
period `nT`. -/
theorem theorem2_4_AB {n m : ℕ} (hn : 1 ≤ n) (hnm : 2 < n * m) {T lam A₁ : ℝ} {α β : ℝ → ℝ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ}
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpAB T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA0 : 0 < A₁) (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = A₁) (hlam : 2 / A₁ < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z ∧ (z 0).1 = (z 0).2 :=
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA0) hlam
  theorem2_4_aux (b := true) hn hmh.1 hnm hw hA0 hlam
    (fun p hp ↦ by
      simpa using volterraPoincareMap_eq_iterate_singleHumpMapAB hlam_pos.le hw hmh hA hB hp)
    fun p hp ↦ ⟨t3 ⟨0, hmh.1⟩, by
      simpa using (volterraFlow_multiHump_prefix_AB hlam_pos.le hw hmh hA hB 1 le_rfl hmh.1 hp)⟩

/-- Theorem 2.4 (`\label{th2.4}`, `BA` case): under `\eqref{ii.24}` and `\eqref{ii.25}`
(`A₁ = B₁ > 0`), for `n, m ≥ 1` with `2 < n * m` and `lam > 2 / A₁`, there exist at least
`Nat.totient (n * m)` distinct nontrivial diagonal `nT`-periodic coexistence states of minimal
period `nT`. -/
theorem theorem2_4_BA {n m : ℕ} (hn : 1 ≤ n) (hnm : 2 < n * m) {T lam A₁ : ℝ} {α β : ℝ → ℝ}
    {αᵢ βᵢ : Fin m → ℝ → ℝ} {t0 t1 t2 t3 : Fin m → ℝ}
    (hw : AdmissibleWeights T α β) (hmh : IsMultiHumpBA T α β m αᵢ βᵢ t0 t1 t2 t3)
    (hA0 : 0 < A₁) (hA : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = A₁)
    (hB : ∀ i : Fin m, ∫ s in 0..T, βᵢ i s = A₁) (hlam : 2 / A₁ < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z ∧ (z 0).1 = (z 0).2 :=
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA0) hlam
  theorem2_4_aux (b := false) hn hmh.1 hnm hw hA0 hlam
    (fun p hp ↦ by
      simpa using volterraPoincareMap_eq_iterate_singleHumpMapBA hlam_pos.le hw hmh hA hB hp)
    fun p hp ↦ ⟨t3 ⟨0, hmh.1⟩, by
      simpa using (volterraFlow_multiHump_prefix_BA hlam_pos.le hw hmh hA hB 1 le_rfl hmh.1 hp)⟩

/-! ### 4. Periodicity-Class Structure of Minimal Subharmonics (Proposition 2.3) -/

private lemma proposition2_3_iff_aux {b : Bool} {n h : ℕ} (hn : 2 < n) (hh1 : 1 ≤ h) (hhn : h < n)
    {T lam A₁ : ℝ} (hlam : 0 < lam) {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁) p)
    {z : ℝ → ℝ × ℝ} (hz : IsCoexistenceState ((n : ℝ) * T) lam α β z)
    (hz_min : HasMinimalPeriodMultiple n T z) (hz_diag : (z 0).1 = (z 0).2) :
    (z ((h : ℝ) * T)).1 = (z ((h : ℝ) * T)).2 ↔ Even n ∧ h = n / 2 := by
  set r := lam * A₁
  have hPF' : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = scaledHumpMap b r p :=
    fun p hp ↦ poincare_eq_iterate_scaledHumpMap (m := 1) (by simpa using hPF) hp
  have hflow_all (t : ℝ) : z t = volterraFlow lam α β 0 t (z 0) :=
    eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz.2 hz.1.2 0 t
  set X : ℝ := log (z 0).1
  have hz0_eq : z 0 = expCoord (X, X) := by
    ext; exacts [(exp_log (hz.2 0).1).symm, hz_diag ▸ (exp_log (hz.2 0).1).symm]
  have hzh : z ((h : ℝ) * T) = expCoord (logHalfStep b r (2 * h) (X, X)) := by
    rw [hflow_all ((h : ℝ) * T), ← volterraPoincareMap_iterate hlam.le hw h (hz.2 0),
      poincare_iterate_eq_of_eq_on_pos (mapsTo_scaledHumpMap b r) hPF' h (hz.2 0), hz0_eq]
    cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true]
    · exact (expCoord_logHalfStepBA r h (X, X)).symm
    · exact (expCoord_logHalfStepAB r h (X, X)).symm
  have h_eq : (z ((h : ℝ) * T)).1 = (z ((h : ℝ) * T)).2 ↔
      (volterraPoincareMap T lam α β)^[2 * h] (z 0) = z 0 := by
    rw [hzh, expCoord_apply, exp_eq_exp, ← logHalfStep_two_mul_eq_iff, ← expCoord_injective.eq_iff,
      ← hz0_eq, poincare_iterate_eq_of_eq_on_pos (mapsTo_scaledHumpMap b r) hPF' (2 * h) (hz.2 0),
      hz0_eq]
    cases b <;> simp only [scaledHumpMap, ↓reduceIte, Bool.false_eq_true, expCoord_logHalfStepBA,
      expCoord_logHalfStepAB]
  rw [h_eq]
  have hFn : (volterraPoincareMap T lam α β)^[n] (z 0) = z 0 := by
    rw [volterraPoincareMap_iterate hlam.le hw n (hz.2 0), ← hflow_all ((n : ℝ) * T)]
    simpa only [zero_add] using hz.1.1 0
  refine ⟨fun h2h ↦ ?_, fun ⟨⟨k, hk⟩, hh⟩ ↦ by rwa [show 2 * h = n by omega]⟩
  set g := Nat.gcd (2 * h) n
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right (2 * h) (by omega)
  have hg_le : g ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (2 * h) n)
  have hFg : (volterraPoincareMap T lam α β)^[g] (z 0) = z 0 :=
    (Function.IsPeriodicPt.gcd h2h hFn).eq
  have hgn : g = n := by
    by_contra hne
    have hper_g : IsCoexistenceState ((g : ℝ) * T) lam α β z := by
      rw [show z = fun t ↦ volterraFlow lam α β 0 t (z 0) from funext hflow_all]
      exact (isCoexistenceState_volterraFlow_iff_iterate_eq hlam.le hw hg_pos (hz.2 0)).mpr hFg
    exact hz_min.2.2.2 g hg_pos (lt_of_le_of_ne hg_le hne) hper_g.1.1
  have hdvd : n ∣ 2 * h := hgn ▸ Nat.gcd_dvd_left (2 * h) n
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : q = 1 := by nlinarith
  have h2hn : 2 * h = n := by rw [hq, hq1, mul_one]
  exact ⟨⟨h, by omega⟩, by omega⟩

/-- Proposition 2.3 (`\label{pr2.3}`, `\eqref{ii.32}`, `AB` case): for a minimal `nT`-periodic
diagonal coexistence state (`n > 2`, `k = ℓ = 1`, `AB`), `(z (h * T)).1 = (z (h * T)).2` holds for
`1 ≤ h < n` if and only if `n` is even and `h = n / 2`. -/
theorem proposition2_3_iff_AB {n h : ℕ} (hn : 2 < n) (hh1 : 1 ≤ h) (hhn : h < n)
    {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ} (hlam : 0 < lam) (hw : AdmissibleWeights T α β)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0)
    (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s) {z : ℝ → ℝ × ℝ}
    (hz : IsCoexistenceState ((n : ℝ) * T) lam α β z) (hz_min : HasMinimalPeriodMultiple n T z)
    (hz_diag : (z 0).1 = (z 0).2) :
    (z ((h : ℝ) * T)).1 = (z ((h : ℝ) * T)).2 ↔ Even n ∧ h = n / 2 :=
  proposition2_3_iff_aux (b := true) hn hh1 hhn hlam hw (fun _ hp ↦ by
    simpa [hAB] using volterraPoincareMap_eq_singleHumpMapAB hlam.le hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃
      hα hβ hp) hz hz_min hz_diag

/-- Proposition 2.3 (`\label{pr2.3}`, `\eqref{ii.32}`, `BA` case): for a minimal `nT`-periodic
diagonal coexistence state (`n > 2`, `k = ℓ = 1`, `BA`), `(z (h * T)).1 = (z (h * T)).2` holds for
`1 ≤ h < n` if and only if `n` is even and `h = n / 2`. -/
theorem proposition2_3_iff_BA {n h : ℕ} (hn : 2 < n) (hh1 : 1 ≤ h) (hhn : h < n)
    {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ} (hlam : 0 < lam) (hw : AdmissibleWeights T α β)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0)
    (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s) {z : ℝ → ℝ × ℝ}
    (hz : IsCoexistenceState ((n : ℝ) * T) lam α β z) (hz_min : HasMinimalPeriodMultiple n T z)
    (hz_diag : (z 0).1 = (z 0).2) :
    (z ((h : ℝ) * T)).1 = (z ((h : ℝ) * T)).2 ↔ Even n ∧ h = n / 2 :=
  proposition2_3_iff_aux (b := false) hn hh1 hhn hlam hw (fun _ hp ↦ by
    simpa [hAB] using volterraPoincareMap_eq_singleHumpMapBA hlam.le hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃
      hβ hα hp) hz hz_min hz_diag

private lemma singleHumpAB_to_multiHump {T t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0) :
    IsMultiHumpAB T α β 1 (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ t₀) (fun _ ↦ t₁) (fun _ ↦ t₂)
      (fun _ ↦ t₃) :=
  ⟨le_rfl, fun _ ↦ ⟨hw.2.1.continuousOn, hw.2.2.1.continuousOn⟩,
    fun _ t _ ↦ hw.2.2.2.2.2 t, fun _ _ ↦ ⟨by simp, by simp⟩,
    fun _ ↦ ⟨ht₀, ht₀₁, ht₁₂, ht₂₃, ht₃⟩, fun i hi ↦ absurd i.isLt (by omega),
    fun _ ↦ hα, fun _ ↦ hβ⟩

private lemma singleHumpBA_to_multiHump {T t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) :
    IsMultiHumpBA T α β 1 (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ t₀) (fun _ ↦ t₁) (fun _ ↦ t₂)
      (fun _ ↦ t₃) :=
  ⟨le_rfl, fun _ ↦ ⟨hw.2.1.continuousOn, hw.2.2.1.continuousOn⟩,
    fun _ t _ ↦ hw.2.2.2.2.2 t, fun _ _ ↦ ⟨by simp, by simp⟩,
    fun _ ↦ ⟨ht₀, ht₀₁, ht₁₂, ht₂₃, ht₃⟩, fun i hi ↦ absurd i.isLt (by omega),
    fun _ ↦ hβ, fun _ ↦ hα⟩

private lemma exists_pairwise_not_rel_half_card {α : Type*}
    (R : α → α → Prop) (σ : α → α) (A : Finset α)
    (hR_symm : ∀ x ∈ A, ∀ y ∈ A, R x y → R y x)
    (hR_le2 : ∀ x ∈ A, ∀ y ∈ A, R x y → y = x ∨ y = σ x) :
    ∃ B ⊆ A, (B : Set α).Pairwise (fun x y ↦ ¬ R x y) ∧ A.card ≤ 2 * B.card := by
  classical
  have aux : ∀ k : ℕ, ∀ A : Finset α, A.card ≤ k →
      (∀ x ∈ A, ∀ y ∈ A, R x y → R y x) →
      (∀ x ∈ A, ∀ y ∈ A, R x y → y = x ∨ y = σ x) →
      ∃ B ⊆ A, (B : Set α).Pairwise (fun x y ↦ ¬ R x y) ∧ A.card ≤ 2 * B.card := by
    intro k; induction k with
    | zero =>
      intro A hk _ _
      have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨∅, hA ▸ Finset.Subset.refl _, by simp, by simp [hA]⟩
    | succ k ih =>
      intro A hk hsymm hle2
      rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
      · let A' := (A.erase x).erase (σ x)
        have hA'sub : A' ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hA'lt : A'.card < A.card :=
          lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _))
            (Finset.card_erase_lt_of_mem hx)
        have hA'card : A.card ≤ A'.card + 2 := by
          have h1 : (A.erase x).card ≤ A'.card + 1 := by
            by_cases hs : σ x ∈ A.erase x
            · rw [show A' = (A.erase x).erase (σ x) from rfl, Finset.card_erase_of_mem hs]
              have := Finset.card_pos.mpr ⟨σ x, hs⟩; omega
            · rw [show A' = (A.erase x).erase (σ x) from rfl, Finset.erase_eq_self.mpr hs]; omega
          rw [Finset.card_erase_of_mem hx] at h1; omega
        obtain ⟨B', hB'sub, hB'pw, hB'card⟩ := ih A' (by omega)
          (fun a ha b hb ↦ hsymm a (hA'sub ha) b (hA'sub hb))
          (fun a ha b hb ↦ hle2 a (hA'sub ha) b (hA'sub hb))
        have hxB' : x ∉ B' := fun h ↦ Finset.notMem_erase x A (Finset.mem_of_mem_erase (hB'sub h))
        refine ⟨insert x B', Finset.insert_subset_iff.mpr ⟨hx, hB'sub.trans hA'sub⟩, ?_, ?_⟩
        · rw [Finset.coe_insert, Set.pairwise_insert]
          refine ⟨hB'pw, fun y hy hne ↦ ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩⟩
          · have hyA' := hB'sub hy
            rcases hle2 x hx y (hA'sub hyA') hxy with h | h
            exacts [hne h.symm, Finset.notMem_erase (σ x) _ (h ▸ hyA')]
          · have hyA' := hB'sub hy
            rcases hle2 x hx y (hA'sub hyA') (hsymm y (hA'sub hyA') x hx hyx) with h | h
            exacts [hne h.symm, Finset.notMem_erase (σ x) _ (h ▸ hyA')]
        · rw [Finset.card_insert_of_notMem hxB']; omega
  exact aux A.card A le_rfl hR_symm hR_le2

private lemma proposition2_3_odd_aux {b : Bool} {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {T lam A₁ : ℝ} {α β : ℝ → ℝ} (hlam : 0 < lam) (hw : AdmissibleWeights T α β)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁) p)
    (h24 : ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z ∧ (z 0).1 = (z 0).2) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n ∧
      (∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z) ∧
      (S : Set (ℝ → ℝ × ℝ)).Pairwise (fun z₁ z₂ ↦ ¬ SamePeriodicityClass n T z₁ z₂) := by
  obtain ⟨S, hSc, hSm⟩ := h24
  refine ⟨S, hSc, fun z hz ↦ ⟨(hSm z hz).1, (hSm z hz).2.1⟩, fun z₁ hz₁ z₂ hz₂ hne ⟨j, hj⟩ ↦ ?_⟩
  have hm₁ := hSm z₁ hz₁; have hm₂ := hSm z₂ hz₂
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · exact hne (hj ▸ funext fun t ↦ by simp [hj0])
  · have hdiag : (z₁ ((j.1 : ℝ) * T)).1 = (z₁ ((j.1 : ℝ) * T)).2 := by
      have h0 := congrFun hj 0; simp only [timeShift_apply, zero_add] at h0
      rw [← h0]; exact hm₂.2.2
    exact Nat.not_even_iff_odd.mpr hodd ((proposition2_3_iff_aux (by omega) hjpos j.isLt
      hlam hw hPF hm₁.1.1 hm₁.2.1 hm₁.2.2).mp hdiag).1

private lemma proposition2_3_even_aux {b : Bool} {n : ℕ} (hn : 2 < n) (heven : Even n)
    {T lam A₁ : ℝ} {α β : ℝ → ℝ} (hlam : 0 < lam) (hw : AdmissibleWeights T α β)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      (if b then singleHumpMapAB lam A₁ A₁ else singleHumpMapBA lam A₁ A₁) p)
    (h24 : ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z ∧ (z 0).1 = (z 0).2) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n / 2 ∧
      (∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z) ∧
      (S : Set (ℝ → ℝ × ℝ)).Pairwise (fun z₁ z₂ ↦ ¬ SamePeriodicityClass n T z₁ z₂) := by
  classical
  obtain ⟨S_all, hSc, hSm⟩ := h24
  obtain ⟨m, hm⟩ := heven
  obtain ⟨B, hBsub, hBpw, hBcard⟩ := exists_pairwise_not_rel_half_card
    (SamePeriodicityClass n T) (timeShift ((m : ℝ) * T)) S_all
    (fun z₁ hz₁ z₂ _ ↦ SamePeriodicityClass.symm (hSm z₁ hz₁).1.1.1.1)
    fun z₁ hz₁ z₂ hz₂ ⟨j, hj⟩ ↦ by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · exact Or.inl (hj ▸ funext fun t ↦ by simp [hj0])
      · have hdiag : (z₁ ((j.1 : ℝ) * T)).1 = (z₁ ((j.1 : ℝ) * T)).2 := by
          have h0 := congrFun hj 0; simp only [timeShift_apply, zero_add] at h0
          rw [← h0]; exact (hSm z₂ hz₂).2.2
        have hev := (proposition2_3_iff_aux hn hjpos j.isLt hlam hw hPF
          (hSm z₁ hz₁).1.1 (hSm z₁ hz₁).2.1 (hSm z₁ hz₁).2.2).mp hdiag
        exact Or.inr (hj ▸ by rw [hev.2, show n / 2 = m by omega])
  have hle_half : Nat.totient n / 2 ≤ B.card := by
    obtain ⟨k, hk⟩ := Nat.totient_even hn; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle_half
  exact ⟨S, hScard, fun z hz ↦ ⟨(hSm z (hBsub (hSsub hz))).1, (hSm z (hBsub (hSsub hz))).2.1⟩,
    hBpw.mono (Finset.coe_subset.mpr hSsub)⟩

/-- Proposition 2.3 (`\label{pr2.3}`, item 1, `AB` case): for `k = ℓ = 1`, odd `n ≥ 3`,
`A₁ = B₁ > 0`, and `lam > 2 / A₁`, the `Nat.totient n` diagonal minimal `nT`-periodic
coexistence states from Theorem 2.4 lie in pairwise distinct periodicity classes. -/
theorem proposition2_3_odd_AB {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {T lam t₀ t₁ t₂ t₃ : ℝ}
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s) (hlam : 2 / ∫ s in 0..T, α s < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n ∧
      (∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z) ∧
      (S : Set (ℝ → ℝ × ℝ)).Pairwise (fun z₁ z₂ ↦ ¬ SamePeriodicityClass n T z₁ z₂) :=
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA) hlam
  proposition2_3_odd_aux (b := true) hn hodd hlam_pos hw
    (fun _ hp ↦ by
      simpa [hAB] using volterraPoincareMap_eq_singleHumpMapAB hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃
        ht₃ hα hβ hp)
    (by
      simpa using theorem2_4_AB (n := n) (m := 1) (by omega) (by omega) hw
        (singleHumpAB_to_multiHump hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hα hβ) hA (fun _ ↦ rfl)
        (fun _ ↦ hAB.symm) hlam)

/-- Proposition 2.3 (`\label{pr2.3}`, item 1, `BA` case): for `k = ℓ = 1`, odd `n ≥ 3`,
`A₁ = B₁ > 0`, and `lam > 2 / A₁`, the `Nat.totient n` diagonal minimal `nT`-periodic
coexistence states from Theorem 2.4 lie in pairwise distinct periodicity classes. -/
theorem proposition2_3_odd_BA {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {T lam t₀ t₁ t₂ t₃ : ℝ}
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s) (hlam : 2 / ∫ s in 0..T, α s < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n ∧
      (∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z) ∧
      (S : Set (ℝ → ℝ × ℝ)).Pairwise (fun z₁ z₂ ↦ ¬ SamePeriodicityClass n T z₁ z₂) :=
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA) hlam
  proposition2_3_odd_aux (b := false) hn hodd hlam_pos hw
    (fun _ hp ↦ by
      simpa [hAB] using volterraPoincareMap_eq_singleHumpMapBA hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃
        ht₃ hβ hα hp)
    (by
      simpa using theorem2_4_BA (n := n) (m := 1) (by omega) (by omega) hw
        (singleHumpBA_to_multiHump hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hβ hα) hA (fun _ ↦ rfl)
        (fun _ ↦ hAB.symm) hlam)

/-- Proposition 2.3 (`\label{pr2.3}`, item 2, `AB` case): for `k = ℓ = 1`, even `n > 2`,
`A₁ = B₁ > 0`, and `lam > 2 / A₁`, at least `Nat.totient n / 2` minimal `nT`-periodic
coexistence states lie in pairwise distinct periodicity classes. -/
theorem proposition2_3_even_AB {n : ℕ} (hn : 2 < n) (heven : Even n) {T lam t₀ t₁ t₂ t₃ : ℝ}
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s) (hlam : 2 / ∫ s in 0..T, α s < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n / 2 ∧
      (∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z) ∧
      (S : Set (ℝ → ℝ × ℝ)).Pairwise (fun z₁ z₂ ↦ ¬ SamePeriodicityClass n T z₁ z₂) :=
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA) hlam
  proposition2_3_even_aux (b := true) hn heven hlam_pos hw
    (fun _ hp ↦ by
      simpa [hAB] using volterraPoincareMap_eq_singleHumpMapAB hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃
        ht₃ hα hβ hp)
    (by
      simpa using theorem2_4_AB (n := n) (m := 1) (by omega) (by omega) hw
        (singleHumpAB_to_multiHump hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hα hβ) hA (fun _ ↦ rfl)
        (fun _ ↦ hAB.symm) hlam)

/-- Proposition 2.3 (`\label{pr2.3}`, item 2, `BA` case): for `k = ℓ = 1`, even `n > 2`,
`A₁ = B₁ > 0`, and `lam > 2 / A₁`, at least `Nat.totient n / 2` minimal `nT`-periodic
coexistence states lie in pairwise distinct periodicity classes. -/
theorem proposition2_3_even_BA {n : ℕ} (hn : 2 < n) (heven : Even n) {T lam t₀ t₁ t₂ t₃ : ℝ}
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s) (hlam : 2 / ∫ s in 0..T, α s < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient n / 2 ∧
      (∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z) ∧
      (S : Set (ℝ → ℝ × ℝ)).Pairwise (fun z₁ z₂ ↦ ¬ SamePeriodicityClass n T z₁ z₂) :=
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA) hlam
  proposition2_3_even_aux (b := false) hn heven hlam_pos hw
    (fun _ hp ↦ by
      simpa [hAB] using volterraPoincareMap_eq_singleHumpMapBA hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃
        ht₃ hβ hα hp)
    (by
      simpa using theorem2_4_BA (n := n) (m := 1) (by omega) (by omega) hw
        (singleHumpBA_to_multiHump hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hβ hα) hA (fun _ ↦ rfl)
        (fun _ ↦ hAB.symm) hlam)

end Papers.arxiv_2212_11280
