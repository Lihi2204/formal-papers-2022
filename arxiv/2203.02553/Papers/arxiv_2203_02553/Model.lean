module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Lenzen, Julian Loss, "Optimal
   Clock Synchronization with Signatures", arXiv:2203.02553, https://arxiv.org/abs/2203.02553.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Core Network, Hardware Clock, PKI, and Pulse Synchronization Model

This module formalizes the foundational objects of Section 1 and Section 2 of
Lenzen and Loss, *Optimal Clock Synchronization with Signatures* (`arXiv:2203.02553`):

- Hardware clocks with bounded drift rate in `[1, ϑ]`, together with strict monotonicity,
  continuity, and inverse clock readings (`HardwareClock`).
- Honest-node spread `‖p‖ = max_{v ∈ H} p_v - min_{v ∈ H} p_v` (`spread`).
- Public-key signature schemes (`SignatureScheme`) with perfect correctness.
- The Pulse Synchronization specification (`IsPulseSyncSchedule`), corresponding to
  Definition (Pulse Synchronization) (`main.tex:188-196`).
- Resilience thresholds `halfFaultBound n = ⌈n / 2⌉ - 1` and `thirdFaultBound n = ⌈n / 3⌉`.
-/

public section

namespace Papers.arxiv_2203_02553

/-! ### Resilience thresholds -/

/-- Optimal signature-based resilience threshold `⌈n / 2⌉ - 1` (`(n - 1) / 2` for `n ≥ 1`). -/
@[expose] def halfFaultBound (n : ℕ) : ℕ :=
  (n + 1) / 2 - 1

/-- Signature-free resilience threshold `⌈n / 3⌉`. -/
@[expose] def thirdFaultBound (n : ℕ) : ℕ :=
  (n + 2) / 3

/-- For `n ≥ 1`, `2 * halfFaultBound n < n`. -/
theorem two_mul_halfFaultBound_lt {n : ℕ} (hn : 0 < n) : 2 * halfFaultBound n < n := by
  unfold halfFaultBound
  omega

/-- For `n ≥ 1`, `halfFaultBound n < n`. -/
theorem halfFaultBound_lt {n : ℕ} (hn : 0 < n) : halfFaultBound n < n := by
  unfold halfFaultBound
  omega

/-- For `n = 3`, `thirdFaultBound 3 = 1`. -/
@[simp] theorem thirdFaultBound_three : thirdFaultBound 3 = 1 := rfl

/-- For `n = 6`, `thirdFaultBound 6 = 2`. -/
@[simp] theorem thirdFaultBound_six : thirdFaultBound 6 = 2 := rfl

/-- For `n = 3`, `halfFaultBound 3 = 1`. -/
@[simp] theorem halfFaultBound_three : halfFaultBound 3 = 1 := rfl

/-- For `n = 5`, `halfFaultBound 5 = 2`. -/
@[simp] theorem halfFaultBound_five : halfFaultBound 5 = 2 := rfl

/-- Every index `k < n` has `k / 3 < thirdFaultBound n`. -/
theorem div_three_lt_thirdFaultBound {k n : ℕ} (h : k < n) : k / 3 < thirdFaultBound n := by
  unfold thirdFaultBound
  omega

/-! ### Honest-node extrema and spread -/

section Spread

variable {P : Type*}

/-- Minimum value attained on a nonempty finite set `H` of honest nodes. -/
def honestMin (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) : ℝ :=
  H.inf' hH f

/-- Maximum value attained on a nonempty finite set `H` of honest nodes. -/
def honestMax (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) : ℝ :=
  H.sup' hH f

/-- The spread `‖f‖ = max_{v ∈ H} f v - min_{v ∈ H} f v` on a nonempty honest set `H`. -/
def spread (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) : ℝ :=
  honestMax H hH f - honestMin H hH f

/-- Express `spread` as `honestMax - honestMin`. -/
theorem spread_eq (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) :
    spread H hH f = honestMax H hH f - honestMin H hH f := by rfl

/-- `honestMin` is at most every value on `H`. -/
theorem honestMin_le (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) {v : P} (hv : v ∈ H) :
    honestMin H hH f ≤ f v :=
  Finset.inf'_le f hv

/-- Every value on `H` is at most `honestMax`. -/
theorem le_honestMax (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) {v : P} (hv : v ∈ H) :
    f v ≤ honestMax H hH f :=
  Finset.le_sup' f hv

/-- `honestMin` is attained at some node in `H`. -/
theorem exists_eq_honestMin (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) :
    ∃ v ∈ H, f v = honestMin H hH f := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf' hH f
  exact ⟨v, hv, heq.symm⟩

/-- `honestMax` is attained at some node in `H`. -/
theorem exists_eq_honestMax (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) :
    ∃ v ∈ H, f v = honestMax H hH f := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup' hH f
  exact ⟨v, hv, heq.symm⟩

/-- Lower bound on `honestMin` from a uniform lower bound on `H`. -/
theorem le_honestMin {H : Finset P} {hH : H.Nonempty} {f : P → ℝ} {a : ℝ}
    (ha : ∀ v ∈ H, a ≤ f v) : a ≤ honestMin H hH f :=
  (Finset.le_inf'_iff hH f).mpr ha

/-- Upper bound on `honestMax` from a uniform upper bound on `H`. -/
theorem honestMax_le {H : Finset P} {hH : H.Nonempty} {f : P → ℝ} {b : ℝ}
    (hb : ∀ v ∈ H, f v ≤ b) : honestMax H hH f ≤ b :=
  (Finset.sup'_le_iff hH f).mpr hb

/-- `honestMin ≤ honestMax` on any nonempty `H`. -/
theorem honestMin_le_honestMax (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) :
    honestMin H hH f ≤ honestMax H hH f := by
  obtain ⟨v, hv⟩ := hH
  exact (honestMin_le H ⟨v, hv⟩ f hv).trans (le_honestMax H ⟨v, hv⟩ f hv)

/-- `spread` is always nonnegative. -/
theorem spread_nonneg (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) :
    0 ≤ spread H hH f :=
  sub_nonneg.mpr (honestMin_le_honestMax H hH f)

/-- Any difference `f v - f w` for `v, w ∈ H` is bounded above by `spread`. -/
theorem sub_le_spread (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) {v w : P}
    (hv : v ∈ H) (hw : w ∈ H) : f v - f w ≤ spread H hH f := by
  unfold spread
  linarith [le_honestMax H hH f hv, honestMin_le H hH f hw]

/-- Any absolute difference `|f v - f w|` for `v, w ∈ H` is bounded above by `spread`. -/
theorem abs_sub_le_spread (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) {v w : P}
    (hv : v ∈ H) (hw : w ∈ H) : |f v - f w| ≤ spread H hH f :=
  abs_sub_le_iff.mpr ⟨sub_le_spread H hH f hv hw, sub_le_spread H hH f hw hv⟩

/-- Characterization of `spread H hH f ≤ S` as pairwise difference bounds on `H`. -/
theorem spread_le_iff (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) (S : ℝ) :
    spread H hH f ≤ S ↔ ∀ v ∈ H, ∀ w ∈ H, f v - f w ≤ S := by
  constructor
  · intro hS v hv w hw
    exact (sub_le_spread H hH f hv hw).trans hS
  · intro h
    obtain ⟨v, hv, hv_eq⟩ := exists_eq_honestMax H hH f
    obtain ⟨w, hw, hw_eq⟩ := exists_eq_honestMin H hH f
    unfold spread
    rw [← hv_eq, ← hw_eq]
    exact h v hv w hw

/-- Every value `f v` for `v ∈ H` lies in `[honestMin, honestMax]`. -/
theorem mem_Icc_honestMin_honestMax (H : Finset P) (hH : H.Nonempty) (f : P → ℝ)
    {v : P} (hv : v ∈ H) : f v ∈ Set.Icc (honestMin H hH f) (honestMax H hH f) :=
  ⟨honestMin_le H hH f hv, le_honestMax H hH f hv⟩

/-- If all values on `H` lie in `[a, b]`, then `spread H hH f ≤ b - a`. -/
theorem spread_le_of_mem_Icc {H : Finset P} {hH : H.Nonempty} {f : P → ℝ} {a b : ℝ}
    (hf : ∀ v ∈ H, f v ∈ Set.Icc a b) : spread H hH f ≤ b - a := by
  rw [spread_le_iff]
  intro v hv w hw
  linarith [(hf v hv).2, (hf w hw).1]

/-- Adding a constant preserves `spread`. -/
theorem spread_add_const (H : Finset P) (hH : H.Nonempty) (f : P → ℝ) (c : ℝ) :
    spread H hH (fun v ↦ f v + c) = spread H hH f := by
  apply le_antisymm
  · rw [spread_le_iff]
    intro v hv w hw
    linarith [sub_le_spread H hH f hv hw]
  · rw [spread_le_iff]
    intro v hv w hw
    have h := sub_le_spread H hH (fun x ↦ f x + c) hv hw
    linarith

end Spread

/-! ### Hardware clocks with drift rate in `[1, ϑ]` -/

/-- A hardware clock `H : ℝ → ℝ` with rate bounded in `[1, ϑ]` on `ℝ≥0` (`main.tex:225-228`). -/
@[ext]
structure HardwareClock (ϑ : ℝ) where
  /-- Local clock reading at real time `t`. -/
  toFun : ℝ → ℝ
  /-- Local clock values are nonnegative on nonnegative real times. -/
  nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ toFun t
  /-- Minimum clock rate `1`: `t' - t ≤ H(t') - H(t)` for `0 ≤ t ≤ t'`. -/
  rate_lower : ∀ ⦃t t' : ℝ⦄, 0 ≤ t → t ≤ t' → t' - t ≤ toFun t' - toFun t
  /-- Maximum clock rate `ϑ`: `H(t') - H(t) ≤ ϑ * (t' - t)` for `0 ≤ t ≤ t'`. -/
  rate_upper : ∀ ⦃t t' : ℝ⦄, 0 ≤ t → t ≤ t' → toFun t' - toFun t ≤ ϑ * (t' - t)

instance (ϑ : ℝ) : FunLike (HardwareClock ϑ) ℝ ℝ where
  coe := HardwareClock.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace HardwareClock

variable {ϑ : ℝ}

/-- Coercion to function equals `toFun`. -/
@[simp] theorem coe_toFun (H : HardwareClock ϑ) (t : ℝ) : H.toFun t = H t := rfl

/-- Minimum clock rate `1` in coerced form. -/
theorem rate_lower' (H : HardwareClock ϑ) {t t' : ℝ} (ht : 0 ≤ t) (hle : t ≤ t') :
    t' - t ≤ H t' - H t :=
  H.rate_lower ht hle

/-- Maximum clock rate `ϑ` in coerced form. -/
theorem rate_upper' (H : HardwareClock ϑ) {t t' : ℝ} (ht : 0 ≤ t) (hle : t ≤ t') :
    H t' - H t ≤ ϑ * (t' - t) :=
  H.rate_upper ht hle

/-- Strict monotonicity of a hardware clock on `[0, ∞)`. -/
theorem strictMonoOn_Ici (H : HardwareClock ϑ) : StrictMonoOn H (Set.Ici 0) := by
  intro t ht t' _ hlt
  have h := H.rate_lower' ht (le_of_lt hlt)
  linarith

/-- Monotonicity of a hardware clock on `[0, ∞)`. -/
theorem monotoneOn_Ici (H : HardwareClock ϑ) : MonotoneOn H (Set.Ici 0) :=
  H.strictMonoOn_Ici.monotoneOn

/-- Injectivity of a hardware clock on `[0, ∞)`. -/
theorem injOn_Ici (H : HardwareClock ϑ) : Set.InjOn H (Set.Ici 0) :=
  H.strictMonoOn_Ici.injOn

/-- Order reflection on `[0, ∞)`: `H t ≤ H t' → t ≤ t'`. -/
theorem le_of_apply_le (H : HardwareClock ϑ) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : H t ≤ H t') : t ≤ t' := by
  by_contra hlt
  push Not at hlt
  exact absurd (H.strictMonoOn_Ici ht' ht hlt) (not_lt.mpr h)

/-- Strict order reflection on `[0, ∞)`: `H t < H t' → t < t'`. -/
theorem lt_of_apply_lt (H : HardwareClock ϑ) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : H t < H t') : t < t' := by
  by_contra hle
  push Not at hle
  exact absurd (H.monotoneOn_Ici ht' ht hle) (not_le.mpr h)

/-- Lipschitz bound `|H t' - H t| ≤ ϑ * |t' - t|` on `[0, ∞)`. -/
theorem abs_sub_le (H : HardwareClock ϑ) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |H t' - H t| ≤ ϑ * |t' - t| := by
  rcases le_total t t' with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (H.monotoneOn_Ici ht ht' hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact H.rate_upper' ht hle
  · rw [abs_sub_comm, abs_sub_comm t' t,
      abs_of_nonneg (sub_nonneg.mpr (H.monotoneOn_Ici ht' ht hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact H.rate_upper' ht' hle

/-- Continuity of a hardware clock on `[0, ∞)` when `0 < ϑ`. -/
private theorem continuousOn_Ici (H : HardwareClock ϑ) (hϑ : 0 < ϑ) :
    ContinuousOn H (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / ϑ, div_pos hε hϑ, ?_⟩
  intro y hy hxy
  rw [Real.dist_eq] at hxy ⊢
  calc |H y - H x| ≤ ϑ * |y - x| := H.abs_sub_le hx hy
    _ < ϑ * (ε / ϑ) := by nlinarith
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hϑ)

/-- Every local time `h ≥ H 0` is attained at a unique real time `t ≥ 0`. -/
theorem existsUnique_time (H : HardwareClock ϑ) (hϑ : 0 < ϑ) {h : ℝ} (hh : H 0 ≤ h) :
    ∃! t : ℝ, 0 ≤ t ∧ H t = h := by
  have hb : 0 ≤ h - H 0 := sub_nonneg.mpr hh
  have hcont : ContinuousOn H (Set.Icc 0 (h - H 0)) :=
    (H.continuousOn_Ici hϑ).mono (fun x hx ↦ hx.1)
  have hupper : h ≤ H (h - H 0) := by
    have := H.rate_lower' (le_refl 0) hb
    linarith
  have hmem : h ∈ Set.Icc (H 0) (H (h - H 0)) := ⟨hh, hupper⟩
  obtain ⟨t, ht, hHt⟩ := intermediate_value_Icc hb hcont hmem
  refine ⟨t, ⟨ht.1, hHt⟩, ?_⟩
  intro t' ⟨ht', hHt'⟩
  exact H.injOn_Ici ht' ht.1 (hHt'.trans hHt.symm)

/-- The inverse hardware clock `H⁻¹(h)` returning the unique real time `t ≥ 0` with `H t = h`
when `H 0 ≤ h` (and `0` otherwise). -/
noncomputable def inv (H : HardwareClock ϑ) (h : ℝ) : ℝ := by
  classical
  exact if hex : ∃ t : ℝ, 0 ≤ t ∧ H t = h then Classical.choose hex else 0

/-- `H.inv h` is always nonnegative. -/
theorem inv_nonneg (H : HardwareClock ϑ) (h : ℝ) : 0 ≤ H.inv h := by
  classical
  unfold inv
  split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · exact le_refl 0

/-- For `h ≥ H 0` and `0 < ϑ`, `H (H.inv h) = h`. -/
theorem apply_inv (H : HardwareClock ϑ) (hϑ : 0 < ϑ) {h : ℝ} (hh : H 0 ≤ h) :
    H (H.inv h) = h := by
  classical
  obtain ⟨t, ht, _⟩ := H.existsUnique_time hϑ hh
  have hex : ∃ t : ℝ, 0 ≤ t ∧ H t = h := ⟨t, ht⟩
  simp only [inv, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

/-- For `t ≥ 0`, `H.inv (H t) = t`. -/
theorem inv_apply (H : HardwareClock ϑ) {t : ℝ} (ht : 0 ≤ t) :
    H.inv (H t) = t := by
  classical
  have hex : ∃ s : ℝ, 0 ≤ s ∧ H s = H t := ⟨t, ht, rfl⟩
  simp only [inv, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  exact H.injOn_Ici hspec.1 ht hspec.2

/-- Lower bound on elapsed real time from elapsed local time:
`(h₂ - h₁) / ϑ ≤ H⁻¹(h₂) - H⁻¹(h₁)`. -/
theorem div_le_inv_sub (H : HardwareClock ϑ) (hϑ : 0 < ϑ) {h₁ h₂ : ℝ}
    (hh₁ : H 0 ≤ h₁) (hle : h₁ ≤ h₂) :
    (h₂ - h₁) / ϑ ≤ H.inv h₂ - H.inv h₁ := by
  have ht₁ : 0 ≤ H.inv h₁ := H.inv_nonneg h₁
  have ht₂ : 0 ≤ H.inv h₂ := H.inv_nonneg h₂
  have h1 : H (H.inv h₁) = h₁ := H.apply_inv hϑ hh₁
  have h2 : H (H.inv h₂) = h₂ := H.apply_inv hϑ (hh₁.trans hle)
  have ht_le : H.inv h₁ ≤ H.inv h₂ := H.le_of_apply_le ht₁ ht₂ (by rw [h1, h2]; exact hle)
  have hup := H.rate_upper' ht₁ ht_le
  rw [h1, h2] at hup
  rw [div_le_iff₀ hϑ]
  linarith

/-- Upper bound on elapsed real time from elapsed local time:
`H⁻¹(h₂) - H⁻¹(h₁) ≤ h₂ - h₁`. -/
theorem inv_sub_le (H : HardwareClock ϑ) (hϑ : 0 < ϑ) {h₁ h₂ : ℝ}
    (hh₁ : H 0 ≤ h₁) (hle : h₁ ≤ h₂) :
    H.inv h₂ - H.inv h₁ ≤ h₂ - h₁ := by
  have ht₁ : 0 ≤ H.inv h₁ := H.inv_nonneg h₁
  have ht₂ : 0 ≤ H.inv h₂ := H.inv_nonneg h₂
  have h1 : H (H.inv h₁) = h₁ := H.apply_inv hϑ hh₁
  have h2 : H (H.inv h₂) = h₂ := H.apply_inv hϑ (hh₁.trans hle)
  have ht_le : H.inv h₁ ≤ H.inv h₂ := H.le_of_apply_le ht₁ ht₂ (by rw [h1, h2]; exact hle)
  have hlo := H.rate_lower' ht₁ ht_le
  rw [h1, h2] at hlo
  exact hlo

/-- The identity hardware clock `H(t) = t` running at rate `1`. -/
def identity {ϑ : ℝ} (hϑ : 1 ≤ ϑ) : HardwareClock ϑ where
  toFun := id
  nonneg _ ht := ht
  rate_lower _ _ _ _ := le_refl _
  rate_upper _ _ _ hle := by
    simp only [id_eq]
    nlinarith

/-- Evaluation of the identity hardware clock. -/
@[simp] theorem identity_apply {ϑ : ℝ} (hϑ : 1 ≤ ϑ) (t : ℝ) :
    identity hϑ t = t := by rfl

/-- A linear hardware clock `H(t) = c + r * t` with offset `c ≥ 0` and rate `r ∈ [1, ϑ]`. -/
def linear {ϑ : ℝ} (c r : ℝ) (hc : 0 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ ϑ) : HardwareClock ϑ where
  toFun t := c + r * t
  nonneg t ht := by nlinarith
  rate_lower _ _ _ hle := by nlinarith
  rate_upper _ _ _ hle := by nlinarith

/-- Evaluation of a linear hardware clock. -/
@[simp] theorem linear_apply {ϑ : ℝ} (c r : ℝ) (hc : 0 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ ϑ)
    (t : ℝ) : linear c r hc hr1 hr2 t = c + r * t := by rfl

/-- The piecewise drift-then-rate-1 clock `H(t) = min (ϑ * t) (t + cap)` used in Section 4
(`main.tex:491`, with `cap = 2 * uTilde / 3`). -/
def driftCap {ϑ : ℝ} (cap : ℝ) (hϑ : 1 ≤ ϑ) (hcap : 0 ≤ cap) : HardwareClock ϑ where
  toFun t := min (ϑ * t) (t + cap)
  nonneg t ht := le_min (by nlinarith) (by linarith)
  rate_lower t t' _ hle := by
    rcases le_total (ϑ * t') (t' + cap) with h1 | h1 <;>
      rcases le_total (ϑ * t) (t + cap) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; nlinarith
    · rw [min_eq_left h1, min_eq_right h2]; nlinarith
    · rw [min_eq_right h1, min_eq_left h2]; nlinarith
    · rw [min_eq_right h1, min_eq_right h2]; linarith
  rate_upper t t' _ hle := by
    rcases le_total (ϑ * t') (t' + cap) with h1 | h1 <;>
      rcases le_total (ϑ * t) (t + cap) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; nlinarith
    · rw [min_eq_left h1, min_eq_right h2]; nlinarith
    · rw [min_eq_right h1, min_eq_left h2]; nlinarith
    · rw [min_eq_right h1, min_eq_right h2]; nlinarith

/-- Evaluation of `driftCap`. -/
@[simp] theorem driftCap_apply {ϑ : ℝ} (cap : ℝ) (hϑ : 1 ≤ ϑ) (hcap : 0 ≤ cap) (t : ℝ) :
    driftCap cap hϑ hcap t = min (ϑ * t) (t + cap) := by rfl

/-- `driftCap` equals `ϑ * t` for `t ≤ cap / (ϑ - 1)`. -/
theorem driftCap_eq_mul_of_le {ϑ : ℝ} (cap : ℝ) (hϑ : 1 < ϑ) (hcap : 0 ≤ cap)
    {t : ℝ} (ht : t ≤ cap / (ϑ - 1)) :
    driftCap cap (le_of_lt hϑ) hcap t = ϑ * t := by
  rw [driftCap_apply, min_eq_left_iff]
  have h1 : t * (ϑ - 1) ≤ cap := (le_div_iff₀ (sub_pos.mpr hϑ)).mp ht
  linarith

/-- `driftCap` equals `t + cap` for `t ≥ cap / (ϑ - 1)`. -/
theorem driftCap_eq_add_of_ge {ϑ : ℝ} (cap : ℝ) (hϑ : 1 < ϑ) (hcap : 0 ≤ cap)
    {t : ℝ} (ht : cap / (ϑ - 1) ≤ t) :
    driftCap cap (le_of_lt hϑ) hcap t = t + cap := by
  rw [driftCap_apply, min_eq_right_iff]
  have h1 : cap ≤ t * (ϑ - 1) := (div_le_iff₀ (sub_pos.mpr hϑ)).mp ht
  linarith

/-- For all `t ≥ 0`, `t ≤ driftCap cap t ≤ t + cap`. -/
theorem driftCap_bounds {ϑ : ℝ} (cap : ℝ) (hϑ : 1 ≤ ϑ) (hcap : 0 ≤ cap)
    {t : ℝ} (ht : 0 ≤ t) :
    t ≤ driftCap cap hϑ hcap t ∧ driftCap cap hϑ hcap t ≤ t + cap := by
  rw [driftCap_apply]
  exact ⟨le_min (by nlinarith) (by linarith), min_le_right _ _⟩

end HardwareClock

/-! ### Public-Key Infrastructure (PKI) signatures -/

/-- A public-key signature scheme among nodes `P` with perfect correctness (`main.tex:219-221`). -/
structure SignatureScheme (P Msg PubKey SecKey Sig : Type*) where
  /-- Public key of each node. -/
  pk : P → PubKey
  /-- Secret key of each node. -/
  sk : P → SecKey
  /-- Signing algorithm. -/
  sign : SecKey → Msg → Sig
  /-- Verification predicate returning `true` (valid) or `false` (invalid). -/
  verify : PubKey → Sig → Msg → Bool
  /-- Perfect correctness: signatures created with `sk v` always verify under `pk v`. -/
  correct : ∀ (v : P) (m : Msg), verify (pk v) (sign (sk v) m) m = true

/-- Canonical ideal signature scheme for concrete instantiation and non-vacuity witnesses. -/
def idealSignatureScheme (P Msg : Type*) [DecidableEq P] [DecidableEq Msg] :
    SignatureScheme P Msg P P (P × Msg) where
  pk := id
  sk := id
  sign v m := (v, m)
  verify v σ m := decide (σ = (v, m))
  correct _ _ := by simp only [id_eq, decide_true]

/-! ### Pulse Synchronization specification -/

/-- Specification of an execution's pulse times satisfying Definition (Pulse Synchronization)
(`main.tex:188-196`) on honest set `H` with skew `S`, minimum period `Pmin > 0`, and maximum
period `Pmax`. Pulses are 0-indexed (`r : ℕ`, corresponding to the `(r + 1)`-th pulse). -/
structure IsPulseSyncSchedule {P : Type*} (H : Finset P) (hH : H.Nonempty)
    (S Pmin Pmax : ℝ) (p : P → ℕ → ℝ) : Prop where
  /-- All honest pulse times are nonnegative real times. -/
  nonneg : ∀ v ∈ H, ∀ r : ℕ, 0 ≤ p v r
  /-- `S`-bounded skew: `max_{v ∈ H} p_{v,r} - min_{v ∈ H} p_{v,r} ≤ S` for all pulses `r`. -/
  skew_bound : ∀ r : ℕ, spread H hH (fun v ↦ p v r) ≤ S
  /-- Minimum period is strictly positive. -/
  min_period_pos : 0 < Pmin
  /-- `Pmin`-minimum period: `min_{v ∈ H} p_{v,r+1} - max_{v ∈ H} p_{v,r} ≥ Pmin`. -/
  min_period : ∀ r : ℕ,
    Pmin ≤ honestMin H hH (fun v ↦ p v (r + 1)) - honestMax H hH (fun v ↦ p v r)
  /-- `Pmax`-maximum period: `max_{v ∈ H} p_{v,r+1} - min_{v ∈ H} p_{v,r} ≤ Pmax`. -/
  max_period : ∀ r : ℕ,
    honestMax H hH (fun v ↦ p v (r + 1)) - honestMin H hH (fun v ↦ p v r) ≤ Pmax

/-- Pairwise absolute skew bound from `IsPulseSyncSchedule`. -/
theorem IsPulseSyncSchedule.abs_sub_le {P : Type*} {H : Finset P} {hH : H.Nonempty}
    {S Pmin Pmax : ℝ} {p : P → ℕ → ℝ} (hp : IsPulseSyncSchedule H hH S Pmin Pmax p)
    (r : ℕ) {v w : P} (hv : v ∈ H) (hw : w ∈ H) :
    |p v r - p w r| ≤ S :=
  (abs_sub_le_spread H hH (fun x ↦ p x r) hv hw).trans (hp.skew_bound r)

/-- Pulse times grow by at least `Pmin` per round: `r * Pmin ≤ p v r` for every `v ∈ H`. -/
theorem IsPulseSyncSchedule.mul_min_period_le {P : Type*} {H : Finset P} {hH : H.Nonempty}
    {S Pmin Pmax : ℝ} {p : P → ℕ → ℝ} (hp : IsPulseSyncSchedule H hH S Pmin Pmax p)
    (r : ℕ) : (r : ℝ) * Pmin ≤ honestMin H hH (fun v ↦ p v r) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact le_honestMin (fun v hv ↦ hp.nonneg v hv 0)
  | succ r ih =>
    have hstep := hp.min_period r
    have hmm := honestMin_le_honestMax H hH (fun v ↦ p v r)
    push_cast
    linarith

/-- For every `v ∈ H`, `p v r ≥ r * Pmin`. -/
theorem IsPulseSyncSchedule.mul_min_period_le_node {P : Type*} {H : Finset P} {hH : H.Nonempty}
    {S Pmin Pmax : ℝ} {p : P → ℕ → ℝ} (hp : IsPulseSyncSchedule H hH S Pmin Pmax p)
    (r : ℕ) {v : P} (hv : v ∈ H) : (r : ℝ) * Pmin ≤ p v r :=
  (hp.mul_min_period_le r).trans (honestMin_le H hH (fun x ↦ p x r) hv)

/-- Individual honest node pulse times are strictly increasing (so each pulse `r` is unique). -/
theorem IsPulseSyncSchedule.strictMono_node {P : Type*} {H : Finset P} {hH : H.Nonempty}
    {S Pmin Pmax : ℝ} {p : P → ℕ → ℝ} (hp : IsPulseSyncSchedule H hH S Pmin Pmax p)
    {v : P} (hv : v ∈ H) : StrictMono (p v) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  have h1 := le_honestMax H hH (fun x ↦ p x r) hv
  have h2 := honestMin_le H hH (fun x ↦ p x (r + 1)) hv
  have h3 := hp.min_period r
  have h4 := hp.min_period_pos
  linarith

end Papers.arxiv_2203_02553

end
