module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14964.MonotoneExtension

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Data.EReal.Operations

/-!
# Section 3.2 (Part 1): Upper/Lower Inequalities, Lattice Structure, and Monotone Convergence

This module formalizes the first half of Section 3.2 of Adriaan de Clercq, *The Daniell Integral:
Integration without measure* (`arXiv:2211.14964v1`), under standard Lean axioms:

* Upper/lower integral inequalities (`upperIntegral_fnSMul_of_nonneg`, `upperIntegral_fnAdd_le`,
  `upperIntegral_mono`, `lowerIntegral_le_upperIntegral`,
  `upperIntegral_sup_add_upperIntegral_inf_le`, `erealSub_upperIntegral_lowerIntegral_fnAbs`) and
  a `{⊤, ⊥}` counterexample (`exists_counterexample_upperIntegral_fnAdd_le`).
* Extended vector lattice and `I`-integral structure on `(ℒ, ∫)`
  (`isExtendedVectorLattice_integrableClass`, `daniellIntegral_linComb`,
  `isIIntegral_daniellIntegral`).
* Monotone Convergence Theorems for increasing and decreasing sequences in `ℒ`
  (`daniellIntegral_tendsto_of_inc`, `daniellIntegral_tendsto_of_dec`,
  `mem_integrableClass_of_mem_seqIncClass_of_ne_top`).

## Source correspondence & formalization notes

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 1128–1346):
  `\label{BigLemma}`, `\label{thm:lattice}`, `\label{thm:Monotone}`, `\label{remark:extend_d_int}`.
* Errata (`README.md#formalization-notes`): `\label{BigLemma}`(ii) excludes `{⊤, ⊥}` on the
  right-hand side (`exists_counterexample_upperIntegral_fnAdd_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Set
open scoped Topology

/-! ### Private extended-real helpers -/

private theorem ereal_le_of_forall_lt_coe {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | bot =>
    induction a with
    | bot => exact le_rfl
    | coe s => linarith [EReal.coe_le_coe_iff.mp (h (s - 1) (EReal.bot_lt_coe _))]
    | top => exact absurd (h 0 (EReal.bot_lt_coe 0)) (not_le_of_gt (EReal.coe_lt_top 0))
  | coe s =>
    induction a with
    | bot => exact bot_le
    | top =>
      exact absurd (h (s + 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.coe_lt_top _))
    | coe t =>
      refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      exact EReal.coe_le_coe_iff.mp (h (s + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))

private theorem exists_lt_coe_add_eq {u₁ u₂ : EReal} {r : ℝ}
    (hamb : ¬((u₁ = ⊤ ∧ u₂ = ⊥) ∨ (u₁ = ⊥ ∧ u₂ = ⊤))) (hlt : u₁ + u₂ < (r : EReal)) :
    ∃ r₁ r₂ : ℝ, u₁ < (r₁ : EReal) ∧ u₂ < (r₂ : EReal) ∧ r₁ + r₂ = r := by
  induction u₁ <;> induction u₂
  · exact ⟨0, r, EReal.bot_lt_coe 0, EReal.bot_lt_coe r, zero_add r⟩
  · rename_i s₂; exact ⟨r - (s₂ + 1), s₂ + 1, EReal.bot_lt_coe _,
      EReal.coe_lt_coe_iff.mpr (by linarith), by ring⟩
  · exact absurd (.inr ⟨rfl, rfl⟩) hamb
  · rename_i s₁; exact ⟨s₁ + 1, r - (s₁ + 1), EReal.coe_lt_coe_iff.mpr (by linarith),
      EReal.bot_lt_coe _, by ring⟩
  · rename_i s₁ s₂
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
    exact ⟨s₁ + (r - (s₁ + s₂)) / 2, r - (s₁ + (r - (s₁ + s₂)) / 2),
      EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith), by ring⟩
  · simp at hlt
  · exact absurd (.inl ⟨rfl, rfl⟩) hamb
  · simp at hlt
  · simp at hlt

private theorem neg_le_of_nonneg_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (h : 0 ≤ a + b) : -a ≤ b := by
  induction a with
  | bot => exact absurd rfl ha
  | top => simp
  | coe r₁ =>
    induction b with
    | bot => exact absurd rfl hb
    | top => exact le_top
    | coe r₂ =>
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith

private theorem coe_toReal_of_fnAbs_ne_top {X : Type*} {x : X → EReal} {t : X}
    (h : fnAbs x t ≠ ⊤) : ((x t).toReal : EReal) = x t :=
  EReal.coe_toReal (fun ht ↦ h (by simp [ht])) (fun hb ↦ h (by simp [hb]))

private theorem erealAdd_eq_top_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (ht : a = ⊤ ∨ b = ⊤) : erealAdd a b = ⊤ := by
  rw [erealAdd_eq_add_of_ne_bot ha hb]
  rcases ht with rfl | rfl
  · exact EReal.top_add_of_ne_bot hb
  · rw [add_comm]; exact EReal.top_add_of_ne_bot ha

/-! ### Upper and lower integral inequalities (Lemma 3.12) -/

/-- Monotonicity of the upper Daniell integral: `x₁ ≤ x₂ → \overline{I}(x₁) ≤ \overline{I}(x₂)`. -/
theorem upperIntegral_mono {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    {x₁ x₂ : X → EReal} (h : x₁ ≤ x₂) :
    upperIntegral I x₁ ≤ upperIntegral I x₂ :=
  le_upperIntegral_iff.mpr fun φ hφ ↦ upperIntegral_le_seqIntegral I φ (h.trans hφ)

/-- Monotonicity of the lower Daniell integral:
`x₁ ≤ x₂ → \underline{I}(x₁) ≤ \underline{I}(x₂)`. -/
theorem lowerIntegral_mono {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    {x₁ x₂ : X → EReal} (h : x₁ ≤ x₂) :
    lowerIntegral I x₁ ≤ lowerIntegral I x₂ := by
  rw [lowerIntegral_def, lowerIntegral_def]
  exact EReal.neg_le_neg_iff.mpr (upperIntegral_mono I fun t ↦ EReal.neg_le_neg_iff.mpr (h t))

private theorem upperIntegral_fnSMul_le_of_pos {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {c : ℝ} (hc : 0 < c) (x : X → EReal) :
    upperIntegral I (fnSMul c x) ≤ (c : EReal) * upperIntegral I x := by
  have hinv : 0 < c⁻¹ := inv_pos.mpr hc
  suffices ((c⁻¹ : ℝ) : EReal) * upperIntegral I (fnSMul c x) ≤ upperIntegral I x by
    have hmul := mul_le_mul_of_nonneg_left this (EReal.coe_nonneg.mpr hc.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at hmul
  refine le_upperIntegral_iff.mpr fun φ hφ ↦ ?_
  let cφ : seqIncClass T₀ := ⟨fnSMul c φ.1, seqIncClass_smul_mem_of_nonneg hT₀ hc.le φ.2⟩
  have hle : upperIntegral I (fnSMul c x) ≤ (c : EReal) * seqIntegral I φ := by
    rw [← seqIntegral_smul_of_nonneg hT₀ hI hc.le φ]
    exact upperIntegral_le_seqIntegral I cφ (fnSMul_mono_of_nonneg hc.le hφ)
  have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hinv.le)
  rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul] at hmul

/-- Positive homogeneity of the upper Daniell integral: for `0 ≤ c`,
`\overline{I}(c x) = c \overline{I}(x)`. -/
theorem upperIntegral_fnSMul_of_nonneg {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {c : ℝ} (hc : 0 ≤ c) (x : X → EReal) :
    upperIntegral I (fnSMul c x) = (c : EReal) * upperIntegral I x := by
  rcases hc.eq_or_lt with rfl | hpos
  · rw [zero_fnSMul, EReal.coe_zero, zero_mul,
      upperIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]
  · refine le_antisymm (upperIntegral_fnSMul_le_of_pos hT₀ hI hpos x) ?_
    have hle := upperIntegral_fnSMul_le_of_pos hT₀ hI (inv_pos.mpr hpos) (fnSMul c x)
    rw [fnSMul_smul, inv_mul_cancel₀ hpos.ne', one_fnSMul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hpos.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hpos.ne', EReal.coe_one, one_mul] at hmul

/-- Subadditivity of the upper Daniell integral outside the `{⊤, ⊥}` ambiguity. -/
theorem upperIntegral_fnAdd_le {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) {x₁ x₂ : X → EReal}
    (hamb : ¬((upperIntegral I x₁ = ⊤ ∧ upperIntegral I x₂ = ⊥) ∨
      (upperIntegral I x₁ = ⊥ ∧ upperIntegral I x₂ = ⊤))) :
    upperIntegral I (fnAdd x₁ x₂) ≤ upperIntegral I x₁ + upperIntegral I x₂ := by
  refine ereal_le_of_forall_lt_coe fun r hr ↦ ?_
  obtain ⟨r₁, r₂, hr₁, hr₂, rfl⟩ := exists_lt_coe_add_eq hamb hr
  rw [upperIntegral_def, sInf_lt_iff] at hr₁ hr₂
  obtain ⟨_, ⟨φ₁, hφ₁, rfl⟩, hI₁⟩ := hr₁; obtain ⟨_, ⟨φ₂, hφ₂, rfl⟩, hI₂⟩ := hr₂
  obtain ⟨ψ, hψ, hIψ⟩ := exists_seqIncClass_ge_fnAdd_integral_eq hT₀ hI φ₁ φ₂
  exact (upperIntegral_le_seqIntegral I ψ ((fnAdd_mono hφ₁ hφ₂).trans hψ)).trans
    (hIψ.trans_le ((add_le_add hI₁.le hI₂.le).trans_eq (EReal.coe_add r₁ r₂).symm))

/-- `erealAdd` form of `upperIntegral_fnAdd_le` outside the `{⊤, ⊥}` ambiguity. -/
theorem upperIntegral_fnAdd_le_erealAdd {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) {x₁ x₂ : X → EReal}
    (hamb : ¬((upperIntegral I x₁ = ⊤ ∧ upperIntegral I x₂ = ⊥) ∨
      (upperIntegral I x₁ = ⊥ ∧ upperIntegral I x₂ = ⊤))) :
    upperIntegral I (fnAdd x₁ x₂) ≤ erealAdd (upperIntegral I x₁) (upperIntegral I x₂) := by
  rw [erealAdd_eq_add_of_not_ambig hamb]; exact upperIntegral_fnAdd_le hT₀ hI hamb

/-- Counterexample on finitely supported sequences on `ℕ` showing that subadditivity of
`upperIntegral` fails under both `+` and `erealAdd` when
`{\overline{I}(x₁), \overline{I}(x₂)} = {⊤, ⊥}`. -/
theorem exists_counterexample_upperIntegral_fnAdd_le :
    ∃ (T₀ : Set (ℕ → EReal)) (I : T₀ → ℝ),
      IsExtendedVectorLattice T₀ ∧ IsIIntegral T₀ I ∧
      ∃ x₁ x₂ : ℕ → EReal,
        ¬(upperIntegral I (fnAdd x₁ x₂) ≤ upperIntegral I x₁ + upperIntegral I x₂) ∧
        ¬(upperIntegral I (fnAdd x₁ x₂) ≤
          erealAdd (upperIntegral I x₁) (upperIntegral I x₂)) := by
  let S : Set (ℕ → ℝ) := {f | ∃ N : ℕ, ∀ n ≥ N, f n = 0}
  let T₀ : Set (ℕ → EReal) := realToERealFn '' S
  have hT₀ : IsExtendedVectorLattice T₀ := by
    refine isExtendedVectorLattice_image_realToERealFn ⟨0, fun _ _ ↦ rfl⟩ ?_ ?_ ?_ ?_
    · rintro f g ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
        simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩
    · rintro c f ⟨N, hN⟩; exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩
    · rintro f g ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
        simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩
    · rintro f g ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
        simp [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩
  let I : T₀ → ℝ := fun x ↦ ∑' n : ℕ, (x.1 n).toReal
  have hI_sum : ∀ (x : T₀) (N : ℕ), (∀ n ≥ N, (x.1 n).toReal = 0) →
      I x = ∑ n ∈ Finset.range N, (x.1 n).toReal := fun x N hN ↦
    tsum_eq_sum fun n hn ↦ hN n (le_of_not_gt fun hlt ↦ hn (Finset.mem_range.mpr hlt))
  have hI_f : ∀ f : ℕ → ℝ, ∀ N : ℕ, (∀ n ≥ N, f n = 0) →
      ∀ hf : realToERealFn f ∈ T₀, I ⟨realToERealFn f, hf⟩ = ∑ n ∈ Finset.range N, f n := by
    intro f N hN hf
    rw [hI_sum ⟨realToERealFn f, hf⟩ N (fun n hn ↦ by simp [hN n hn])]; simp
  have hI : IsIIntegral T₀ I := by
    refine ⟨fun α β x y hxy ↦ ?_, fun u hu ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨_, f, ⟨N₁, hN₁⟩, rfl⟩ := x; obtain ⟨_, g, ⟨N₂, hN₂⟩, rfl⟩ := y
      let N := max N₁ N₂
      have hfN : ∀ n ≥ N, f n = 0 := fun n hn ↦ hN₁ n ((le_max_left _ _).trans hn)
      have hgN : ∀ n ≥ N, g n = 0 := fun n hn ↦ hN₂ n ((le_max_right _ _).trans hn)
      have hfg : fnAdd (fnSMul α (realToERealFn f)) (fnSMul β (realToERealFn g)) =
          realToERealFn (α • f + β • g) := by
        rw [realToERealFn_smul, realToERealFn_smul, realToERealFn_add]
      have hxy' : realToERealFn (α • f + β • g) ∈ T₀ := hfg ▸ hxy
      rw [(Subtype.ext hfg : (⟨_, hxy⟩ : T₀) = ⟨_, hxy'⟩),
        hI_f _ N (fun n hn ↦ by simp [hfN n hn, hgN n hn]) hxy',
        hI_f f N hfN ⟨f, ⟨N₁, hN₁⟩, rfl⟩, hI_f g N hgN ⟨g, ⟨N₂, hN₂⟩, rfl⟩]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    · obtain ⟨f₀, ⟨N, hN⟩, hf₀⟩ := (u 0).2
      have hu_supp : ∀ k n, n ≥ N → ((u k).1 n).toReal = 0 := by
        intro k n hn; obtain ⟨f, _, hf⟩ := (u k).2
        have h0le : 0 ≤ f n := EReal.coe_le_coe_iff.mp (by simpa [← hf] using hu.limit_le k n)
        have h := hu.1 (Nat.zero_le k) n; dsimp only at h; rw [← hf, ← hf₀] at h
        have hfn : f n = 0 := le_antisymm ((by simpa using h : f n ≤ f₀ n).trans_eq (hN n hn)) h0le
        simpa [← hf] using hfn
      rw [show (fun k ↦ I (u k)) = fun k ↦ ∑ n ∈ Finset.range N, ((u k).1 n).toReal from
        funext fun k ↦ hI_sum (u k) N (hu_supp k)]
      have hsum_tendsto : ∀ m : ℕ,
          Tendsto (fun k ↦ ∑ n ∈ Finset.range m, ((u k).1 n).toReal) atTop (𝓝 0) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          have hcoe : (fun k ↦ (((u k).1 m).toReal : EReal)) = fun k ↦ (u k).1 m := by
            ext k; obtain ⟨f, _, hf⟩ := (u k).2; simp [← hf]
          simpa using ih.add (EReal.tendsto_coe.mp (hcoe ▸ hu.2 m))
      exact hsum_tendsto N
    · obtain ⟨_, f, ⟨N, hN⟩, rfl⟩ := x; rw [hI_f f N hN ⟨f, ⟨N, hN⟩, rfl⟩]
      exact Finset.sum_nonneg fun n _ ↦ EReal.coe_le_coe_iff.mp (by simpa using hx n)
  let x₁ : ℕ → EReal := realToERealFn (fun _ ↦ -1)
  let x₂ : ℕ → EReal := realToERealFn (fun n ↦ if n = 0 then 2 else 1)
  have hx₁ : upperIntegral I x₁ = ⊥ := by
    rw [eq_bot_iff]; refine ereal_le_of_forall_lt_coe fun r _ ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (-r)
    let fM : ℕ → ℝ := fun n ↦ if n < M then -1 else 0
    have hfM : realToERealFn fM ∈ T₀ := ⟨fM, ⟨M, fun n hn ↦ by simp [fM, not_lt.mpr hn]⟩, rfl⟩
    have hle : x₁ ≤ realToERealFn fM := realToERealFn_le_iff.mpr fun n ↦ by
      dsimp [fM]; split_ifs <;> norm_num
    have hIM : I ⟨realToERealFn fM, hfM⟩ = -(M : ℝ) := by
      rw [hI_f fM M (fun n hn ↦ by simp [fM, not_lt.mpr hn]) hfM, Finset.sum_congr rfl
        (fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) h)]; simp
    exact (upperIntegral_mono I hle).trans ((upperIntegral_of_mem hT₀ hI ⟨_, hfM⟩).trans_le
      (by rw [hIM]; exact EReal.coe_le_coe_iff.mpr (by linarith)))
  have hx₂ : upperIntegral I x₂ = ⊤ := by
    rw [eq_top_iff]; refine le_upperIntegral_iff.mpr fun φ hφ ↦ ?_
    by_contra hntop
    have htop' : seqIntegral I φ ≠ ⊤ := fun h ↦ hntop (h ▸ le_rfl)
    set s := (seqIntegral I φ).toReal
    have hs : (s : EReal) = seqIntegral I φ := EReal.coe_toReal htop' (seqIntegral_ne_bot I φ)
    obtain ⟨M, hM⟩ := exists_nat_gt s
    let gM : ℕ → ℝ := fun n ↦ if n < M then 1 else 0
    have hgM : realToERealFn gM ∈ T₀ := ⟨gM, ⟨M, fun n hn ↦ by simp [gM, not_lt.mpr hn]⟩, rfl⟩
    have hgle : realToERealFn gM ≤ x₂ := realToERealFn_le_iff.mpr fun n ↦ by
      dsimp [gM]; split_ifs <;> norm_num
    have hIgM : I ⟨realToERealFn gM, hgM⟩ = (M : ℝ) := by
      rw [hI_f gM M (fun n hn ↦ by simp [gM, not_lt.mpr hn]) hgM, Finset.sum_congr rfl
        (fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) h)]; simp
    have hle := lemma_Dprime hT₀ hI (mem_seqIncClass_iff.mp φ.2).choose
      (mem_seqIncClass_iff.mp φ.2).choose_spec ⟨realToERealFn gM, hgM⟩ (hgle.trans hφ)
    rw [← seqIntegral_def I φ, ← hs, hIgM, EReal.coe_le_coe_iff] at hle; linarith
  let d₀ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hd₀ : realToERealFn d₀ ∈ T₀ := ⟨d₀, ⟨1, fun n hn ↦ by simp [d₀, Nat.ne_of_gt hn]⟩, rfl⟩
  have hsum_eq : fnAdd x₁ x₂ = realToERealFn d₀ := by
    rw [realToERealFn_add]; congr 1; ext n; dsimp [d₀]; split_ifs <;> norm_num
  have hUsum : upperIntegral I (fnAdd x₁ x₂) = 1 := by
    rw [hsum_eq, upperIntegral_of_mem hT₀ hI ⟨_, hd₀⟩,
      hI_f d₀ 1 (fun n hn ↦ by simp [d₀, Nat.ne_of_gt hn]) hd₀]; simp [d₀]
  refine ⟨T₀, I, hT₀, hI, x₁, x₂, ?_, ?_⟩
  · rw [hUsum, hx₁, hx₂]; decide
  · rw [hUsum, hx₁, hx₂, erealAdd_bot_top, ← EReal.coe_one, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    norm_num

/-- Unconditional inequality `\underline{I}(x) ≤ \overline{I}(x)` for every extended-real function
`x : X → EReal`. -/
theorem lowerIntegral_le_upperIntegral {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : X → EReal) :
    lowerIntegral I x ≤ upperIntegral I x := by
  rw [lowerIntegral_def]; refine le_upperIntegral_iff.mpr fun φ₁ hφ₁ ↦ ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]; refine le_upperIntegral_iff.mpr fun φ₂ hφ₂ ↦ ?_
  obtain ⟨ψ, hψ, hIψ⟩ := exists_seqIncClass_ge_fnAdd_integral_eq hT₀ hI φ₁ φ₂
  have h0le : (0 : X → EReal) ≤ ψ.1 := by
    rw [← fnSub_self x, fnSub_eq_fnAdd_neg]; exact (fnAdd_mono hφ₁ hφ₂).trans hψ
  have h0I : (0 : EReal) ≤ seqIntegral I ψ := by
    rw [show (0 : EReal) = seqIntegral I ⟨0, subset_seqIncClass T₀ hT₀.zero_mem⟩ by
      rw [seqIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]]
    exact seqIntegral_mono hT₀ hI h0le
  exact neg_le_of_nonneg_add_ne_bot (seqIntegral_ne_bot I φ₁) (seqIntegral_ne_bot I φ₂)
    (hIψ ▸ h0I)

/-- Strong submodularity `\overline{I}(x₁ ⊔ x₂) + \overline{I}(x₁ ⊓ x₂) ≤ \overline{I}(x₁) +
\overline{I}(x₂)` under `erealAdd` for all `x₁, x₂ : X → EReal`. -/
theorem upperIntegral_sup_erealAdd_upperIntegral_inf_le {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x₁ x₂ : X → EReal) :
    erealAdd (upperIntegral I (x₁ ⊔ x₂)) (upperIntegral I (x₁ ⊓ x₂)) ≤
      erealAdd (upperIntegral I x₁) (upperIntegral I x₂) := by
  by_cases hamb : (upperIntegral I x₁ = ⊤ ∧ upperIntegral I x₂ = ⊥) ∨
      (upperIntegral I x₁ = ⊥ ∧ upperIntegral I x₂ = ⊤)
  · have hsup : upperIntegral I (x₁ ⊔ x₂) = ⊤ := by
      rcases hamb with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact top_le_iff.mp (h1 ▸ upperIntegral_mono I le_sup_left)
      · exact top_le_iff.mp (h2 ▸ upperIntegral_mono I le_sup_right)
    have hinf : upperIntegral I (x₁ ⊓ x₂) = ⊥ := by
      rcases hamb with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact le_bot_iff.mp (h2 ▸ upperIntegral_mono I inf_le_right)
      · exact le_bot_iff.mp (h1 ▸ upperIntegral_mono I inf_le_left)
    rcases hamb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hsup, hinf, h1, h2]
  · rw [erealAdd_eq_add_of_not_ambig hamb]
    refine ereal_le_of_forall_lt_coe fun r hr ↦ ?_
    obtain ⟨r₁, r₂, hr₁, hr₂, rfl⟩ := exists_lt_coe_add_eq hamb hr
    rw [upperIntegral_def, sInf_lt_iff] at hr₁ hr₂
    obtain ⟨_, ⟨φ₁, hφ₁, rfl⟩, hI₁⟩ := hr₁; obtain ⟨_, ⟨φ₂, hφ₂, rfl⟩, hI₂⟩ := hr₂
    let φsup : seqIncClass T₀ := ⟨φ₁.1 ⊔ φ₂.1, seqIncClass_sup_mem hT₀ φ₁.2 φ₂.2⟩
    let φinf : seqIncClass T₀ := ⟨φ₁.1 ⊓ φ₂.1, seqIncClass_inf_mem hT₀ φ₁.2 φ₂.2⟩
    have hle_sup := upperIntegral_le_seqIntegral I φsup (sup_le_sup hφ₁ hφ₂)
    have hle_inf := upperIntegral_le_seqIntegral I φinf (inf_le_inf hφ₁ hφ₂)
    have hmod := seqIntegral_sup_add_seqIntegral_inf hT₀ hI φ₁ φ₂
    have hsup_ntop : upperIntegral I (x₁ ⊔ x₂) ≠ ⊤ := by
      intro htop; rw [htop] at hle_sup
      have htop_sum : seqIntegral I φsup + seqIntegral I φinf = ⊤ := by
        rw [top_le_iff.mp hle_sup]; exact EReal.top_add_of_ne_bot (seqIntegral_ne_bot I φinf)
      have hlt_top : seqIntegral I φ₁ + seqIntegral I φ₂ < ⊤ :=
        (add_le_add hI₁.le hI₂.le).trans_lt (by rw [← EReal.coe_add]; exact EReal.coe_lt_top _)
      exact hlt_top.ne (hmod.symm.trans htop_sum)
    have hinf_ntop : upperIntegral I (x₁ ⊓ x₂) ≠ ⊤ := fun htop ↦
      hsup_ntop (top_le_iff.mp (htop ▸ upperIntegral_mono I (inf_le_left.trans le_sup_left)))
    rw [erealAdd_eq_add_of_not_ambig (by simp [hsup_ntop, hinf_ntop])]
    exact (add_le_add hle_sup hle_inf).trans
      (hmod.trans_le ((add_le_add hI₁.le hI₂.le).trans_eq (EReal.coe_add r₁ r₂).symm))

/-- Strong submodularity `\overline{I}(x₁ ⊔ x₂) + \overline{I}(x₁ ⊓ x₂) ≤ \overline{I}(x₁) +
\overline{I}(x₂)` under `+` for all `x₁, x₂ : X → EReal`. -/
theorem upperIntegral_sup_add_upperIntegral_inf_le {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x₁ x₂ : X → EReal) :
    upperIntegral I (x₁ ⊔ x₂) + upperIntegral I (x₁ ⊓ x₂) ≤
      upperIntegral I x₁ + upperIntegral I x₂ := by
  by_cases hamb : (upperIntegral I x₁ = ⊤ ∧ upperIntegral I x₂ = ⊥) ∨
      (upperIntegral I x₁ = ⊥ ∧ upperIntegral I x₂ = ⊤)
  · rcases hamb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [top_le_iff.mp (h1 ▸ upperIntegral_mono I le_sup_left),
        le_bot_iff.mp (h2 ▸ upperIntegral_mono I inf_le_right), h1, h2]
    · simp [top_le_iff.mp (h2 ▸ upperIntegral_mono I le_sup_right),
        le_bot_iff.mp (h1 ▸ upperIntegral_mono I inf_le_left), h1, h2]
  · have hle : upperIntegral I (x₁ ⊔ x₂) + upperIntegral I (x₁ ⊓ x₂) ≤
        erealAdd (upperIntegral I (x₁ ⊔ x₂)) (upperIntegral I (x₁ ⊓ x₂)) := by
      rw [erealAdd_def]; split_ifs with h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · exact le_rfl
    exact hle.trans ((upperIntegral_sup_erealAdd_upperIntegral_inf_le hT₀ hI x₁ x₂).trans_eq
      (erealAdd_eq_add_of_not_ambig hamb))

/-- Absolute-value gap inequality `0 ≤ \overline{I}(|x|) - \underline{I}(|x|) ≤ \overline{I}(x) -
\underline{I}(x)` for all `x : X → EReal`. -/
theorem erealSub_upperIntegral_lowerIntegral_fnAbs {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x : X → EReal) :
    0 ≤ erealSub (upperIntegral I (fnAbs x)) (lowerIntegral I (fnAbs x)) ∧
      erealSub (upperIntegral I (fnAbs x)) (lowerIntegral I (fnAbs x)) ≤
        erealSub (upperIntegral I x) (lowerIntegral I x) := by
  refine ⟨erealSub_nonneg_of_le (lowerIntegral_le_upperIntegral hT₀ hI (fnAbs x)), ?_⟩
  rw [erealSub_def, erealSub_def, neg_lowerIntegral, neg_lowerIntegral,
    neg_fnAbs_eq_inf_neg, fnAbs_eq_sup_neg]
  exact upperIntegral_sup_erealAdd_upperIntegral_inf_le hT₀ hI x (-x)

/-! ### Extended vector lattice structure on `ℒ` and linearity of `∫` (Proposition 3.14) -/

section LatticeAndLinearity

variable {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}

private theorem mem_integrableClass_of_eq_coe {x : X → EReal} {r : ℝ}
    (hl : (r : EReal) ≤ lowerIntegral I x) (hu : upperIntegral I x ≤ (r : EReal))
    (hle : lowerIntegral I x ≤ upperIntegral I x) :
    ∃ hx : x ∈ integrableClass I, daniellIntegral I ⟨x, hx⟩ = r := by
  have hU : upperIntegral I x = (r : EReal) := le_antisymm hu (hl.trans hle)
  have hL : lowerIntegral I x = (r : EReal) := le_antisymm (hle.trans hu) hl
  have hx : x ∈ integrableClass I :=
    mem_integrableClass_iff.mpr ⟨hL.trans hU.symm, hU ▸ EReal.coe_ne_bot r, hU ▸ EReal.coe_ne_top r⟩
  exact ⟨hx, by rw [daniellIntegral_def, hU, EReal.toReal_coe]⟩

theorem integrableClass_neg_mem {x : X → EReal} (hx : x ∈ integrableClass I) :
    -x ∈ integrableClass I := by
  obtain ⟨hLU, hb, ht⟩ := mem_integrableClass_iff.mp hx
  refine mem_integrableClass_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [lowerIntegral_neg, ← neg_lowerIntegral, hLU]
  · rw [← neg_lowerIntegral, hLU]; exact mt EReal.neg_eq_bot_iff.mp ht
  · rw [← neg_lowerIntegral, hLU]; exact mt EReal.neg_eq_top_iff.mp hb

theorem daniellIntegral_neg (x : integrableClass I) :
    daniellIntegral I ⟨-x.1, integrableClass_neg_mem x.2⟩ = -daniellIntegral I x := by
  rw [daniellIntegral_def, ← neg_lowerIntegral,
    (coe_daniellIntegral_eq_lowerIntegral I x).symm, ← EReal.coe_neg, EReal.toReal_coe]

private theorem smul_mem_and_integral_of_nonneg (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {c : ℝ} (hc : 0 ≤ c) (x : integrableClass I) :
    ∃ h : fnSMul c x.1 ∈ integrableClass I,
      daniellIntegral I ⟨fnSMul c x.1, h⟩ = c * daniellIntegral I x := by
  have hUx := (coe_daniellIntegral_eq_upperIntegral I x).symm
  have hLx := (coe_daniellIntegral_eq_lowerIntegral I x).symm
  have hu : upperIntegral I (fnSMul c x.1) ≤ ((c * daniellIntegral I x : ℝ) : EReal) := by
    rw [upperIntegral_fnSMul_of_nonneg hT₀ hI hc, hUx, EReal.coe_mul]
  have hl : ((c * daniellIntegral I x : ℝ) : EReal) ≤ lowerIntegral I (fnSMul c x.1) := by
    rw [lowerIntegral_def, neg_fnSMul, ← fnSMul_neg,
      upperIntegral_fnSMul_of_nonneg hT₀ hI hc (-x.1), ← neg_lowerIntegral, hLx,
      ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith
  exact mem_integrableClass_of_eq_coe hl hu (lowerIntegral_le_upperIntegral hT₀ hI _)

private theorem smul_mem_and_integral (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (c : ℝ) (x : integrableClass I) :
    ∃ h : fnSMul c x.1 ∈ integrableClass I,
      daniellIntegral I ⟨fnSMul c x.1, h⟩ = c * daniellIntegral I x := by
  rcases le_or_gt 0 c with hc | hc
  · exact smul_mem_and_integral_of_nonneg hT₀ hI hc x
  · obtain ⟨hm, hIm⟩ := smul_mem_and_integral_of_nonneg hT₀ hI (by linarith : 0 ≤ -c) x
    have hmem : fnSMul c x.1 ∈ integrableClass I := by
      have hn := integrableClass_neg_mem hm; rwa [neg_fnSMul, neg_neg] at hn
    refine ⟨hmem, ?_⟩
    have heq : (⟨fnSMul c x.1, hmem⟩ : integrableClass I) =
        ⟨-(⟨fnSMul (-c) x.1, hm⟩ : integrableClass I).1, integrableClass_neg_mem hm⟩ :=
      Subtype.ext (by simp [neg_fnSMul])
    rw [heq, daniellIntegral_neg ⟨fnSMul (-c) x.1, hm⟩, hIm]; ring

theorem integrableClass_smul_mem (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (c : ℝ) {x : X → EReal} (hx : x ∈ integrableClass I) :
    fnSMul c x ∈ integrableClass I :=
  (smul_mem_and_integral hT₀ hI c ⟨x, hx⟩).1

theorem daniellIntegral_smul (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (c : ℝ) (x : integrableClass I) :
    daniellIntegral I ⟨fnSMul c x.1, integrableClass_smul_mem hT₀ hI c x.2⟩ =
      c * daniellIntegral I x :=
  (smul_mem_and_integral hT₀ hI c x).2

private theorem add_mem_and_integral (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (x y : integrableClass I) :
    ∃ h : fnAdd x.1 y.1 ∈ integrableClass I,
      daniellIntegral I ⟨fnAdd x.1 y.1, h⟩ = daniellIntegral I x + daniellIntegral I y := by
  have hUx := (coe_daniellIntegral_eq_upperIntegral I x).symm
  have hUy := (coe_daniellIntegral_eq_upperIntegral I y).symm
  have hnbx := (mem_integrableClass_iff.mp x.2).2
  have hnby := (mem_integrableClass_iff.mp y.2).2
  have hu : upperIntegral I (fnAdd x.1 y.1) ≤
      ((daniellIntegral I x + daniellIntegral I y : ℝ) : EReal) :=
    (upperIntegral_fnAdd_le hT₀ hI (by simp [hnbx.1, hnbx.2, hnby.1, hnby.2])).trans_eq
      (by rw [hUx, hUy, EReal.coe_add])
  have hnbnx := (mem_integrableClass_iff.mp (integrableClass_neg_mem x.2)).2
  have hnbny := (mem_integrableClass_iff.mp (integrableClass_neg_mem y.2)).2
  have hUnx : upperIntegral I (-x.1) = ((-daniellIntegral I x : ℝ) : EReal) := by
    rw [← neg_lowerIntegral, (coe_daniellIntegral_eq_lowerIntegral I x).symm, EReal.coe_neg]
  have hUny : upperIntegral I (-y.1) = ((-daniellIntegral I y : ℝ) : EReal) := by
    rw [← neg_lowerIntegral, (coe_daniellIntegral_eq_lowerIntegral I y).symm, EReal.coe_neg]
  have hl : ((daniellIntegral I x + daniellIntegral I y : ℝ) : EReal) ≤
      lowerIntegral I (fnAdd x.1 y.1) := by
    rw [lowerIntegral_def, neg_fnAdd, ← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg]
    exact (upperIntegral_fnAdd_le hT₀ hI (x₁ := -x.1) (x₂ := -y.1)
      (by simp [hnbnx.1, hnbnx.2, hnbny.1, hnbny.2])).trans_eq
      (by rw [hUnx, hUny, ← EReal.coe_add]; congr 1; ring)
  exact mem_integrableClass_of_eq_coe hl hu (lowerIntegral_le_upperIntegral hT₀ hI _)

theorem integrableClass_add_mem (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x y : X → EReal} (hx : x ∈ integrableClass I) (hy : y ∈ integrableClass I) :
    fnAdd x y ∈ integrableClass I :=
  (add_mem_and_integral hT₀ hI ⟨x, hx⟩ ⟨y, hy⟩).1

theorem daniellIntegral_add (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x y : integrableClass I) :
    daniellIntegral I ⟨fnAdd x.1 y.1, integrableClass_add_mem hT₀ hI x.2 y.2⟩ =
      daniellIntegral I x + daniellIntegral I y :=
  (add_mem_and_integral hT₀ hI x y).2

theorem integrableClass_sub_mem (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x y : X → EReal} (hx : x ∈ integrableClass I) (hy : y ∈ integrableClass I) :
    fnSub x y ∈ integrableClass I := by
  rw [fnSub_eq_fnAdd_neg]; exact integrableClass_add_mem hT₀ hI hx (integrableClass_neg_mem hy)

theorem daniellIntegral_sub (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x y : integrableClass I) :
    daniellIntegral I ⟨fnSub x.1 y.1, integrableClass_sub_mem hT₀ hI x.2 y.2⟩ =
      daniellIntegral I x - daniellIntegral I y := by
  let ny : integrableClass I := ⟨-y.1, integrableClass_neg_mem y.2⟩
  have heq : (⟨fnSub x.1 y.1, integrableClass_sub_mem hT₀ hI x.2 y.2⟩ : integrableClass I) =
      ⟨fnAdd x.1 ny.1, integrableClass_add_mem hT₀ hI x.2 ny.2⟩ :=
    Subtype.ext (fnSub_eq_fnAdd_neg x.1 y.1)
  rw [heq, daniellIntegral_add hT₀ hI x ny, daniellIntegral_neg y, sub_eq_add_neg]

/-- Linearity of `daniellIntegral` on `integrableClass I`. -/
theorem daniellIntegral_linComb (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (α β : ℝ) (x y : integrableClass I)
    (h : fnAdd (fnSMul α x.1) (fnSMul β y.1) ∈ integrableClass I) :
    daniellIntegral I ⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ =
      α * daniellIntegral I x + β * daniellIntegral I y := by
  let ax : integrableClass I := ⟨fnSMul α x.1, integrableClass_smul_mem hT₀ hI α x.2⟩
  let by_ : integrableClass I := ⟨fnSMul β y.1, integrableClass_smul_mem hT₀ hI β y.2⟩
  have heq : (⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ : integrableClass I) =
      ⟨fnAdd ax.1 by_.1, integrableClass_add_mem hT₀ hI ax.2 by_.2⟩ := rfl
  rw [heq, daniellIntegral_add hT₀ hI ax by_, daniellIntegral_smul hT₀ hI α x,
    daniellIntegral_smul hT₀ hI β y]

theorem daniellIntegral_finPart (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x : integrableClass I) :
    ∃ hfp : finPart x.1 ∈ integrableClass I, daniellIntegral I ⟨finPart x.1, hfp⟩ =
      daniellIntegral I x := by
  let tx : integrableClass I := ⟨fnSMul 2 x.1, integrableClass_smul_mem hT₀ hI 2 x.2⟩
  have hfp : finPart x.1 ∈ integrableClass I :=
    (finPart_def x.1).symm ▸ integrableClass_sub_mem hT₀ hI tx.2 x.2
  refine ⟨hfp, ?_⟩
  have heq : (⟨finPart x.1, hfp⟩ : integrableClass I) =
      ⟨fnSub tx.1 x.1, integrableClass_sub_mem hT₀ hI tx.2 x.2⟩ := Subtype.ext (finPart_def x.1)
  rw [heq, daniellIntegral_sub hT₀ hI tx x, daniellIntegral_smul hT₀ hI 2 x]; ring

theorem daniellIntegral_nonneg (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x : integrableClass I) (hx : 0 ≤ x.1) : 0 ≤ daniellIntegral I x := by
  rw [← EReal.coe_le_coe_iff, coe_daniellIntegral_eq_upperIntegral, EReal.coe_zero]
  have h0 : (0 : EReal) = upperIntegral I 0 := by
    rw [upperIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]
  exact h0 ▸ upperIntegral_mono I hx

theorem daniellIntegral_mono {x y : integrableClass I} (hxy : x.1 ≤ y.1) :
    daniellIntegral I x ≤ daniellIntegral I y := by
  rw [← EReal.coe_le_coe_iff, coe_daniellIntegral_eq_upperIntegral,
    coe_daniellIntegral_eq_upperIntegral]
  exact upperIntegral_mono I hxy

theorem integrableClass_abs_mem (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} (hx : x ∈ integrableClass I) :
    fnAbs x ∈ integrableClass I := by
  have hgap := (erealSub_upperIntegral_lowerIntegral_fnAbs hT₀ hI x).2
  rw [(coe_daniellIntegral_eq_upperIntegral I ⟨x, hx⟩).symm,
    (coe_daniellIntegral_eq_lowerIntegral I ⟨x, hx⟩).symm, erealSub_self] at hgap
  have h0 := le_antisymm hgap (erealSub_upperIntegral_lowerIntegral_fnAbs hT₀ hI x).1
  have h0L : (0 : EReal) ≤ lowerIntegral I (fnAbs x) := by
    rw [show (0 : EReal) = lowerIntegral I 0 by
      rw [lowerIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]]
    exact lowerIntegral_mono I (fnAbs_nonneg x)
  set rx := daniellIntegral I ⟨x, hx⟩
  have hx1 : upperIntegral I x < ((rx + 1 : ℝ) : EReal) := by
    rw [(coe_daniellIntegral_eq_upperIntegral I ⟨x, hx⟩).symm]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hx2 : upperIntegral I (-x) < ((-rx + 1 : ℝ) : EReal) := by
    rw [← neg_lowerIntegral, (coe_daniellIntegral_eq_lowerIntegral I ⟨x, hx⟩).symm,
      ← EReal.coe_neg]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [upperIntegral_def, sInf_lt_iff] at hx1 hx2
  obtain ⟨_, ⟨φ₁, hφ₁, rfl⟩, hI₁⟩ := hx1; obtain ⟨_, ⟨φ₂, hφ₂, rfl⟩, hI₂⟩ := hx2
  let φsup : seqIncClass T₀ := ⟨φ₁.1 ⊔ φ₂.1, seqIncClass_sup_mem hT₀ φ₁.2 φ₂.2⟩
  let φinf : seqIncClass T₀ := ⟨φ₁.1 ⊓ φ₂.1, seqIncClass_inf_mem hT₀ φ₁.2 φ₂.2⟩
  have hle_sup : upperIntegral I (fnAbs x) ≤ seqIntegral I φsup :=
    upperIntegral_le_seqIntegral I φsup (by rw [fnAbs_eq_sup_neg]; exact sup_le_sup hφ₁ hφ₂)
  have hmod := seqIntegral_sup_add_seqIntegral_inf hT₀ hI φ₁ φ₂
  have hntop : upperIntegral I (fnAbs x) ≠ ⊤ := by
    intro htop; rw [htop] at hle_sup
    have htop_sum : seqIntegral I φsup + seqIntegral I φinf = ⊤ := by
      rw [top_le_iff.mp hle_sup]; exact EReal.top_add_of_ne_bot (seqIntegral_ne_bot I φinf)
    have hlt : seqIntegral I φ₁ + seqIntegral I φ₂ < ⊤ :=
      (add_le_add hI₁.le hI₂.le).trans_lt (by rw [← EReal.coe_add]; exact EReal.coe_lt_top _)
    exact hlt.ne (hmod.symm.trans htop_sum)
  have hnbot : upperIntegral I (fnAbs x) ≠ ⊥ := fun hb ↦
    not_le_of_gt (EReal.bot_lt_coe 0)
      (h0L.trans ((lowerIntegral_le_upperIntegral hT₀ hI (fnAbs x)).trans_eq hb))
  have hLntop : lowerIntegral I (fnAbs x) ≠ ⊤ := fun ht ↦
    hntop (top_le_iff.mp (ht ▸ lowerIntegral_le_upperIntegral hT₀ hI (fnAbs x)))
  have hLnbot : lowerIntegral I (fnAbs x) ≠ ⊥ := fun hb ↦
    not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ h0L)
  have hu := EReal.coe_toReal hntop hnbot
  have hl := EReal.coe_toReal hLntop hLnbot
  rw [← hu, ← hl, erealSub_coe_coe, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
  exact mem_integrableClass_iff.mpr ⟨by rw [← hu, ← hl, sub_eq_zero.mp h0], hnbot, hntop⟩

theorem daniellIntegral_abs_le (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x : integrableClass I) :
    |daniellIntegral I x| ≤
      daniellIntegral I ⟨fnAbs x.1, integrableClass_abs_mem hT₀ hI x.2⟩ := by
  refine _root_.abs_le.mpr ⟨?_, daniellIntegral_mono (le_fnAbs_self x.1)⟩
  have h := daniellIntegral_mono (I := I)
    (x := ⟨-x.1, integrableClass_neg_mem x.2⟩)
    (y := ⟨fnAbs x.1, integrableClass_abs_mem hT₀ hI x.2⟩) (neg_le_fnAbs_self x.1)
  rw [daniellIntegral_neg x] at h; linarith

private def infIndicator (x : X → EReal) (t : X) : EReal :=
  if fnAbs x t = ⊤ then ⊤ else 0

private theorem infIndicator_of_eq_top {x : X → EReal} {t : X} (h : fnAbs x t = ⊤) :
    infIndicator x t = ⊤ := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private theorem infIndicator_of_ne_top {x : X → EReal} {t : X} (h : fnAbs x t ≠ ⊤) :
    infIndicator x t = 0 := ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private theorem infIndicator_nonneg (x : X → EReal) : 0 ≤ infIndicator x :=
  fun t ↦ by dsimp [infIndicator]; split_ifs <;> simp

private theorem infIndicator_ne_bot (x : X → EReal) (t : X) : infIndicator x t ≠ ⊥ :=
  fun hb ↦ not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ infIndicator_nonneg x t)

/-- Any function `p` with `\overline{I}(|p|) = 0` is Daniell-integrable with `∫ p = 0`. -/
theorem mem_integrableClass_of_upperIntegral_fnAbs_eq_zero
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) {p : X → EReal}
    (hp : upperIntegral I (fnAbs p) = 0) :
    ∃ hm : p ∈ integrableClass I, daniellIntegral I ⟨p, hm⟩ = 0 := by
  have hu : upperIntegral I p ≤ ((0 : ℝ) : EReal) :=
    (upperIntegral_mono I (le_fnAbs_self p)).trans_eq hp
  have hl : ((0 : ℝ) : EReal) ≤ lowerIntegral I p := by
    rw [lowerIntegral_def, EReal.coe_zero, ← EReal.neg_le_neg_iff, neg_neg, neg_zero]
    exact (upperIntegral_mono I (neg_le_fnAbs_self p)).trans_eq hp
  exact mem_integrableClass_of_eq_coe hl hu (lowerIntegral_le_upperIntegral hT₀ hI p)

private theorem upperIntegral_infIndicator_eq_zero (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} (hx : x ∈ integrableClass I) :
    upperIntegral I (infIndicator x) = 0 := by
  have h0 : (0 : EReal) ≤ upperIntegral I (infIndicator x) := by
    rw [show (0 : EReal) = upperIntegral I 0 by
      rw [upperIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]]
    exact upperIntegral_mono I (infIndicator_nonneg x)
  refine le_antisymm (ereal_le_of_forall_lt_coe fun r hr ↦ ?_) h0
  have hr_pos : 0 < r := EReal.coe_lt_coe_iff.mp (by simpa using hr)
  have habs := integrableClass_abs_mem hT₀ hI hx
  set M := max (daniellIntegral I ⟨fnAbs x, habs⟩) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hε : 0 < r / M := div_pos hr_pos hM_pos
  have hle : infIndicator x ≤ fnSMul (r / M) (fnAbs x) := fun t ↦ by
    by_cases ht : fnAbs x t = ⊤
    · rw [infIndicator_of_eq_top ht, fnSMul_apply, ht, EReal.coe_mul_top_of_pos hε]
    · rw [infIndicator_of_ne_top ht]; exact fnSMul_nonneg_of_nonneg hε.le (fnAbs_nonneg x) t
  calc upperIntegral I (infIndicator x) ≤ upperIntegral I (fnSMul (r / M) (fnAbs x)) :=
        upperIntegral_mono I hle
    _ = ((r / M : ℝ) : EReal) * (daniellIntegral I ⟨fnAbs x, habs⟩ : EReal) := by
        rw [upperIntegral_fnSMul_of_nonneg hT₀ hI hε.le, coe_daniellIntegral_eq_upperIntegral]
    _ ≤ ((r / M * M : ℝ) : EReal) := by
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
    _ = (r : EReal) := by rw [div_mul_cancel₀ r hM_pos.ne']

/-- If `z` agrees with an integrable real-valued function `f` outside `{|x| = ⊤} ∪ {|y| = ⊤}` for
`x, y ∈ ℒ`, then `z ∈ ℒ` and `∫ z = ∫ f`. -/
theorem mem_integrableClass_of_eq_off_inf (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x y z : X → EReal} {f : X → ℝ}
    (hx : x ∈ integrableClass I) (hy : y ∈ integrableClass I)
    (hf : realToERealFn f ∈ integrableClass I)
    (heq : ∀ t, fnAbs x t ≠ ⊤ → fnAbs y t ≠ ⊤ → z t = (f t : EReal)) :
    ∃ hz : z ∈ integrableClass I,
      daniellIntegral I ⟨z, hz⟩ = daniellIntegral I ⟨realToERealFn f, hf⟩ := by
  let p := fnSub z (realToERealFn f)
  let W := fnAdd (infIndicator x) (infIndicator y)
  have hUW0 : upperIntegral I W ≤ 0 := by
    have h1 := upperIntegral_infIndicator_eq_zero hT₀ hI hx
    have h2 := upperIntegral_infIndicator_eq_zero hT₀ hI hy
    exact (upperIntegral_fnAdd_le hT₀ hI (by simp [h1, h2])).trans_eq (by simp [h1, h2])
  have hpW : fnAbs p ≤ W := fun t ↦ by
    by_cases hxy : fnAbs x t = ⊤ ∨ fnAbs y t = ⊤
    · have hWt : W t = ⊤ := by
        dsimp only [W]; rw [fnAdd_apply]
        exact erealAdd_eq_top_of_ne_bot (infIndicator_ne_bot x t)
          (infIndicator_ne_bot y t) (hxy.imp infIndicator_of_eq_top infIndicator_of_eq_top)
      exact hWt ▸ le_top
    · push Not at hxy
      have hpt : fnAbs p t = 0 := by simp [p, heq t hxy.1 hxy.2]
      have hW0 : 0 ≤ W t := by
        dsimp only [W]
        simpa using fnAdd_mono (infIndicator_nonneg x) (infIndicator_nonneg y) t
      exact hpt ▸ hW0
  have hp0 : upperIntegral I (fnAbs p) = 0 := by
    refine le_antisymm ((upperIntegral_mono I hpW).trans hUW0) ?_
    rw [show (0 : EReal) = upperIntegral I 0 by
      rw [upperIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]]
    exact upperIntegral_mono I (fnAbs_nonneg p)
  obtain ⟨hpm, hpI⟩ := mem_integrableClass_of_upperIntegral_fnAbs_eq_zero hT₀ hI hp0
  have hz_eq : fnAdd (realToERealFn f) p = z := by
    ext t; dsimp only [p]
    rw [fnAdd_apply, realToERealFn_apply, fnSub_apply, realToERealFn_apply,
      erealAdd_coe_erealSub]
  have hz : z ∈ integrableClass I := hz_eq ▸ integrableClass_add_mem hT₀ hI hf hpm
  refine ⟨hz, ?_⟩
  have hsub : (⟨z, hz⟩ : integrableClass I) =
      ⟨fnAdd (realToERealFn f) p, integrableClass_add_mem hT₀ hI hf hpm⟩ := Subtype.ext hz_eq.symm
  rw [hsub, daniellIntegral_add hT₀ hI ⟨_, hf⟩ ⟨p, hpm⟩, hpI, add_zero]

private theorem integrableClass_sup_mem (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x y : X → EReal}
    (hx : x ∈ integrableClass I) (hy : y ∈ integrableClass I) :
    x ⊔ y ∈ integrableClass I := by
  obtain ⟨hx', _⟩ := daniellIntegral_finPart hT₀ hI ⟨x, hx⟩
  obtain ⟨hy', _⟩ := daniellIntegral_finPart hT₀ hI ⟨y, hy⟩
  let f : X → ℝ := fun t ↦ (x t).toReal ⊔ (y t).toReal
  have hf_eq : realToERealFn f = finPart x ⊔ finPart y := by ext t; simp [f, ereal_coe_max]
  have hsup_fp : finPart x ⊔ finPart y ∈ integrableClass I := by
    rw [sup_eq_half_fnAdd_fnAbs_fnSub (fun t ht ↦ absurd ht (finPart_ne_bot x t))
      (fun t ht ↦ absurd ht (finPart_ne_bot y t))]
    exact integrableClass_smul_mem hT₀ hI (1 / 2) (integrableClass_add_mem hT₀ hI
      (integrableClass_add_mem hT₀ hI hx' hy')
      (integrableClass_abs_mem hT₀ hI (integrableClass_sub_mem hT₀ hI hx' hy')))
  refine (mem_integrableClass_of_eq_off_inf hT₀ hI hx hy (hf_eq ▸ hsup_fp) fun t hxt hyt ↦ ?_).1
  simp only [Pi.sup_apply, f, ereal_coe_max, coe_toReal_of_fnAbs_ne_top hxt,
    coe_toReal_of_fnAbs_ne_top hyt]

/-- The class `ℒ` of Daniell-integrable functions is an extended vector
lattice. -/
theorem isExtendedVectorLattice_integrableClass (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) :
    IsExtendedVectorLattice (integrableClass I) where
  zero_mem := subset_integrableClass hT₀ hI hT₀.zero_mem
  sup_mem := fun _ _ hx hy ↦ integrableClass_sup_mem hT₀ hI hx hy
  inf_mem := fun {x y} hx hy ↦ by
    have heq : x ⊓ y = -((-x) ⊔ (-y)) := by
      ext t; simp only [Pi.inf_apply, Pi.neg_apply, Pi.sup_apply]
      rcases le_total (x t) (y t) with h | h
      · rw [inf_eq_left.mpr h, sup_eq_left.mpr (EReal.neg_le_neg_iff.mpr h), neg_neg]
      · rw [inf_eq_right.mpr h, sup_eq_right.mpr (EReal.neg_le_neg_iff.mpr h), neg_neg]
    exact heq ▸ integrableClass_neg_mem (integrableClass_sup_mem hT₀ hI
      (integrableClass_neg_mem hx) (integrableClass_neg_mem hy))
  smul_mem := fun c _ hx ↦ integrableClass_smul_mem hT₀ hI c hx
  ambigFill_mem := fun {x y} hx hy c ↦ by
    obtain ⟨hx', _⟩ := daniellIntegral_finPart hT₀ hI ⟨x, hx⟩
    obtain ⟨hy', _⟩ := daniellIntegral_finPart hT₀ hI ⟨y, hy⟩
    let f : X → ℝ := fun t ↦ (x t).toReal + (y t).toReal
    have hf_eq : realToERealFn f = fnAdd (finPart x) (finPart y) := by
      ext t; rw [realToERealFn_apply, fnAdd_apply, finPart_apply_eq_coe, finPart_apply_eq_coe,
        erealAdd_coe_coe]
    refine (mem_integrableClass_of_eq_off_inf hT₀ hI hx hy
      (hf_eq ▸ integrableClass_add_mem hT₀ hI hx' hy') fun t hxt hyt ↦ ?_).1
    rw [ambigFill_apply, ← coe_toReal_of_fnAbs_ne_top hxt, ← coe_toReal_of_fnAbs_ne_top hyt]
    simp [f, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_add]

end LatticeAndLinearity

/-! ### Monotone Convergence Theorem and `I`-integral property (Theorem 3.16 & Remark 3.17) -/

section MonotoneConvergence

variable {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}

private theorem geom_half_sum_le (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1) ≤ ε := by
  have heq : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), ε / 2 ^ (k + 1)) + ε / 2 ^ (m + 1) = ε := by
    intro m; induction m with
    | zero => rw [Finset.sum_range_one]; ring
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h2 : ε / 2 ^ (m + 1 + 1) + ε / 2 ^ (m + 1 + 1) = ε / 2 ^ (m + 1) := by
        rw [pow_succ]; ring
      linarith
  have hpos : 0 ≤ ε / 2 ^ (n + 1) := by positivity
  linarith [heq n]

/-- Monotone Convergence Theorem for the Daniell Integral: if `(u_n)` is an
increasing sequence in `ℒ` converging pointwise to `x` with bounded integrals, then `x ∈ ℒ` and
`∫ u_n → ∫ x`. -/
theorem daniellIntegral_tendsto_of_inc (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} (u : ℕ → integrableClass I)
    (hu : TendstoInc (fun n ↦ (u n).1) x)
    (hbdd : BddAbove (range fun n ↦ daniellIntegral I (u n))) :
    ∃ hx : x ∈ integrableClass I,
      Tendsto (fun n ↦ daniellIntegral I (u n)) atTop (𝓝 (daniellIntegral I ⟨x, hx⟩)) := by
  have hImono : Monotone fun n ↦ daniellIntegral I (u n) :=
    fun m n hmn ↦ daniellIntegral_mono (hu.1 hmn)
  set L : ℝ := ⨆ n, daniellIntegral I (u n)
  have hL_tendsto : Tendsto (fun n ↦ daniellIntegral I (u n)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hImono hbdd
  have hL_ge : ∀ n, daniellIntegral I (u n) ≤ L := fun n ↦ le_ciSup hbdd n
  have hl : (L : EReal) ≤ lowerIntegral I x :=
    le_of_tendsto (EReal.tendsto_coe.mpr hL_tendsto) (Eventually.of_forall fun n ↦ by
      rw [coe_daniellIntegral_eq_lowerIntegral]; exact lowerIntegral_mono I (hu.le_limit n))
  have hu_Ur : upperIntegral I x ≤ (L : EReal) := by
    refine ereal_le_of_forall_lt_coe fun r hr ↦ ?_
    set ε : ℝ := r - L
    have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
    have hr_eq : L + ε = r := add_sub_cancel L r
    have hw_mem : ∀ k, ∃ hm : infIndicator (u k).1 ∈ integrableClass I,
        daniellIntegral I ⟨infIndicator (u k).1, hm⟩ = 0 := fun k ↦
      mem_integrableClass_of_upperIntegral_fnAbs_eq_zero hT₀ hI
        (by rw [fnAbs_of_nonneg (infIndicator_nonneg _)];
            exact upperIntegral_infIndicator_eq_zero hT₀ hI (u k).2)
    let d : ℕ → X → EReal := fun k ↦ (fnSub (finPart (u (k + 1)).1) (finPart (u k).1)) ⊔ 0
    have hd_int : ∀ k, ∃ hdk : d k ∈ integrableClass I,
        daniellIntegral I ⟨d k, hdk⟩ = daniellIntegral I (u (k + 1)) - daniellIntegral I (u k) := by
      intro k
      obtain ⟨hfp1, hIfp1⟩ := daniellIntegral_finPart hT₀ hI (u (k + 1))
      obtain ⟨hfp0, hIfp0⟩ := daniellIntegral_finPart hT₀ hI (u k)
      let f : X → ℝ := fun t ↦ ((u (k + 1)).1 t).toReal - ((u k).1 t).toReal
      have hf_eq : realToERealFn f = fnSub (finPart (u (k + 1)).1) (finPart (u k).1) := by
        ext t; simp [f]
      have hf_mem : realToERealFn f ∈ integrableClass I :=
        hf_eq ▸ integrableClass_sub_mem hT₀ hI hfp1 hfp0
      obtain ⟨hdk, hIdk⟩ := mem_integrableClass_of_eq_off_inf hT₀ hI (z := d k)
        (u (k + 1)).2 (u k).2 hf_mem fun t ht1 ht0 ↦ by
          have hc1 := coe_toReal_of_fnAbs_ne_top ht1
          have hc0 := coe_toReal_of_fnAbs_ne_top ht0
          have hle_r : ((u k).1 t).toReal ≤ ((u (k + 1)).1 t).toReal :=
            EReal.coe_le_coe_iff.mp (hc0.symm ▸ hc1.symm ▸ hu.1 (Nat.le_succ k) t)
          dsimp only [d, f]
          rw [Pi.sup_apply, fnSub_apply, finPart_apply_eq_coe, finPart_apply_eq_coe,
            erealSub_coe_coe, Pi.zero_apply, ← EReal.coe_zero, ← ereal_coe_max,
            max_eq_left (sub_nonneg.mpr hle_r)]
      refine ⟨hdk, hIdk.trans ?_⟩
      have hsub : (⟨realToERealFn f, hf_mem⟩ : integrableClass I) =
          ⟨fnSub (finPart (u (k + 1)).1) (finPart (u k).1),
            integrableClass_sub_mem hT₀ hI hfp1 hfp0⟩ := Subtype.ext hf_eq
      rw [hsub, daniellIntegral_sub hT₀ hI ⟨_, hfp1⟩ ⟨_, hfp0⟩, hIfp1, hIfp0]
    let g : ℕ → X → EReal := fun k ↦ match k with
      | 0 => fnAdd (finPart (u 0).1) (infIndicator (u 0).1)
      | k + 1 => fnAdd (d k) (infIndicator (u (k + 1)).1)
    have hg_int : ∀ k, ∃ hgk : g k ∈ integrableClass I,
        daniellIntegral I ⟨g k, hgk⟩ = match k with
          | 0 => daniellIntegral I (u 0)
          | k + 1 => daniellIntegral I (u (k + 1)) - daniellIntegral I (u k) := by
      intro k; cases k with
      | zero =>
        obtain ⟨hfp0, hIfp0⟩ := daniellIntegral_finPart hT₀ hI (u 0)
        obtain ⟨hw0, hIw0⟩ := hw_mem 0
        refine ⟨integrableClass_add_mem hT₀ hI hfp0 hw0, ?_⟩
        rw [daniellIntegral_add hT₀ hI ⟨_, hfp0⟩ ⟨_, hw0⟩, hIfp0, hIw0, add_zero]
      | succ k =>
        obtain ⟨hdk, hIdk⟩ := hd_int k; obtain ⟨hw1, hIw1⟩ := hw_mem (k + 1)
        refine ⟨integrableClass_add_mem hT₀ hI hdk hw1, ?_⟩
        rw [daniellIntegral_add hT₀ hI ⟨_, hdk⟩ ⟨_, hw1⟩, hIdk, hIw1, add_zero]
    have hex_ψ : ∀ k, ∃ (v : ℕ → T₀) (ψ : seqIncClass T₀),
        TendstoInc (fun m ↦ (v m).1) ψ.1 ∧ (∀ t, (v 0).1 t ≠ ⊥) ∧ g k ≤ ψ.1 ∧
          seqIntegral I ψ ≤
            ((daniellIntegral I ⟨g k, (hg_int k).1⟩ + ε / 2 ^ (k + 1) : ℝ) : EReal) := by
      intro k
      have hlt : upperIntegral I (g k) <
          ((daniellIntegral I ⟨g k, (hg_int k).1⟩ + ε / 2 ^ (k + 1) : ℝ) : EReal) := by
        rw [(coe_daniellIntegral_eq_upperIntegral I ⟨g k, (hg_int k).1⟩).symm, EReal.coe_lt_coe_iff]
        linarith [show (0 : ℝ) < ε / 2 ^ (k + 1) by positivity]
      rw [upperIntegral_def, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨φ, hφ, rfl⟩, hIφ⟩ := hlt
      obtain ⟨v, ψ, hv, hvb, hle, hIψ⟩ := exists_seqIncClass_ne_bot_eq hT₀ hI φ
      exact ⟨v, ψ, hv, hvb, hφ.trans hle, hIψ.trans_le hIφ.le⟩
    choose v ψ hv hvb hg_le_ψ hIψ using hex_ψ
    let ρ_rec : (n : ℕ) → (ρn : seqIncClass T₀) ×
        {w : ℕ → T₀ // TendstoInc (fun m ↦ (w m).1) ρn.1 ∧ ∀ t, (w 0).1 t ≠ ⊥} :=
      Nat.rec ⟨ψ 0, ⟨v 0, hv 0, hvb 0⟩⟩ fun k prev ↦
        let w' : ℕ → T₀ := fun m ↦ ⟨fnAdd (prev.2.1 m).1 (v (k + 1) m).1,
          hT₀.add_mem (prev.2.1 m).2 (v (k + 1) m).2⟩
        have hw'_inc : TendstoInc (fun m ↦ (w' m).1) (fnAdd prev.1.1 (ψ (k + 1)).1) :=
          prev.2.2.1.fnAdd_of_ne_bot (hv (k + 1)) prev.2.2.2 (hvb (k + 1))
        have hw'_nb : ∀ t, (w' 0).1 t ≠ ⊥ := fun t ↦ by
          dsimp only [w']
          rw [fnAdd_apply, erealAdd_eq_add_of_ne_bot (prev.2.2.2 t) (hvb (k + 1) t)]
          exact EReal.add_ne_bot_iff.mpr ⟨prev.2.2.2 t, hvb (k + 1) t⟩
        ⟨⟨fnAdd prev.1.1 (ψ (k + 1)).1, mem_seqIncClass_iff.mpr ⟨w', hw'_inc⟩⟩,
          ⟨w', hw'_inc, hw'_nb⟩⟩
    let ρ : ℕ → seqIncClass T₀ := fun n ↦ (ρ_rec n).1
    have hρ_succ : ∀ n, (ρ (n + 1)).1 = fnAdd (ρ n).1 (ψ (n + 1)).1 := fun _ ↦ rfl
    have hgk_nonneg : ∀ k, 0 ≤ g (k + 1) := fun k ↦
      (zero_fnAdd (0 : X → EReal)).symm.le.trans
        (fnAdd_mono (fun _ ↦ le_sup_right) (infIndicator_nonneg _))
    have hρ_mono : Monotone fun n ↦ (ρ n).1 := monotone_nat_of_le_succ fun n ↦ by
      rw [hρ_succ]
      calc (ρ n).1 = fnAdd (ρ n).1 0 := (fnAdd_zero _).symm
        _ ≤ fnAdd (ρ n).1 (ψ (n + 1)).1 :=
            fnAdd_mono le_rfl ((hgk_nonneg n).trans (hg_le_ψ (n + 1)))
    have hρ_nbot : ∀ n t, (ρ n).1 t ≠ ⊥ := fun n t h ↦ by
      have hle := (ρ_rec n).2.2.1.le_limit 0 t
      exact (ρ_rec n).2.2.2 t (le_bot_iff.mp (hle.trans_eq h))
    have hρ_inv : ∀ n t,
        ((∃ j ≤ n, fnAbs (u j).1 t = ⊤) → (ρ n).1 t = ⊤) ∧
        ((∀ j ≤ n, fnAbs (u j).1 t ≠ ⊤) → (u n).1 t ≤ (ρ n).1 t) := by
      intro n; induction n with
      | zero =>
        intro t; refine ⟨?_, fun hall ↦ ?_⟩
        · rintro ⟨j, hj, hjt⟩; obtain rfl := Nat.le_zero.mp hj
          have hg0t : g 0 t = ⊤ := by
            dsimp only [g]
            rw [fnAdd_apply, infIndicator_of_eq_top hjt]
            exact erealAdd_eq_top_of_ne_bot (finPart_ne_bot _ t) (by decide) (.inr rfl)
          exact top_le_iff.mp (hg0t ▸ hg_le_ψ 0 t)
        · have hnt := hall 0 le_rfl
          have hg0t : g 0 t = (u 0).1 t := by
            dsimp only [g]
            rw [fnAdd_apply, infIndicator_of_ne_top hnt, erealAdd_zero,
              finPart_apply_eq_coe, coe_toReal_of_fnAbs_ne_top hnt]
          exact hg0t ▸ hg_le_ψ 0 t
      | succ n ih =>
        intro t
        have hψ_nb : (ψ (n + 1)).1 t ≠ ⊥ := fun hb ↦
          not_le_of_gt (EReal.bot_lt_coe 0)
            ((hgk_nonneg n t).trans ((hg_le_ψ (n + 1) t).trans_eq hb))
        refine ⟨?_, fun hall ↦ ?_⟩
        · rintro ⟨j, hj, hjt⟩
          rw [hρ_succ, fnAdd_apply]
          rcases Nat.of_le_succ hj with hjn | rfl
          · exact erealAdd_eq_top_of_ne_bot (hρ_nbot n t) hψ_nb (.inl ((ih t).1 ⟨j, hjn, hjt⟩))
          · have hd_nb : d n t ≠ ⊥ := fun hb ↦
              not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ (le_sup_right : 0 ≤ d n t))
            have hg1t : g (n + 1) t = ⊤ := by
              dsimp only [g]; rw [fnAdd_apply, infIndicator_of_eq_top hjt]
              exact erealAdd_eq_top_of_ne_bot hd_nb (by decide) (.inr rfl)
            exact erealAdd_eq_top_of_ne_bot (hρ_nbot n t) hψ_nb
              (.inr (top_le_iff.mp (hg1t ▸ hg_le_ψ (n + 1) t)))
        · have hc0 := coe_toReal_of_fnAbs_ne_top (hall n (Nat.le_succ n))
          have hc1 := coe_toReal_of_fnAbs_ne_top (hall (n + 1) le_rfl)
          have hle_r : ((u n).1 t).toReal ≤ ((u (n + 1)).1 t).toReal :=
            EReal.coe_le_coe_iff.mp (hc0.symm ▸ hc1.symm ▸ hu.1 (Nat.le_succ n) t)
          have hg1t : g (n + 1) t =
              ((((u (n + 1)).1 t).toReal - ((u n).1 t).toReal : ℝ) : EReal) := by
            dsimp only [g, d]
            rw [fnAdd_apply, infIndicator_of_ne_top (hall (n + 1) le_rfl), erealAdd_zero,
              Pi.sup_apply, fnSub_apply, finPart_apply_eq_coe, finPart_apply_eq_coe,
              erealSub_coe_coe, Pi.zero_apply, ← EReal.coe_zero, ← ereal_coe_max,
              max_eq_left (sub_nonneg.mpr hle_r)]
          have hprev := (ih t).2 fun j hj ↦ hall j (hj.trans (Nat.le_succ n))
          rw [hρ_succ, fnAdd_apply]
          calc (u (n + 1)).1 t
              = erealAdd ((u n).1 t) (g (n + 1) t) := by
                  rw [← hc0, ← hc1, hg1t, erealAdd_coe_coe]; congr 1; ring
            _ ≤ erealAdd ((ρ n).1 t) ((ψ (n + 1)).1 t) :=
                  erealAdd_le_erealAdd hprev (hg_le_ψ (n + 1) t)
    have hu_le_ρ : ∀ n, (u n).1 ≤ (ρ n).1 := fun n t ↦ by
      by_cases hex : ∃ j ≤ n, fnAbs (u j).1 t = ⊤
      · exact ((hρ_inv n t).1 hex) ▸ le_top
      · push Not at hex; exact (hρ_inv n t).2 hex
    have hIρ_le : ∀ n, seqIntegral I (ρ n) ≤
        ((daniellIntegral I (u n) + ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1) : ℝ) : EReal) := by
      intro n; induction n with
      | zero => simpa [ρ, ρ_rec, (hg_int 0).2] using hIψ 0
      | succ n ih =>
        obtain ⟨_, hIadd⟩ := seqIntegral_fnAdd_of_ne_bot hT₀ hI
          (ρ_rec n).2.2.1 (hv (n + 1)) (ρ_rec n).2.2.2 (hvb (n + 1))
        calc seqIntegral I (ρ (n + 1))
            = seqIntegral I (ρ n) + seqIntegral I (ψ (n + 1)) := hIadd
          _ ≤ ((daniellIntegral I (u n) +
                  ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1) : ℝ) : EReal) +
                ((daniellIntegral I ⟨g (n + 1), (hg_int (n + 1)).1⟩ +
                  ε / 2 ^ (n + 2) : ℝ) : EReal) := add_le_add ih (hIψ (n + 1))
          _ = ((daniellIntegral I (u (n + 1)) +
                ∑ k ∈ Finset.range (n + 2), ε / 2 ^ (k + 1) : ℝ) : EReal) := by
              rw [← EReal.coe_add, (hg_int (n + 1)).2,
                Finset.sum_range_succ _ (n + 1)]; congr 1; ring
    let ρ_lim : X → EReal := ⨆ n, (ρ n).1
    obtain ⟨hρ_mem, hρ_sup, _⟩ := lemma_incr_closed hT₀ hI ρ
      (tendstoInc_iff_iSup_eq.mpr ⟨hρ_mono, rfl⟩)
    have hx_le_ρ : x ≤ ρ_lim := by
      obtain ⟨_, rfl⟩ := tendstoInc_iff_iSup_eq.mp hu
      exact iSup_le fun n ↦ (hu_le_ρ n).trans (le_iSup (fun k ↦ (ρ k).1) n)
    calc upperIntegral I x ≤ seqIntegral I ⟨ρ_lim, hρ_mem⟩ :=
          upperIntegral_le_seqIntegral I ⟨ρ_lim, hρ_mem⟩ hx_le_ρ
      _ = ⨆ n, seqIntegral I (ρ n) := hρ_sup
      _ ≤ (r : EReal) := iSup_le fun n ↦ (hIρ_le n).trans (by
          rw [EReal.coe_le_coe_iff, ← hr_eq]
          linarith [hL_ge n, geom_half_sum_le ε hε.le n])
  obtain ⟨hx, hIx⟩ := mem_integrableClass_of_eq_coe hl hu_Ur
    (lowerIntegral_le_upperIntegral hT₀ hI x)
  exact ⟨hx, hIx ▸ hL_tendsto⟩

/-- Limit-value form of the Monotone Convergence Theorem when `∫ u_n → L` in `ℝ`. -/
theorem daniellIntegral_tendsto_of_inc_of_tendsto (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} {L : ℝ} (u : ℕ → integrableClass I)
    (hu : TendstoInc (fun n ↦ (u n).1) x)
    (hL : Tendsto (fun n ↦ daniellIntegral I (u n)) atTop (𝓝 L)) :
    ∃ hx : x ∈ integrableClass I, daniellIntegral I ⟨x, hx⟩ = L := by
  obtain ⟨hx, hlim⟩ := daniellIntegral_tendsto_of_inc hT₀ hI u hu hL.bddAbove_range
  exact ⟨hx, tendsto_nhds_unique hlim hL⟩

/-- Every element `φ ∈ T₁` with `I₁ φ ≠ ⊤` belongs to `ℒ` with `(∫ φ : EReal) = I₁ φ`. -/
theorem mem_integrableClass_of_mem_seqIncClass_of_ne_top (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (φ : seqIncClass T₀) (hφ : seqIntegral I φ ≠ ⊤) :
    ∃ hm : φ.1 ∈ integrableClass I, (daniellIntegral I ⟨φ.1, hm⟩ : EReal) = seqIntegral I φ := by
  let u₀ := (mem_seqIncClass_iff.mp φ.2).choose
  have hu₀ : TendstoInc (fun n ↦ (u₀ n).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
  set r := (seqIntegral I φ).toReal
  have hr : (r : EReal) = seqIntegral I φ := EReal.coe_toReal hφ (seqIntegral_ne_bot I φ)
  let u : ℕ → integrableClass I := fun n ↦ ⟨(u₀ n).1, subset_integrableClass hT₀ hI (u₀ n).2⟩
  have hIu : (fun n ↦ daniellIntegral I (u n)) = fun n ↦ I (u₀ n) :=
    funext fun n ↦ daniellIntegral_of_mem hT₀ hI (u₀ n)
  have hlim : Tendsto (fun n ↦ daniellIntegral I (u n)) atTop (𝓝 r) := by
    rw [hIu, ← EReal.tendsto_coe, hr]; exact tendsto_seqIntegral hT₀ hI φ u₀ hu₀
  obtain ⟨hm, hIm⟩ := daniellIntegral_tendsto_of_inc_of_tendsto hT₀ hI u hu₀ hlim
  exact ⟨hm, hIm ▸ hr⟩

/-- Monotone Convergence Theorem for decreasing sequences in `ℒ`. -/
theorem daniellIntegral_tendsto_of_dec (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} (u : ℕ → integrableClass I)
    (hu : TendstoDec (fun n ↦ (u n).1) x)
    (hbdd : BddBelow (range fun n ↦ daniellIntegral I (u n))) :
    ∃ hx : x ∈ integrableClass I,
      Tendsto (fun n ↦ daniellIntegral I (u n)) atTop (𝓝 (daniellIntegral I ⟨x, hx⟩)) := by
  obtain ⟨B, hB⟩ := hbdd
  let nu : ℕ → integrableClass I := fun n ↦ ⟨-(u n).1, integrableClass_neg_mem (u n).2⟩
  have hnu_bdd : BddAbove (range fun n ↦ daniellIntegral I (nu n)) := by
    refine ⟨-B, ?_⟩; rintro _ ⟨n, rfl⟩
    change daniellIntegral I ⟨-(u n).1, integrableClass_neg_mem (u n).2⟩ ≤ -B
    rw [daniellIntegral_neg (u n)]; linarith [hB ⟨n, rfl⟩]
  obtain ⟨hnx, hnlim⟩ := daniellIntegral_tendsto_of_inc hT₀ hI nu hu.neg hnu_bdd
  have hx : x ∈ integrableClass I := neg_neg x ▸ integrableClass_neg_mem hnx
  refine ⟨hx, ?_⟩
  have hneg := hnlim.neg
  have heq1 : (fun n ↦ -daniellIntegral I (nu n)) = fun n ↦ daniellIntegral I (u n) :=
    funext fun n ↦ by dsimp [nu]; rw [daniellIntegral_neg (u n), neg_neg]
  have heq2 : -daniellIntegral I ⟨-x, hnx⟩ = daniellIntegral I ⟨x, hx⟩ := by
    let nx : integrableClass I := ⟨-x, hnx⟩
    have hsub : (⟨x, hx⟩ : integrableClass I) = ⟨-nx.1, integrableClass_neg_mem nx.2⟩ :=
      Subtype.ext (neg_neg x).symm
    rw [hsub, daniellIntegral_neg nx]
  rwa [heq1, heq2] at hneg

/-- The Daniell integral `∫ : ℒ → ℝ` is itself an `I`-integral on the extended
vector lattice `ℒ`. -/
theorem isIIntegral_daniellIntegral (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) :
    IsIIntegral (integrableClass I) (daniellIntegral I) where
  map_linComb := daniellIntegral_linComb hT₀ hI
  tendsto_zero_of_dec := fun u hu ↦ by
    have hbdd : BddBelow (range fun n ↦ daniellIntegral I (u n)) := by
      refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩
      exact daniellIntegral_nonneg hT₀ hI (u n) (hu.limit_le n)
    obtain ⟨h0, hlim⟩ := daniellIntegral_tendsto_of_dec hT₀ hI u hu hbdd
    have h0eq : daniellIntegral I ⟨0, h0⟩ = 0 := by
      rw [show (⟨0, h0⟩ : integrableClass I) =
        ⟨0, subset_integrableClass hT₀ hI hT₀.zero_mem⟩ from rfl, daniellIntegral_zero hT₀ hI]
    rwa [h0eq] at hlim
  nonneg := daniellIntegral_nonneg hT₀ hI

end MonotoneConvergence

end Papers.arxiv_2211_14964
