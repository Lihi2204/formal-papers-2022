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
public import PaperLib.Dynamics.Topological.StretchingAlongPaths
public import PaperLib.Topology.Connected.Continuum
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Ideal Smale Horseshoe Dyadic Construction and Bernoulli Shift Conjugacy

Dyadic vertical and horizontal strip hierarchy, iterated invariant squares, Cantor continuum
limits, and explicit topological conjugacy to the two-sided Bernoulli full shift on two symbols
(`\label{appendix}`, `\eqref{iii.26}`–`\eqref{iii.36}` of `arXiv:2212.11280v1`, `LG-MH-Z4.tex`),
together with a concrete piecewise-linear horseshoe instantiation on `[0, 1]^2`. Note: in the
source formula preceding `\eqref{iii.36}`, `\Phi` appears as a typographical slip for `\Phi^{-1}`
(corrected in the expanded right-hand side and in `\eqref{iii.31}`).

## Main declarations
- `bernoulliShift2`: two-sided full shift homeomorphism on `ℤ → A`.
- `vertStrip`, `horizStrip`, `horseSquare`: dyadic vertical strips `V_{v_m}`, horizontal strips
  `H_{h_m}`, and invariant squares `Q_{\Sigma_m}`.
- `vertFiber`, `horizFiber`, `horseshoeInvariant`: limiting Cantor continua `V_{s_v}`, `H_{s_h}`,
  and invariant set `Λ`.
- `idealHorseshoe_topologicalConjugacy`: explicit topological conjugacy `↥Λ ≃ₜ (ℤ → Fin 2)`
  intertwining `Φ` with `bernoulliShift2 (Fin 2)`.
- `smaleTentHomeo`, `smaleHorseshoe_conjugacy`: concrete piecewise-linear Smale horseshoe
  instantiating all hypotheses on `[0, 1] × [0, 1]`.

## Source correspondence
- `arXiv:2212.11280v1`, `LG-MH-Z4.tex` (`\label{sec3.3}`, `\eqref{iii.26}`–`\eqref{iii.36}`).

## Formalization Notes
None (the typographical `\Phi` vs `\Phi^{-1}` slip preceding `\eqref{iii.36}` is immediately
followed by its corrected `\Phi^{-1}` expansion). -/

public section
namespace Papers.arxiv_2212_11280
open Dynamics Function Set Topology

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | n + 2 => exact absurd hv (by omega)

/-! ### 1. Two-Sided Bernoulli Shift and Dyadic Strip Hierarchy -/

section DyadicStrips

/-- Two-sided Bernoulli full shift homeomorphism `s ↦ (i ↦ s (i + 1))` on `ℤ → A`. -/
def bernoulliShift2 (A : Type*) [TopologicalSpace A] : (ℤ → A) ≃ₜ (ℤ → A) where
  toFun s i := s (i + 1)
  invFun s i := s (i - 1)
  left_inv s := funext fun i ↦ congrArg s (sub_add_cancel i 1)
  right_inv s := funext fun i ↦ congrArg s (add_sub_cancel_right i 1)
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (i + 1)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (i - 1)

theorem bernoulliShift2_def (A : Type*) [TopologicalSpace A] (s : ℤ → A) (i : ℤ) :
    bernoulliShift2 A s i = s (i + 1) := by rfl

@[simp, grind =] theorem bernoulliShift2_apply (A : Type*) [TopologicalSpace A]
    (s : ℤ → A) (i : ℤ) : bernoulliShift2 A s i = s (i + 1) := by rfl

@[simp, grind =] theorem bernoulliShift2_symm_apply (A : Type*) [TopologicalSpace A]
    (s : ℤ → A) (i : ℤ) : (bernoulliShift2 A).symm s i = s (i - 1) := by rfl

theorem bernoulliShift2_zpow_apply (A : Type*) [TopologicalSpace A] (k : ℤ)
    (s : ℤ → A) (i : ℤ) : ((bernoulliShift2 A ^ k) s) i = s (i + k) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply,
      bernoulliShift2_apply, ih, add_assoc]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
      Homeomorph.inv_apply, bernoulliShift2_symm_apply, ih]
    exact congrArg s (by ring)

/-- Recursive dyadic vertical strips `V_{v_m}` (`\eqref{iii.29}`, `\eqref{iii.35}`):
`V_{(s_{-m}, ..., s_{-1})} = Φ '' V_{(s_{-m}, ..., s_{-2})} ∩ V_{s_{-1}}`. -/
def vertStrip {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (V : Fin 2 → Set X) :
    (m : ℕ) → (Fin m → Fin 2) → Set X
  | 0, _ => univ
  | n + 1, v => Φ '' vertStrip Φ V n (Fin.init v) ∩ V (v (Fin.last n))

/-- Recursive dyadic horizontal strips `H_{h_m}` (`\eqref{iii.31}`, `\eqref{iii.36}`):
`H_{(s_0, ..., s_{m-1})} = Φ⁻¹ '' H_{(s_1, ..., s_{m-1})} ∩ H_{s_0}`. -/
def horizStrip {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H : Fin 2 → Set X) :
    (m : ℕ) → (Fin m → Fin 2) → Set X
  | 0, _ => univ
  | n + 1, h => Φ.symm '' horizStrip Φ H n (Fin.tail h) ∩ H (h 0)

/-- Dyadic invariant square `Q_{\Sigma_m} = V_{v_m} ∩ H_{h_m}` (`\eqref{iii.33}`). -/
def horseSquare {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H V : Fin 2 → Set X)
    (m : ℕ) (σ : Fin (2 * m) → Fin 2) : Set X :=
  vertStrip Φ V m (fun k ↦ σ ⟨k.1, by omega⟩) ∩
    horizStrip Φ H m (fun k ↦ σ ⟨m + k.1, by omega⟩)

theorem vertStrip_zero {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (V : Fin 2 → Set X)
    (v : Fin 0 → Fin 2) : vertStrip Φ V 0 v = univ := by rfl

theorem vertStrip_succ {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (V : Fin 2 → Set X)
    (n : ℕ) (v : Fin (n + 1) → Fin 2) :
    vertStrip Φ V (n + 1) v = Φ '' vertStrip Φ V n (Fin.init v) ∩ V (v (Fin.last n)) := by rfl

theorem vertStrip_one {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (V : Fin 2 → Set X)
    (v : Fin 1 → Fin 2) : vertStrip Φ V 1 v = V (v 0) := by
  rw [vertStrip_succ, vertStrip_zero, image_univ, Φ.surjective.range_eq, univ_inter]; rfl

theorem vertStrip_two {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (V : Fin 2 → Set X)
    (i j : Fin 2) : vertStrip Φ V 2 ![i, j] = Φ '' V i ∩ V j := by
  have hi : Fin.init ![i, j] = ![i] := funext fun ⟨k, hk⟩ ↦ match k with | 0 => rfl
  rw [vertStrip_succ, hi, vertStrip_one]; rfl

theorem horizStrip_zero {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H : Fin 2 → Set X)
    (h : Fin 0 → Fin 2) : horizStrip Φ H 0 h = univ := by rfl

theorem horizStrip_succ {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H : Fin 2 → Set X)
    (n : ℕ) (h : Fin (n + 1) → Fin 2) :
    horizStrip Φ H (n + 1) h = Φ.symm '' horizStrip Φ H n (Fin.tail h) ∩ H (h 0) := by rfl

theorem horizStrip_one {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H : Fin 2 → Set X)
    (h : Fin 1 → Fin 2) : horizStrip Φ H 1 h = H (h 0) := by
  rw [horizStrip_succ, horizStrip_zero, image_univ, Φ.symm.surjective.range_eq, univ_inter]

theorem horizStrip_two {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H : Fin 2 → Set X)
    (i j : Fin 2) : horizStrip Φ H 2 ![i, j] = Φ.symm '' H j ∩ H i := by
  have hj : Fin.tail ![i, j] = ![j] := funext fun ⟨k, hk⟩ ↦ match k with | 0 => rfl
  rw [horizStrip_succ, hj, horizStrip_one]; rfl

theorem horseSquare_def {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H V : Fin 2 → Set X)
    (m : ℕ) (σ : Fin (2 * m) → Fin 2) :
    horseSquare Φ H V m σ = vertStrip Φ V m (fun k ↦ σ ⟨k.1, by omega⟩) ∩
      horizStrip Φ H m (fun k ↦ σ ⟨m + k.1, by omega⟩) := by rfl

theorem horseSquare_one {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H V : Fin 2 → Set X)
    (i j : Fin 2) : horseSquare Φ H V 1 ![i, j] = V i ∩ H j := by
  have h1 : (fun k : Fin 1 ↦ ![i, j] ⟨k.1, by omega⟩) = ![i] :=
    funext fun ⟨k, hk⟩ ↦ match k with | 0 => rfl
  have h2 : (fun k : Fin 1 ↦ ![i, j] ⟨1 + k.1, by omega⟩) = ![j] :=
    funext fun ⟨k, hk⟩ ↦ match k with | 0 => rfl
  rw [horseSquare_def, h1, h2, vertStrip_one, horizStrip_one]; rfl

theorem horseSquare_two {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H V : Fin 2 → Set X)
    (s_n2 s_n1 s0 s1 : Fin 2) :
    horseSquare Φ H V 2 ![s_n2, s_n1, s0, s1] =
      vertStrip Φ V 2 ![s_n2, s_n1] ∩ horizStrip Φ H 2 ![s0, s1] := by
  have h1 : (fun k : Fin 2 ↦ ![s_n2, s_n1, s0, s1] ⟨k.1, by omega⟩) = ![s_n2, s_n1] :=
    funext fun ⟨k, hk⟩ ↦ match k with | 0 => rfl | 1 => rfl | _ + 2 => absurd hk (by omega)
  have h2 : (fun k : Fin 2 ↦ ![s_n2, s_n1, s0, s1] ⟨2 + k.1, by omega⟩) = ![s0, s1] :=
    funext fun ⟨k, hk⟩ ↦ match k with | 0 => rfl | 1 => rfl | _ + 2 => absurd hk (by omega)
  rw [horseSquare_def, h1, h2]

section StripInclusions

variable {X : Type*} [TopologicalSpace X] {Φ : X ≃ₜ X} {H V : Fin 2 → Set X}

private lemma image_symm_V_eq_H (hHV : ∀ i : Fin 2, Φ '' H i = V i) (i : Fin 2) :
    Φ.symm '' V i = H i := by
  rw [← hHV i, ← image_comp]; simp

/-- Exact dynamical characterization of `vertStrip` (`\eqref{iii.35}`). -/
theorem vertStrip_eq_iInter (hHV : ∀ i : Fin 2, Φ '' H i = V i) (m : ℕ) (v : Fin m → Fin 2) :
    vertStrip Φ V m v = ⋂ k : Fin m, (Φ ^ (-(m : ℤ) + k)) ⁻¹' H (v k) := by
  induction m with
  | zero => simp [vertStrip_zero]
  | succ n ih =>
    rw [vertStrip_succ, ih, Homeomorph.image_eq_preimage_symm]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iInter]
    constructor
    · rintro ⟨hx1, hx2⟩ k
      by_cases hk : k = Fin.last n
      · subst hk
        have hlast : (-((n + 1 : ℕ) : ℤ) + (Fin.last n : Fin (n + 1))) = -1 := by simp
        rw [hlast, zpow_neg_one, Homeomorph.inv_apply, ← image_symm_V_eq_H hHV]
        exact mem_image_of_mem Φ.symm hx2
      · have hklt : k.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦
          hk (Fin.ext h)
        let j : Fin n := ⟨k.1, hklt⟩
        have hj := hx1 j
        rw [← Homeomorph.inv_apply, ← zpow_neg_one, ← Homeomorph.mul_apply, ← zpow_add] at hj
        have hexp : (-(n : ℤ) + j) + (-1 : ℤ) = -((n + 1 : ℕ) : ℤ) + k := by
          dsimp [j]; omega
        have hjv : Fin.init v j = v k := rfl
        rwa [hexp, hjv] at hj
    · intro hx; refine ⟨fun j ↦ ?_, ?_⟩
      · have hj := hx j.castSucc
        have hexp : (-(n : ℤ) + j) + (-1 : ℤ) = -((n + 1 : ℕ) : ℤ) + j.castSucc := by
          simp; omega
        rw [← Homeomorph.inv_apply, ← zpow_neg_one, ← Homeomorph.mul_apply, ← zpow_add, hexp]
        exact hj
      · have hlast := hx (Fin.last n)
        have hexp : (-((n + 1 : ℕ) : ℤ) + (Fin.last n : Fin (n + 1))) = -1 := by simp
        rw [hexp, zpow_neg_one, Homeomorph.inv_apply] at hlast
        exact hHV (v (Fin.last n)) ▸ ⟨Φ.symm x, hlast, Φ.apply_symm_apply x⟩

/-- Exact dynamical characterization of `horizStrip` (`\eqref{iii.36}`). -/
theorem horizStrip_eq_iInter (m : ℕ) (h : Fin m → Fin 2) :
    horizStrip Φ H m h = ⋂ k : Fin m, (Φ ^ (k : ℤ)) ⁻¹' H (h k) := by
  induction m with
  | zero => simp [horizStrip_zero]
  | succ n ih =>
    rw [horizStrip_succ, ih]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iInter]
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx2⟩ k
      by_cases hk : k = 0
      · subst hk; simpa using hx2
      · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
        let j : Fin n := ⟨k.1 - 1, by omega⟩
        have hy_eq : Φ x = y := by rw [← hyx, Φ.apply_symm_apply]
        have hj := (mem_iInter.mp hy) j
        have hexp : (j : ℤ) + 1 = (k : ℤ) := by dsimp [j]; omega
        have hjh : Fin.tail h j = h k := by
          dsimp [Fin.tail, j]; congr 1; ext; dsimp; omega
        have hj' : (Φ ^ ((j : ℤ) + 1)) x ∈ H (Fin.tail h j) := by
          rw [zpow_add, zpow_one, Homeomorph.mul_apply, hy_eq]
          exact hj
        rwa [hexp, hjh] at hj'
    · intro hx; refine ⟨⟨Φ x, mem_iInter.mpr fun j ↦ ?_, Φ.symm_apply_apply x⟩, ?_⟩
      · have hj := hx j.succ
        have hexp : ((j.succ : Fin (n + 1)) : ℤ) = (j : ℤ) + 1 := by simp [Fin.val_succ]
        rw [hexp, zpow_add, zpow_one, Homeomorph.mul_apply] at hj
        exact hj
      · simpa using hx 0

/-- Exact dynamical characterization of `horseSquare` (`\eqref{iii.28}`, `\eqref{iii.34}`). -/
theorem horseSquare_eq_iInter (hHV : ∀ i : Fin 2, Φ '' H i = V i)
    (m : ℕ) (σ : Fin (2 * m) → Fin 2) :
    horseSquare Φ H V m σ = ⋂ k : Fin (2 * m), (Φ ^ (-(m : ℤ) + k)) ⁻¹' H (σ k) := by
  rw [horseSquare_def, vertStrip_eq_iInter hHV, horizStrip_eq_iInter]
  ext x; simp only [mem_inter_iff, mem_iInter, mem_preimage]; constructor
  · rintro ⟨hv, hh⟩ k
    by_cases hk : k.1 < m
    · exact hv ⟨k.1, hk⟩
    · have hk' : k.1 - m < m := by omega
      have heq : (⟨m + (k.1 - m), by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp; omega)
      have hsub := hh ⟨k.1 - m, hk'⟩
      rw [show ((⟨k.1 - m, hk'⟩ : Fin m) : ℤ) = -(m : ℤ) + k by dsimp; omega] at hsub
      simpa [heq] using hsub
  · intro hx; refine ⟨fun k ↦ hx ⟨k.1, by omega⟩, fun k ↦ ?_⟩
    have h := hx ⟨m + k.1, by omega⟩
    rw [show -(m : ℤ) + ((⟨m + k.1, by omega⟩ : Fin (2 * m)) : ℤ) = (k : ℤ) by dsimp; omega] at h
    exact h

/-- Invariant itinerary inclusion (`\eqref{iii.35}`): `(Φ ^ κ) '' vertStrip Φ V m v ⊆ H (v ...)`. -/
theorem vertStrip_image_zpow_subset (hHV : ∀ i : Fin 2, Φ '' H i = V i) (m : ℕ)
    (v : Fin m → Fin 2) {κ : ℤ} (hlo : -(m : ℤ) ≤ κ) (hhi : κ < 0) :
    (Φ ^ κ) '' vertStrip Φ V m v ⊆ H (v ⟨(κ + m).toNat, by omega⟩) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [vertStrip_eq_iInter hHV, mem_iInter] at hx
  have h := hx ⟨(κ + m).toNat, by omega⟩
  have heq : -(m : ℤ) + ((⟨(κ + m).toNat, by omega⟩ : Fin m) : ℤ) = κ := by dsimp; omega
  rwa [mem_preimage, heq] at h

/-- Invariant itinerary inclusion (`\eqref{iii.36}`): `(Φ ^ κ) '' horizStrip Φ H m h ⊆ H (...)`. -/
theorem horizStrip_image_zpow_subset (m : ℕ) (h : Fin m → Fin 2) {κ : ℤ}
    (hlo : 0 ≤ κ) (hhi : κ < m) :
    (Φ ^ κ) '' horizStrip Φ H m h ⊆ H (h ⟨κ.toNat, by omega⟩) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [horizStrip_eq_iInter, mem_iInter] at hx
  have hh := hx ⟨κ.toNat, by omega⟩
  have heq : ((⟨κ.toNat, by omega⟩ : Fin m) : ℤ) = κ := by dsimp; omega
  rwa [mem_preimage, heq] at hh

/-- Master square inclusion (`\eqref{iii.28}`, `\eqref{iii.34}`): for all `-m ≤ κ < m`,
`(Φ ^ κ) '' horseSquare Φ H V m σ ⊆ H (σ ⟨(κ + m).toNat, ...⟩)`. -/
theorem horseSquare_image_zpow_subset (hHV : ∀ i : Fin 2, Φ '' H i = V i)
    (m : ℕ) (σ : Fin (2 * m) → Fin 2) {κ : ℤ} (hlo : -(m : ℤ) ≤ κ) (hhi : κ < m) :
    (Φ ^ κ) '' horseSquare Φ H V m σ ⊆ H (σ ⟨(κ + m).toNat, by omega⟩) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [horseSquare_eq_iInter hHV, mem_iInter] at hx
  have hs := hx ⟨(κ + m).toNat, by omega⟩
  have heq : -(m : ℤ) + ((⟨(κ + m).toNat, by omega⟩ : Fin (2 * m)) : ℤ) = κ := by dsimp; omega
  rwa [mem_preimage, heq] at hs

theorem vertStrip_two_image_neg_one (hHV : ∀ i : Fin 2, Φ '' H i = V i) (i j : Fin 2) :
    (Φ ^ (-1 : ℤ)) '' vertStrip Φ V 2 ![i, j] ⊆ H j := by
  simpa using vertStrip_image_zpow_subset hHV 2 ![i, j] (κ := -1) (by omega) (by omega)

theorem vertStrip_two_image_neg_two (hHV : ∀ i : Fin 2, Φ '' H i = V i) (i j : Fin 2) :
    (Φ ^ (-2 : ℤ)) '' vertStrip Φ V 2 ![i, j] ⊆ H i := by
  simpa using vertStrip_image_zpow_subset hHV 2 ![i, j] (κ := -2) (by omega) (by omega)

theorem horizStrip_two_subset (i j : Fin 2) : horizStrip Φ H 2 ![i, j] ⊆ H i := by
  rw [horizStrip_two]; exact inter_subset_right

theorem horizStrip_two_image_one (i j : Fin 2) :
    (⇑Φ) '' horizStrip Φ H 2 ![i, j] ⊆ H j := by
  simpa using horizStrip_image_zpow_subset 2 ![i, j] (κ := 1) (by omega) (by omega)

end StripInclusions

end DyadicStrips

/-! ### 2. Limiting Continua, Invariant Set `Λ`, and Bernoulli Conjugacy -/

section HorseshoeConjugacy

/-- Past dyadic prefix `(s_{-m}, ..., s_{-1})` of length `m` extracted from `s : ℤ → Fin 2`. -/
def vertWord (s : ℤ → Fin 2) (m : ℕ) : Fin m → Fin 2 := fun k ↦ s (-(m : ℤ) + k)

/-- Future dyadic prefix `(s_0, ..., s_{m-1})` of length `m` extracted from `s : ℤ → Fin 2`. -/
def horizWord (s : ℤ → Fin 2) (m : ℕ) : Fin m → Fin 2 := fun k ↦ s (k : ℤ)

/-- Two-sided dyadic block `(s_{-m}, ..., s_{-1}, s_0, ..., s_{m-1})` of length `2 * m`. -/
def bilatWord (s : ℤ → Fin 2) (m : ℕ) : Fin (2 * m) → Fin 2 := fun k ↦ s (-(m : ℤ) + k)

/-- Limiting vertical fiber `V_{s_v} = ⋂ m, V_{(s_{-(m+1)}, ..., s_{-1})}`. -/
def vertFiber {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (V : Fin 2 → Set X)
    (s : ℤ → Fin 2) : Set X :=
  ⋂ m : ℕ, vertStrip Φ V (m + 1) (vertWord s (m + 1))

/-- Limiting horizontal fiber `H_{s_h} = ⋂ m, H_{(s_0, ..., s_m)}`. -/
def horizFiber {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H : Fin 2 → Set X)
    (s : ℤ → Fin 2) : Set X :=
  ⋂ m : ℕ, horizStrip Φ H (m + 1) (horizWord s (m + 1))

/-- Maximal invariant set `Λ = ⋂ k : ℤ, (Φ ^ k) ⁻¹' (H 0 ∪ H 1)` inside `H 0 ∪ H 1`. -/
def horseshoeInvariant {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X)
    (H : Fin 2 → Set X) : Set X :=
  ⋂ k : ℤ, (Φ ^ k) ⁻¹' (H 0 ∪ H 1)

theorem mem_horseshoeInvariant_iff {X : Type*} [TopologicalSpace X] {Φ : X ≃ₜ X}
    {H : Fin 2 → Set X} {z : X} :
    z ∈ horseshoeInvariant Φ H ↔ ∀ k : ℤ, (Φ ^ k) z ∈ H 0 ∪ H 1 := by
  simp [horseshoeInvariant]

/-- Exact `Φ`-invariance of `horseshoeInvariant Φ H`. -/
theorem image_horseshoeInvariant {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X)
    (H : Fin 2 → Set X) :
    Φ '' horseshoeInvariant Φ H = horseshoeInvariant Φ H := by
  ext y; simp only [mem_image, mem_horseshoeInvariant_iff]; constructor
  · rintro ⟨x, hx, rfl⟩ k
    simpa [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply] using hx (k + 1)
  · intro hy; refine ⟨Φ.symm y, fun k ↦ ?_, Φ.apply_symm_apply y⟩
    have h := hy (k - 1)
    simpa [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Homeomorph.mul_apply,
      Homeomorph.inv_apply] using h

/-- Restriction of `Φ` to the compact invariant set `Λ`. -/
def horseshoeInvariantHomeo {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (H : Fin 2 → Set X) :
    ↥(horseshoeInvariant Φ H) ≃ₜ ↥(horseshoeInvariant Φ H) where
  toFun z := ⟨Φ z.1,
    Eq.mp (congrArg (Φ z.1 ∈ ·) (image_horseshoeInvariant Φ H)) (mem_image_of_mem Φ z.2)⟩
  invFun z := ⟨Φ.symm z.1, by
    have hz : z.1 ∈ Φ '' horseshoeInvariant Φ H := by
      rw [image_horseshoeInvariant]; exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    rwa [← hwz, Φ.symm_apply_apply]⟩
  left_inv z := Subtype.ext (Φ.symm_apply_apply z.1)
  right_inv z := Subtype.ext (Φ.apply_symm_apply z.1)
  continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =] theorem coe_horseshoeInvariantHomeo_apply {X : Type*} [TopologicalSpace X]
    (Φ : X ≃ₜ X) (H : Fin 2 → Set X) (z : ↥(horseshoeInvariant Φ H)) :
    (horseshoeInvariantHomeo Φ H z : X) = Φ z.1 := by rfl

@[simp, grind =] theorem coe_horseshoeInvariantHomeo_symm_apply {X : Type*} [TopologicalSpace X]
    (Φ : X ≃ₜ X) (H : Fin 2 → Set X) (z : ↥(horseshoeInvariant Φ H)) :
    ((horseshoeInvariantHomeo Φ H).symm z : X) = Φ.symm z.1 := by rfl

private lemma bilatWord_fst (s : ℤ → Fin 2) (m : ℕ) :
    (fun k : Fin m ↦ bilatWord s m ⟨k.1, by omega⟩) = vertWord s m := by
  funext k; rfl

private lemma bilatWord_snd (s : ℤ → Fin 2) (m : ℕ) :
    (fun k : Fin m ↦ bilatWord s m ⟨m + k.1, by omega⟩) = horizWord s m := by
  funext k; simp only [bilatWord, horizWord]; congr 1; dsimp; omega

private lemma horseSquare_bilatWord {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X)
    (H V : Fin 2 → Set X) (s : ℤ → Fin 2) (m : ℕ) :
    horseSquare Φ H V m (bilatWord s m) =
      vertStrip Φ V m (vertWord s m) ∩ horizStrip Φ H m (horizWord s m) := by
  rw [horseSquare_def, bilatWord_fst, bilatWord_snd]

section GeneralConjugacy

variable {X : Type*} [TopologicalSpace X] [T2Space X] {Φ : X ≃ₜ X} {H V : Fin 2 → Set X}
  (hHc : ∀ i : Fin 2, IsCompact (H i)) (hHd : Disjoint (H 0) (H 1))
  (hHV : ∀ i : Fin 2, Φ '' H i = V i)

private lemma isCompact_vertStrip (hHV' : ∀ i, Φ '' H i = V i) (hHc' : ∀ i, IsCompact (H i))
    (m : ℕ) (v : Fin (m + 1) → Fin 2) : IsCompact (vertStrip Φ V (m + 1) v) := by
  rw [vertStrip_eq_iInter hHV']
  let k0 : Fin (m + 1) := Fin.last m
  have h0 : IsCompact ((Φ ^ (-(m + 1 : ℤ) + k0)) ⁻¹' H (v k0)) :=
    (Φ ^ (-(m + 1 : ℤ) + k0)).isClosedEmbedding.isCompact_preimage (hHc' _)
  exact h0.of_isClosed_subset
    (isClosed_iInter fun k ↦ (hHc' (v k)).isClosed.preimage (Φ ^ (-(m + 1 : ℤ) + k)).continuous)
    (iInter_subset _ k0)

private lemma isCompact_horizStrip (hHc' : ∀ i, IsCompact (H i))
    (m : ℕ) (h : Fin (m + 1) → Fin 2) : IsCompact (horizStrip Φ H (m + 1) h) := by
  rw [horizStrip_eq_iInter]
  have h0 : IsCompact ((Φ ^ (0 : ℤ)) ⁻¹' H (h 0)) := by simpa using hHc' (h 0)
  exact h0.of_isClosed_subset
    (isClosed_iInter fun k ↦ (hHc' (h k)).isClosed.preimage (Φ ^ (k : ℤ)).continuous)
    (iInter_subset _ 0)

omit [T2Space X] in
private lemma vertWord_antitone (hHV' : ∀ i, Φ '' H i = V i) (s : ℤ → Fin 2) :
    Antitone (fun m : ℕ ↦ vertStrip Φ V (m + 1) (vertWord s (m + 1))) :=
  antitone_nat_of_succ_le fun m x hx ↦ by
    rw [vertStrip_eq_iInter hHV', mem_iInter] at hx ⊢
    intro k
    have hk := hx ⟨k.1 + 1, by omega⟩
    have hexp : -((m + 1 + 1 : ℕ) : ℤ) + ((⟨k.1 + 1, by omega⟩ : Fin (m + 2)) : ℤ) =
        -((m + 1 : ℕ) : ℤ) + k := by
      dsimp; omega
    simp only [vertWord, mem_preimage] at hk ⊢
    rwa [hexp] at hk

omit [T2Space X] in
private lemma horizWord_antitone (s : ℤ → Fin 2) :
    Antitone (fun m : ℕ ↦ horizStrip Φ H (m + 1) (horizWord s (m + 1))) :=
  antitone_nat_of_succ_le fun m x hx ↦ by
    rw [horizStrip_eq_iInter, mem_iInter] at hx ⊢
    intro k; exact hx ⟨k.1, by omega⟩

omit [T2Space X] in
private lemma horseSquare_antitone (hHV' : ∀ i, Φ '' H i = V i) (s : ℤ → Fin 2) :
    Antitone (fun m : ℕ ↦ horseSquare Φ H V (m + 1) (bilatWord s (m + 1))) :=
  antitone_nat_of_succ_le fun m x hx ↦ by
    rw [horseSquare_bilatWord] at hx ⊢
    exact ⟨vertWord_antitone hHV' s (Nat.le_succ m) hx.1,
      horizWord_antitone s (Nat.le_succ m) hx.2⟩

/-- Cantor continuum limit for `vertFiber` (`V_{s_v}`). -/
theorem isContinuum_vertFiber (hHV' : ∀ i, Φ '' H i = V i) (s : ℤ → Fin 2)
    (hconn : ∀ m : ℕ, ∀ v : Fin (m + 1) → Fin 2,
      TopologicalSpace.IsContinuum (vertStrip Φ V (m + 1) v)) :
    TopologicalSpace.IsContinuum (vertFiber Φ V s) :=
  TopologicalSpace.isContinuum_iInter_of_directed
    (fun m ↦ hconn m (vertWord s (m + 1)))
    ((vertWord_antitone hHV' s).directed_ge)

/-- Cantor continuum limit for `horizFiber` (`H_{s_h}`). -/
theorem isContinuum_horizFiber (s : ℤ → Fin 2)
    (hconn : ∀ m : ℕ, ∀ h : Fin (m + 1) → Fin 2,
      TopologicalSpace.IsContinuum (horizStrip Φ H (m + 1) h)) :
    TopologicalSpace.IsContinuum (horizFiber Φ H s) :=
  TopologicalSpace.isContinuum_iInter_of_directed
    (fun m ↦ hconn m (horizWord s (m + 1)))
    ((horizWord_antitone s).directed_ge)

include hHV in
omit [T2Space X] in
/-- Exact coding characterization `V_{s_v} ∩ H_{s_h} = ⋂ k : ℤ, (Φ ^ k) ⁻¹' H (s k)`. -/
theorem vertFiber_inter_horizFiber_eq (s : ℤ → Fin 2) :
    vertFiber Φ V s ∩ horizFiber Φ H s = ⋂ k : ℤ, (Φ ^ k) ⁻¹' H (s k) := by
  ext x; simp only [vertFiber, horizFiber, mem_inter_iff, mem_iInter, mem_preimage]; constructor
  · rintro ⟨hv, hh⟩ k
    rcases lt_or_ge k 0 with hk | hk
    · let m : ℕ := (-k - 1).toNat
      have hv_m := hv m; rw [vertStrip_eq_iInter hHV, mem_iInter] at hv_m
      have h0 := hv_m 0
      have hexp : -((m + 1 : ℕ) : ℤ) + ((0 : Fin (m + 1)) : ℤ) = k := by
        dsimp [m]; omega
      simp only [vertWord, mem_preimage] at h0
      rwa [hexp] at h0
    · let m : ℕ := k.toNat
      have hh_m := hh m; rw [horizStrip_eq_iInter, mem_iInter] at hh_m
      have hm := hh_m (Fin.last m)
      have hexp : ((Fin.last m : Fin (m + 1)) : ℤ) = k := by dsimp [m]; simp; omega
      simp only [horizWord, mem_preimage] at hm
      rwa [hexp] at hm
  · intro hx; refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [vertStrip_eq_iInter hHV, mem_iInter]; intro k; exact hx _
    · rw [horizStrip_eq_iInter, mem_iInter]; intro k; exact hx _

include hHc hHV in
/-- Cantor compactness gives nonemptiness of `V_{s_v} ∩ H_{s_h}` from finite square nonemptiness. -/
theorem nonempty_vertFiber_inter_horizFiber_of_horseSquare
    (hne : ∀ m : ℕ, ∀ σ : Fin (2 * (m + 1)) → Fin 2, (horseSquare Φ H V (m + 1) σ).Nonempty)
    (s : ℤ → Fin 2) : (vertFiber Φ V s ∩ horizFiber Φ H s).Nonempty := by
  let Q_seq : ℕ → Set X := fun m ↦ horseSquare Φ H V (m + 1) (bilatWord s (m + 1))
  have hQ_ne : ∀ m, (Q_seq m).Nonempty := fun m ↦ hne m (bilatWord s (m + 1))
  have hQ_comp : ∀ m, IsCompact (Q_seq m) := fun m ↦ by
    dsimp [Q_seq]; rw [horseSquare_bilatWord]
    exact (isCompact_vertStrip hHV hHc m _).inter (isCompact_horizStrip hHc m _)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Q_seq
    (fun m ↦ horseSquare_antitone hHV s (Nat.le_succ m)) hQ_ne (hQ_comp 0)
    fun m ↦ (hQ_comp m).isClosed
  refine ⟨z, mem_iInter.mpr fun m ↦ ?_, mem_iInter.mpr fun m ↦ ?_⟩
  · have h := mem_iInter.mp hz m
    dsimp [Q_seq] at h; rw [horseSquare_bilatWord] at h; exact h.1
  · have h := mem_iInter.mp hz m
    dsimp [Q_seq] at h; rw [horseSquare_bilatWord] at h; exact h.2

include hHc in
/-- Compactness of `horseshoeInvariant Φ H`. -/
theorem isCompact_horseshoeInvariant : IsCompact (horseshoeInvariant Φ H) :=
  ((hHc 0).union (hHc 1)).of_isClosed_subset
    (isClosed_iInter fun k ↦ ((hHc 0).isClosed.union (hHc 1).isClosed).preimage
      (Φ ^ k).continuous)
    fun x hx ↦ by simpa using (mem_horseshoeInvariant_iff.mp hx 0)

include hHV in
omit [T2Space X] hHc hHd in
/-- Exact union decomposition `Λ = ⋃ s : ℤ → Fin 2, V_{s_v} ∩ H_{s_h}` (`LG-MH-Z4.tex:3434`). -/
theorem horseshoeInvariant_eq_iUnion :
    horseshoeInvariant Φ H = ⋃ s : ℤ → Fin 2, vertFiber Φ V s ∩ horizFiber Φ H s := by
  ext z; rw [mem_horseshoeInvariant_iff, mem_iUnion]; constructor
  · intro hz; classical
    let s : ℤ → Fin 2 := fun k ↦ if (Φ ^ k) z ∈ H 0 then 0 else 1
    refine ⟨s, ?_⟩; rw [vertFiber_inter_horizFiber_eq hHV, mem_iInter]; intro k
    dsimp only [s]; split_ifs with h0
    · exact h0
    · exact (hz k).resolve_left h0
  · rintro ⟨s, hz⟩ k; rw [vertFiber_inter_horizFiber_eq hHV, mem_iInter] at hz
    rcases fin2_eq (s k) with hsk | hsk
    · exact Or.inl (by simpa [hsk] using hz k)
    · exact Or.inr (by simpa [hsk] using hz k)

include hHd hHV in
omit [T2Space X] hHc in
/-- Disjointness of distinct itinerary fibers `V_{s_v} ∩ H_{s_h}` in `Λ`. -/
theorem pairwise_disjoint_horseshoeFibers :
    Pairwise (Disjoint on fun s : ℤ → Fin 2 ↦ vertFiber Φ V s ∩ horizFiber Φ H s) := by
  intro s₁ s₂ hne; dsimp only [onFun]; rw [disjoint_left]; intro z hz₁ hz₂
  rw [vertFiber_inter_horizFiber_eq hHV, mem_iInter] at hz₁ hz₂
  have hex : ∃ k : ℤ, s₁ k ≠ s₂ k := by_contra fun h ↦ hne (funext fun k ↦ by_contra fun hk ↦
    h ⟨k, hk⟩)
  obtain ⟨k, hk⟩ := hex
  rcases fin2_eq (s₁ k) with h1 | h1 <;> rcases fin2_eq (s₂ k) with h2 | h2
  · exact hk (h1.trans h2.symm)
  · exact disjoint_left.mp hHd (by simpa [h1] using hz₁ k) (by simpa [h2] using hz₂ k)
  · exact disjoint_left.mp hHd (by simpa [h2] using hz₂ k) (by simpa [h1] using hz₁ k)
  · exact hk (h1.trans h2.symm)

include hHc hHd hHV in
/-- **Main Ideal Horseshoe Conjugacy Theorem (`\label{appendix}`, `LG-MH-Z4.tex:3431–3439`)**:
under finite square nonemptiness (`Q_{\Sigma_m} ≠ ∅`) and transversal uniqueness
(`(V_{s_v} ∩ H_{s_h}).Subsingleton`), `Λ` is homeomorphic to `ℤ → Fin 2` via an explicit
topological conjugacy `h : ↥Λ ≃ₜ (ℤ → Fin 2)` intertwining `Φ` with `bernoulliShift2 (Fin 2)`. -/
theorem idealHorseshoe_topologicalConjugacy
    (hne : ∀ m : ℕ, ∀ σ : Fin (2 * (m + 1)) → Fin 2, (horseSquare Φ H V (m + 1) σ).Nonempty)
    (hsub : ∀ s : ℤ → Fin 2, (vertFiber Φ V s ∩ horizFiber Φ H s).Subsingleton) :
    ∃ conj : ↥(horseshoeInvariant Φ H) ≃ₜ (ℤ → Fin 2),
      (∀ z : ↥(horseshoeInvariant Φ H), ∀ k : ℤ, (Φ ^ k) z.1 ∈ H (conj z k)) ∧
      (∀ z : ↥(horseshoeInvariant Φ H),
        conj (horseshoeInvariantHomeo Φ H z) = bernoulliShift2 (Fin 2) (conj z)) := by
  classical
  let code : ↥(horseshoeInvariant Φ H) → (ℤ → Fin 2) := fun z k ↦
    if (Φ ^ k) z.1 ∈ H 0 then 0 else 1
  have hcode_mem (z : ↥(horseshoeInvariant Φ H)) (k : ℤ) : (Φ ^ k) z.1 ∈ H (code z k) := by
    dsimp only [code]; split_ifs with h0
    · exact h0
    · exact (mem_horseshoeInvariant_iff.mp z.2 k).resolve_left h0
  have hcode_eq {z : ↥(horseshoeInvariant Φ H)} {s : ℤ → Fin 2}
      (hz : ∀ k : ℤ, (Φ ^ k) z.1 ∈ H (s k)) : code z = s := by
    funext k; dsimp only [code]; split_ifs with h0
    · rcases fin2_eq (s k) with hk | hk
      · exact hk.symm
      · exact False.elim (disjoint_left.mp hHd h0 (by simpa [hk] using hz k))
    · rcases fin2_eq (s k) with hk | hk
      · exact False.elim (h0 (by simpa [hk] using hz k))
      · exact hk.symm
  have hcode_bij : Bijective code := by
    refine ⟨fun z₁ z₂ heq ↦ Subtype.ext ?_, fun s ↦ ?_⟩
    · have hz1 : z₁.1 ∈ vertFiber Φ V (code z₁) ∩ horizFiber Φ H (code z₁) := by
        rw [vertFiber_inter_horizFiber_eq hHV, mem_iInter]; exact hcode_mem z₁
      have hz2 : z₂.1 ∈ vertFiber Φ V (code z₁) ∩ horizFiber Φ H (code z₁) := by
        rw [vertFiber_inter_horizFiber_eq hHV, mem_iInter, heq]; exact hcode_mem z₂
      exact hsub (code z₁) hz1 hz2
    · obtain ⟨z, hz⟩ := nonempty_vertFiber_inter_horizFiber_of_horseSquare hHc hHV hne s
      rw [vertFiber_inter_horizFiber_eq hHV, mem_iInter] at hz
      have hzL : z ∈ horseshoeInvariant Φ H := by
        rw [mem_horseshoeInvariant_iff]; intro k
        rcases fin2_eq (s k) with hk | hk
        · exact Or.inl (by simpa [hk] using hz k)
        · exact Or.inr (by simpa [hk] using hz k)
      exact ⟨⟨z, hzL⟩, hcode_eq hz⟩
  have hcode_cont : Continuous code := by
    refine continuous_pi fun k ↦ continuous_iff_isClosed.mpr fun F _ ↦ ?_
    let S0 : Set ↥(horseshoeInvariant Φ H) := Subtype.val ⁻¹' ((Φ ^ k) ⁻¹' H 0)
    let S1 : Set ↥(horseshoeInvariant Φ H) := Subtype.val ⁻¹' ((Φ ^ k) ⁻¹' H 1)
    have hS0 : IsClosed S0 := ((hHc 0).isClosed.preimage (Φ ^ k).continuous).preimage
      continuous_subtype_val
    have hS1 : IsClosed S1 := ((hHc 1).isClosed.preimage (Φ ^ k).continuous).preimage
      continuous_subtype_val
    have h0_eq : (fun z : ↥(horseshoeInvariant Φ H) ↦ code z k) ⁻¹' {0} = S0 := by
      ext z; simp only [mem_preimage, mem_singleton_iff, S0]; constructor
      · intro hz; have h := hcode_mem z k; rwa [hz] at h
      · intro hz; dsimp only [code]; split_ifs; rfl
    have h1_eq : (fun z : ↥(horseshoeInvariant Φ H) ↦ code z k) ⁻¹' {1} = S1 := by
      ext z; simp only [mem_preimage, mem_singleton_iff, S1]; constructor
      · intro hz; have h := hcode_mem z k; rwa [hz] at h
      · intro hz; dsimp only [code]; split_ifs with h0
        · exact False.elim (disjoint_left.mp hHd h0 hz)
        · rfl
    have h0_mem (z) : code z k = 0 ↔ z ∈ S0 := by
      rw [← mem_singleton_iff, ← Set.mem_preimage (f := fun w ↦ code w k), h0_eq]
    have h1_mem (z) : code z k = 1 ↔ z ∈ S1 := by
      rw [← mem_singleton_iff, ← Set.mem_preimage (f := fun w ↦ code w k), h1_eq]
    have hcov : (fun z : ↥(horseshoeInvariant Φ H) ↦ code z k) ⁻¹' F =
        (if (0 : Fin 2) ∈ F then S0 else ∅) ∪ (if (1 : Fin 2) ∈ F then S1 else ∅) := by
      ext z; simp only [mem_preimage, mem_union]
      rcases fin2_eq (code z k) with hk | hk
      · have hz0 : z ∈ S0 := (h0_mem z).mp hk
        have hz1 : z ∉ S1 := fun h ↦ absurd (hk.symm.trans ((h1_mem z).mpr h)) (by decide)
        simp [hk, hz0, hz1]
      · have hz1 : z ∈ S1 := (h1_mem z).mp hk
        have hz0 : z ∉ S0 := fun h ↦ absurd (hk.symm.trans ((h0_mem z).mpr h)) (by decide)
        simp [hk, hz0, hz1]
    rw [hcov]; refine IsClosed.union ?_ ?_ <;> split_ifs <;> simp [hS0, hS1]
  have : CompactSpace ↥(horseshoeInvariant Φ H) :=
    isCompact_iff_compactSpace.mp (isCompact_horseshoeInvariant hHc)
  let conj := hcode_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective code hcode_bij)
  refine ⟨conj, hcode_mem, fun z ↦ ?_⟩
  change code (horseshoeInvariantHomeo Φ H z) = bernoulliShift2 (Fin 2) (code z)
  exact hcode_eq fun k ↦ by
    simpa [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply] using hcode_mem z (k + 1)

include hHc hHd hHV in
/-- Corollary: ideal horseshoe implies `Dynamics.InducesCoinTossingChaos 2`. -/
theorem inducesCoinTossingChaos_of_idealHorseshoe {Q : Set X} (hHQ : ∀ i : Fin 2, H i ⊆ Q)
    (hne : ∀ m : ℕ, ∀ σ : Fin (2 * (m + 1)) → Fin 2, (horseSquare Φ H V (m + 1) σ).Nonempty)
    (hsub : ∀ s : ℤ → Fin 2, (vertFiber Φ V s ∩ horizFiber Φ H s).Subsingleton) :
    InducesCoinTossingChaos 2 Φ Q := by
  obtain ⟨conj, hmem, hconj⟩ := idealHorseshoe_topologicalConjugacy hHc hHd hHV hne hsub
  have hH_ne : ∀ i : Fin 2, (H i).Nonempty := fun i ↦ by
    obtain ⟨z, hz⟩ := hne 0 ![i, i]
    have h0 := horseSquare_image_zpow_subset hHV 1 ![i, i] (κ := 0) (by omega) (by omega)
      (mem_image_of_mem _ hz)
    simpa using ⟨z, h0⟩
  have hdisj : Pairwise (Disjoint on H) := fun i j hij ↦ by
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · exact (hij rfl).elim
    · exact hHd
    · exact hHd.symm
    · exact (hij rfl).elim
  have hconj_zpow (z : ↥(horseshoeInvariant Φ H)) (k : ℤ) :
      conj (((horseshoeInvariantHomeo Φ H) ^ k) z) =
        ((bernoulliShift2 (Fin 2)) ^ k) (conj z) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, hconj, ih]
      symm; rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    | pred n ih =>
      have hsymm (w : ↥(horseshoeInvariant Φ H)) :
          conj ((horseshoeInvariantHomeo Φ H).symm w) =
            (bernoulliShift2 (Fin 2)).symm (conj w) := by
        apply (bernoulliShift2 (Fin 2)).injective
        rw [(bernoulliShift2 (Fin 2)).apply_symm_apply, ← hconj, Homeomorph.apply_symm_apply]
      rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
        Homeomorph.inv_apply, hsymm, ih, ← Homeomorph.inv_apply, ← Homeomorph.mul_apply,
        ← zpow_neg_one, ← zpow_add]
  have hcoe_zpow (z : ↥(horseshoeInvariant Φ H)) (k : ℤ) :
      (((horseshoeInvariantHomeo Φ H) ^ k) z : X) = (Φ ^ k) z.1 := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply,
        coe_horseshoeInvariantHomeo_apply, ih, zpow_add, zpow_one, Homeomorph.mul_apply]
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
        Homeomorph.inv_apply, coe_horseshoeInvariantHomeo_symm_apply, ih,
        ← Homeomorph.inv_apply, ← Homeomorph.mul_apply, ← zpow_neg_one, ← zpow_add]
  refine ⟨le_rfl, H, fun i ↦ ⟨hH_ne i, hHc i, hHQ i⟩, hdisj, fun s ↦ ?_, fun n hn s hper ↦ ?_⟩
  · let z := conj.symm s
    refine ⟨z.1, hHQ (s 0) (by simpa [z] using hmem z 0), fun i ↦ ?_⟩
    simpa [z] using hmem z i
  · let z := conj.symm s
    refine ⟨z.1, hHQ (s 0) (by simpa [z] using hmem z 0), ?_, fun i ↦ ?_⟩
    · have hfix : ((horseshoeInvariantHomeo Φ H) ^ (n : ℤ)) z = z := conj.injective <| by
        rw [hconj_zpow]; ext k
        simp only [z, bernoulliShift2_zpow_apply, Homeomorph.apply_symm_apply, hper k]
      have h1 := congrArg Subtype.val hfix
      rw [hcoe_zpow z (n : ℤ)] at h1
      exact h1
    · simpa [z] using hmem z i

end GeneralConjugacy

end HorseshoeConjugacy

/-! ### 3. Concrete Piecewise-Linear Smale Horseshoe Instance on `[0, 1] × [0, 1]` -/

section ConcreteHorseshoe

/-- Piecewise-linear Smale horseshoe homeomorphism on `ℝ × ℝ`. -/
noncomputable def smaleTentHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.2, 1 / 2 + 10 * (p.1 - 24 / 10 + 5 * |p.2 - 1 / 2|))
  invFun q := (24 / 10 - 5 * |q.1 - 1 / 2| + (q.2 - 1 / 2) / 10, q.1)
  left_inv p := Prod.ext (by dsimp; ring) rfl
  right_inv q := Prod.ext rfl (by dsimp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem smaleTentHomeo_apply (p : ℝ × ℝ) :
    smaleTentHomeo p = (p.2, 1 / 2 + 10 * (p.1 - 24 / 10 + 5 * |p.2 - 1 / 2|)) := by rfl

theorem smaleTentHomeo_symm_apply (q : ℝ × ℝ) :
    smaleTentHomeo.symm q = (24 / 10 - 5 * |q.1 - 1 / 2| + (q.2 - 1 / 2) / 10, q.1) := by rfl

/-- Unit square `[0, 1] × [0, 1]` carrying the concrete Smale horseshoe. -/
def smaleSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Two disjoint horizontal strips `H₀, H₁ ⊆ [0, 1]^2` for `smaleTentHomeo`. -/
noncomputable def smaleHorizStrip (i : Fin 2) : Set (ℝ × ℝ) :=
  if i = 0 then {p ∈ smaleSquare | smaleTentHomeo p ∈ smaleSquare ∧ p.2 ≤ 1 / 2}
  else {p ∈ smaleSquare | smaleTentHomeo p ∈ smaleSquare ∧ 1 / 2 ≤ p.2}

/-- Corresponding vertical strips `V_i = smaleTentHomeo '' smaleHorizStrip i`. -/
noncomputable def smaleVertStrip (i : Fin 2) : Set (ℝ × ℝ) :=
  smaleTentHomeo '' smaleHorizStrip i

private lemma smale_hHV (i : Fin 2) :
    smaleTentHomeo '' smaleHorizStrip i = smaleVertStrip i := by rfl

private lemma smaleHoriz_compact (i : Fin 2) : IsCompact (smaleHorizStrip i) := by
  have hQ : IsCompact smaleSquare := isCompact_Icc.prod isCompact_Icc
  have hT : IsClosed (smaleTentHomeo ⁻¹' smaleSquare) :=
    hQ.isClosed.preimage smaleTentHomeo.continuous
  rcases fin2_eq i with rfl | rfl
  · have heq : smaleHorizStrip 0 =
        smaleSquare ∩ (smaleTentHomeo ⁻¹' smaleSquare ∩ Prod.snd ⁻¹' Iic (1 / 2)) := by
      ext p
      simp only [smaleHorizStrip, ↓reduceIte, mem_sep_iff, mem_inter_iff, mem_preimage, mem_Iic]
    rw [heq]; exact hQ.inter_right (hT.inter (isClosed_Iic.preimage continuous_snd))
  · have heq : smaleHorizStrip 1 =
        smaleSquare ∩ (smaleTentHomeo ⁻¹' smaleSquare ∩ Prod.snd ⁻¹' Ici (1 / 2)) := by
      ext p
      simp only [smaleHorizStrip, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mem_sep_iff,
        mem_inter_iff, mem_preimage, mem_Ici]
    rw [heq]; exact hQ.inter_right (hT.inter (isClosed_Ici.preimage continuous_snd))

private lemma smaleHoriz_disjoint : Disjoint (smaleHorizStrip 0) (smaleHorizStrip 1) := by
  rw [disjoint_left]; intro p hp0 hp1
  simp only [smaleHorizStrip, ↓reduceIte, mem_sep_iff] at hp0
  simp only [smaleHorizStrip, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mem_sep_iff] at hp1
  have hy : p.2 = 1 / 2 := le_antisymm hp0.2.2 hp1.2.2
  have hq := hp0.2.1.2.1
  rw [smaleTentHomeo_apply, hy] at hq
  have hx := hp0.1.1.2
  linarith

private noncomputable def smaleUpdate (i : Fin 2) (a b : ℝ) : ℝ :=
  if i = 0 then (a + 1 / 10 - (b - 1 / 2) / 10) / 5
  else 1 - (a + 1 / 10 - (b - 1 / 2) / 10) / 5

private lemma smaleUpdate_mem {i : Fin 2} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : smaleUpdate i a b ∈ Icc (0 : ℝ) 1 := by
  dsimp only [smaleUpdate]; split_ifs <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma smaleUpdate_half {i : Fin 2} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    (i = 0 → smaleUpdate i a b ≤ 1 / 2) ∧ (i ≠ 0 → 1 / 2 ≤ smaleUpdate i a b) := by
  dsimp only [smaleUpdate]; split_ifs with hi
  · exact ⟨fun _ ↦ by linarith [ha.1, ha.2, hb.1, hb.2], fun h ↦ (h hi).elim⟩
  · exact ⟨fun h ↦ (hi h).elim, fun _ ↦ by linarith [ha.1, ha.2, hb.1, hb.2]⟩

private lemma smaleUpdate_rel {i : Fin 2} {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hb : b = smaleUpdate i a c) :
    c = 1 / 2 + 10 * (a - 24 / 10 + 5 * |b - 1 / 2|) := by
  dsimp only [smaleUpdate] at hb; split_ifs at hb with hi
  · have hle : b ≤ 1 / 2 := by rw [hb]; linarith [ha.1, ha.2, hc.1, hc.2]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), hb]; ring
  · have hge : 1 / 2 ≤ b := by rw [hb]; linarith [ha.1, ha.2, hc.1, hc.2]
    rw [abs_of_nonneg (sub_nonneg.mpr hge), hb]; ring

private lemma smale_box_nonempty (m : ℕ) (σ : Fin (2 * (m + 1)) → Fin 2) :
    (horseSquare smaleTentHomeo smaleHorizStrip smaleVertStrip (m + 1) σ).Nonempty := by
  let N := 2 * (m + 1)
  let B : Set (Fin N → ℝ) := {u | ∀ j, u j ∈ Icc (0 : ℝ) 1}
  have hB_cl : IsClosed B := by
    have heq : B = ⋂ j : Fin N, (fun u : Fin N → ℝ ↦ u j) ⁻¹' Icc 0 1 := by
      ext u; simp [B]
    rw [heq]; exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)
  let G : (Fin N → ℝ) → (Fin N → ℝ) := fun u j ↦
    let left : ℝ := if h : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 1 / 2
    let right : ℝ := if h : j.1 + 1 < N then u ⟨j.1 + 1, h⟩ else 1 / 2
    smaleUpdate (σ j) left right
  have hG_maps : MapsTo G B B := fun u hu j ↦ by
    have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine smaleUpdate_mem ?_ ?_ <;> split_ifs <;> first | exact hu _ | exact h12
  have hG_lip : ContractingWith (11 / 50 : NNReal) (hG_maps.restrict G B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
    intro j
    change dist (G u.1 j) (G v.1 j) ≤ ((11 / 50 : NNReal) : ℝ) * dist u.1 v.1
    let d := dist u.1 v.1
    have hL : |((if h : 0 < j.1 then u.1 ⟨j.1 - 1, by omega⟩ else 1 / 2) -
        (if h : 0 < j.1 then v.1 ⟨j.1 - 1, by omega⟩ else 1 / 2))| ≤ d := by
      split_ifs <;> [exact dist_le_pi_dist u.1 v.1 _; simp [d, dist_nonneg]]
    have hR : |((if h : j.1 + 1 < N then u.1 ⟨j.1 + 1, h⟩ else 1 / 2) -
        (if h : j.1 + 1 < N then v.1 ⟨j.1 + 1, h⟩ else 1 / 2))| ≤ d := by
      split_ifs <;> [exact dist_le_pi_dist u.1 v.1 _; simp [d, dist_nonneg]]
    have hdiff : ∀ x₁ x₂ y₁ y₂ : ℝ, |x₁ - x₂| ≤ d → |y₁ - y₂| ≤ d →
        |(x₁ + 1 / 10 - (y₁ - 1 / 2) / 10) / 5 - (x₂ + 1 / 10 - (y₂ - 1 / 2) / 10) / 5| ≤
          ((11 / 50 : NNReal) : ℝ) * d := fun x₁ x₂ y₁ y₂ hx hy ↦ by
      calc |(x₁ + 1 / 10 - (y₁ - 1 / 2) / 10) / 5 - (x₂ + 1 / 10 - (y₂ - 1 / 2) / 10) / 5|
        _ = |(x₁ - x₂) / 5 - (y₁ - y₂) / 50| := by ring_nf
        _ ≤ |(x₁ - x₂) / 5| + |(y₁ - y₂) / 50| := abs_sub _ _
        _ ≤ d / 5 + d / 50 := by
            rw [abs_div, abs_div, show |(5 : ℝ)| = 5 by norm_num,
              show |(50 : ℝ)| = 50 by norm_num]; gcongr
        _ = ((11 / 50 : NNReal) : ℝ) * d := by norm_num; ring
    dsimp only [G, smaleUpdate, Real.dist_eq]
    by_cases hσ : σ j = 0
    · simp only [hσ, ↓reduceIte]; exact hdiff _ _ _ _ hL hR
    · simp only [hσ, ↓reduceIte]
      rw [show ∀ x y : ℝ, (1 - x) - (1 - y) = -(x - y) from fun _ _ ↦ by ring, abs_neg]
      exact hdiff _ _ _ _ hL hR
  obtain ⟨u, hu_B, hu_fix, -⟩ := hG_lip.exists_fixedPoint' hB_cl.isComplete hG_maps
    (x := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (edist_ne_top _ _)
  let extU : ℤ → ℝ := fun k ↦
    if h : 0 ≤ k + (m : ℤ) ∧ k + (m : ℤ) < N then
      u ⟨(k + (m : ℤ)).toNat, by omega⟩
    else 1 / 2
  have hext_mem (k : ℤ) : extU k ∈ Icc (0 : ℝ) 1 := by
    dsimp only [extU]; split_ifs <;> [exact hu_B _; norm_num]
  have hstep (j : Fin N) : extU ((j : ℤ) - (m + 1 : ℤ) + 1) =
      smaleUpdate (σ j) (extU ((j : ℤ) - (m + 1 : ℤ))) (extU ((j : ℤ) - (m + 1 : ℤ) + 2)) := by
    have hfix := congrArg (fun f : Fin N → ℝ ↦ f j) hu_fix.eq
    change G u j = u j at hfix
    have h0 : extU ((j : ℤ) - (m + 1 : ℤ)) =
        if h : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 1 / 2 := by
      dsimp only [extU, N]; split_ifs with h1 h2 h3
      · congr 1; ext; dsimp; omega
      · omega
      · omega
      · rfl
    have h1 : extU ((j : ℤ) - (m + 1 : ℤ) + 1) = u j := by
      dsimp only [extU, N]; split_ifs with h1
      · congr 1; ext; dsimp; omega
      · omega
    have h2 : extU ((j : ℤ) - (m + 1 : ℤ) + 2) =
        if h : j.1 + 1 < N then u ⟨j.1 + 1, h⟩ else 1 / 2 := by
      dsimp only [extU, N]; split_ifs with h1 h2 h3
      · congr 1; ext; dsimp; omega
      · omega
      · omega
      · rfl
    rw [h0, h1, h2, ← hfix]
  have hstep_map (j : Fin N) :
      smaleTentHomeo (extU ((j : ℤ) - (m + 1 : ℤ)), extU ((j : ℤ) - (m + 1 : ℤ) + 1)) =
        (extU ((j : ℤ) - (m + 1 : ℤ) + 1), extU ((j : ℤ) - (m + 1 : ℤ) + 2)) := by
    have ha := hext_mem ((j : ℤ) - (m + 1 : ℤ))
    have hc := hext_mem ((j : ℤ) - (m + 1 : ℤ) + 2)
    rw [smaleTentHomeo_apply]
    exact Prod.ext rfl (smaleUpdate_rel ha hc (hstep j)).symm
  let p : ℝ × ℝ := (extU 0, extU 1)
  have hpow_pos : ∀ r : ℕ, r ≤ m →
      (smaleTentHomeo ^ (r : ℤ)) p = (extU (r : ℤ), extU ((r : ℤ) + 1)) := by
    intro r; induction r with
    | zero => intro _; simp [p]
    | succ r ih =>
      intro hr
      let j : Fin N := ⟨r + m + 1, by omega⟩
      have hj : (j : ℤ) - (m + 1 : ℤ) = (r : ℤ) := by dsimp [j]; omega
      have hsm := hstep_map j
      rw [hj] at hsm
      rw [Nat.cast_add, Nat.cast_one, add_comm (r : ℤ) 1, zpow_add, zpow_one,
        Homeomorph.mul_apply, ih (by omega), hsm]
      exact Prod.ext (congrArg extU (by ring)) (congrArg extU (by ring))
  have hpow_neg : ∀ r : ℕ, r ≤ m + 1 →
      (smaleTentHomeo ^ (-(r : ℤ))) p = (extU (-(r : ℤ)), extU (-(r : ℤ) + 1)) := by
    intro r; induction r with
    | zero => intro _; simp [p]
    | succ r ih =>
      intro hr
      let j : Fin N := ⟨m - r, by omega⟩
      have hj : (j : ℤ) - (m + 1 : ℤ) = -((r + 1 : ℕ) : ℤ) := by dsimp [j]; omega
      have hsm := hstep_map j
      rw [hj, show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by omega,
        show -((r + 1 : ℕ) : ℤ) + 2 = -(r : ℤ) + 1 by omega] at hsm
      rw [show -((r + 1 : ℕ) : ℤ) = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply, ih (by omega), Homeomorph.inv_apply, smaleTentHomeo.symm_apply_eq]
      exact hsm.symm.trans (by
        congr 1; ext <;> [exact congrArg extU (by omega); exact congrArg extU (by omega)])
  have hpow {k : ℤ} (hk1 : -(m + 1 : ℤ) ≤ k) (hk2 : k ≤ m) :
      (smaleTentHomeo ^ k) p = (extU k, extU (k + 1)) := by
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk; exact hpow_pos k (by omega)
    · have hk' : 0 ≤ -k := by omega
      lift (-k) to ℕ using hk' with r hr
      rw [show k = -(r : ℤ) by omega]; exact hpow_neg r (by omega)
  refine ⟨p, ?_⟩
  rw [horseSquare_eq_iInter smale_hHV, mem_iInter]; intro j
  rw [mem_preimage, hpow (by omega) (by omega)]
  have hp_mem : (extU ((j : ℤ) - (m + 1 : ℤ)), extU ((j : ℤ) - (m + 1 : ℤ) + 1)) ∈
      smaleHorizStrip (σ j) := by
    have ha := hext_mem ((j : ℤ) - (m + 1 : ℤ))
    have hb := hext_mem ((j : ℤ) - (m + 1 : ℤ) + 1)
    have hc := hext_mem ((j : ℤ) - (m + 1 : ℤ) + 2)
    have hsm := hstep_map j
    have hhalf := smaleUpdate_half (i := σ j) ha hc
    rcases fin2_eq (σ j) with hj | hj
    · simp only [smaleHorizStrip, hj, ↓reduceIte, mem_sep_iff]
      exact ⟨⟨ha, hb⟩, hsm ▸ ⟨hb, hc⟩, (hstep j) ▸ hhalf.1 hj⟩
    · simp only [smaleHorizStrip, hj, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mem_sep_iff]
      exact ⟨⟨ha, hb⟩, hsm ▸ ⟨hb, hc⟩,
        (hstep j) ▸ hhalf.2 (by rw [hj]; exact (by decide : (1 : Fin 2) ≠ 0))⟩
  simpa [sub_eq_add_neg, add_comm] using hp_mem

private lemma smale_fiber_subsingleton (s : ℤ → Fin 2) :
    (vertFiber smaleTentHomeo smaleVertStrip s ∩
      horizFiber smaleTentHomeo smaleHorizStrip s).Subsingleton := by
  intro p hp q hq
  rw [vertFiber_inter_horizFiber_eq smale_hHV, mem_iInter] at hp hq
  let a : ℤ → ℝ := fun k ↦ |((smaleTentHomeo ^ k) p).1 - ((smaleTentHomeo ^ k) q).1|
  have hQ (x : ℝ × ℝ) (k : ℤ) (hx : ∀ j, (smaleTentHomeo ^ j) x ∈ smaleHorizStrip (s j)) :
      ((smaleTentHomeo ^ k) x).1 ∈ Icc (0 : ℝ) 1 ∧ ((smaleTentHomeo ^ k) x).2 ∈ Icc (0 : ℝ) 1 := by
    have hk := hx k
    rcases fin2_eq (s k) with hs | hs
    · simp only [smaleHorizStrip, hs, ↓reduceIte, mem_sep_iff] at hk; exact hk.1
    · simp only [smaleHorizStrip, hs, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        mem_sep_iff] at hk
      exact hk.1
  have ha_le1 (k : ℤ) : a k ≤ 1 := by
    have hp1 := (hQ p k fun j ↦ by simpa using hp j).1
    have hq1 := (hQ q k fun j ↦ by simpa using hq j).1
    exact abs_le.mpr ⟨by linarith [hp1.1, hq1.2], by linarith [hp1.2, hq1.1]⟩
  have hstep_fst (k : ℤ) (x : ℝ × ℝ) :
      ((smaleTentHomeo ^ (k + 1)) x).1 = ((smaleTentHomeo ^ k) x).2 := by
    rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, smaleTentHomeo_apply]
  have hrec (k : ℤ) : a k ≤ (11 / 50 : ℝ) * max (a (k - 1)) (a (k + 1)) := by
    have hpk := hp (k - 1); have hqk := hq (k - 1)
    have hprel (x : ℝ × ℝ) (hx : (smaleTentHomeo ^ (k - 1)) x ∈ smaleHorizStrip (s (k - 1))) :
        ((smaleTentHomeo ^ k) x).1 =
          smaleUpdate (s (k - 1)) ((smaleTentHomeo ^ (k - 1)) x).1
            ((smaleTentHomeo ^ (k + 1)) x).1 := by
      have hx2 : ((smaleTentHomeo ^ (k + 1)) x).1 =
          1 / 2 + 10 * (((smaleTentHomeo ^ (k - 1)) x).1 - 24 / 10 +
            5 * |((smaleTentHomeo ^ k) x).1 - 1 / 2|) := by
        have h2 : (smaleTentHomeo ^ (k + 1)) x =
            smaleTentHomeo ((smaleTentHomeo ^ k) x) := by
          rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
        rw [h2, smaleTentHomeo_apply]
        have h1 : (smaleTentHomeo ^ k) x = smaleTentHomeo ((smaleTentHomeo ^ (k - 1)) x) := by
          nth_rw 1 [show k = 1 + (k - 1) by ring]; rw [zpow_add, zpow_one, Homeomorph.mul_apply]
        rw [show ((smaleTentHomeo ^ k) x).1 = ((smaleTentHomeo ^ (k - 1)) x).2 by
          rw [h1, smaleTentHomeo_apply]]
        rw [h1, smaleTentHomeo_apply]
      have hsign : ((s (k - 1) = 0) → ((smaleTentHomeo ^ k) x).1 ≤ 1 / 2) ∧
          ((s (k - 1) ≠ 0) → 1 / 2 ≤ ((smaleTentHomeo ^ k) x).1) := by
        have hfst : ((smaleTentHomeo ^ k) x).1 = ((smaleTentHomeo ^ (k - 1)) x).2 := by
          simpa [sub_add_cancel] using hstep_fst (k - 1) x
        rw [hfst]
        rcases fin2_eq (s (k - 1)) with hsk | hsk
        · simp only [smaleHorizStrip, hsk, ↓reduceIte, mem_sep_iff] at hx
          exact ⟨fun _ ↦ hx.2.2, fun h ↦ (h hsk).elim⟩
        · simp only [smaleHorizStrip, hsk, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
            mem_sep_iff] at hx
          exact ⟨fun h ↦ absurd (hsk.symm.trans h) (by decide), fun _ ↦ hx.2.2⟩
      dsimp only [smaleUpdate]; split_ifs with h0
      · rw [abs_of_nonpos (sub_nonpos.mpr (hsign.1 h0))] at hx2; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (hsign.2 h0))] at hx2; linarith
    dsimp only [a]; rw [hprel p hpk, hprel q hqk]
    dsimp only [smaleUpdate]
    have hdiff : ∀ x₁ x₂ y₁ y₂ : ℝ,
        |(x₁ + 1 / 10 - (y₁ - 1 / 2) / 10) / 5 - (x₂ + 1 / 10 - (y₂ - 1 / 2) / 10) / 5| ≤
          (11 / 50 : ℝ) * max |x₁ - x₂| |y₁ - y₂| := fun x₁ x₂ y₁ y₂ ↦ by
      have hm1 : |x₁ - x₂| ≤ max |x₁ - x₂| |y₁ - y₂| := le_max_left _ _
      have hm2 : |y₁ - y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := le_max_right _ _
      calc |(x₁ + 1 / 10 - (y₁ - 1 / 2) / 10) / 5 - (x₂ + 1 / 10 - (y₂ - 1 / 2) / 10) / 5|
        _ = |(x₁ - x₂) / 5 - (y₁ - y₂) / 50| := by ring_nf
        _ ≤ |(x₁ - x₂) / 5| + |(y₁ - y₂) / 50| := abs_sub _ _
        _ ≤ (max |x₁ - x₂| |y₁ - y₂|) / 5 + (max |x₁ - x₂| |y₁ - y₂|) / 50 := by
            rw [abs_div, abs_div, show |(5 : ℝ)| = 5 by norm_num,
              show |(50 : ℝ)| = 50 by norm_num]; gcongr
        _ = (11 / 50 : ℝ) * max |x₁ - x₂| |y₁ - y₂| := by ring
    split_ifs
    · exact hdiff _ _ _ _
    · rw [show ∀ u v : ℝ, (1 - u) - (1 - v) = -(u - v) from fun _ _ ↦ by ring, abs_neg]
      exact hdiff _ _ _ _
  have ha_pow : ∀ r : ℕ, ∀ k : ℤ, a k ≤ (11 / 50 : ℝ) ^ r := by
    intro r; induction r with
    | zero => intro k; simpa using ha_le1 k
    | succ r ih =>
      intro k
      exact (hrec k).trans ((mul_le_mul_of_nonneg_left (max_le (ih (k - 1)) (ih (k + 1)))
        (by norm_num)).trans_eq (by ring))
  have ha_zero (k : ℤ) : a k = 0 := le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun r ↦ ha_pow r k)) (abs_nonneg _)
  have h0 := abs_eq_zero.mp (ha_zero 0)
  have h1 := abs_eq_zero.mp (ha_zero 1)
  have hp1 : p.1 = q.1 := by simpa using sub_eq_zero.mp h0
  have hp2 : p.2 = q.2 := by
    have h1' : (smaleTentHomeo p).1 = (smaleTentHomeo q).1 := by
      simpa using sub_eq_zero.mp h1
    simpa [smaleTentHomeo_apply] using h1'
  exact Prod.ext hp1 hp2

/-- Concrete non-vacuity witness: `smaleTentHomeo` on `smaleSquare = [0, 1]^2` satisfies all
hypotheses of `idealHorseshoe_topologicalConjugacy` and is conjugate to `bernoulliShift2`. -/
theorem smaleHorseshoe_conjugacy :
    ∃ conj : ↥(horseshoeInvariant smaleTentHomeo smaleHorizStrip) ≃ₜ (ℤ → Fin 2),
      (∀ z : ↥(horseshoeInvariant smaleTentHomeo smaleHorizStrip), ∀ k : ℤ,
        (smaleTentHomeo ^ k) z.1 ∈ smaleHorizStrip (conj z k)) ∧
      (∀ z : ↥(horseshoeInvariant smaleTentHomeo smaleHorizStrip),
        conj (horseshoeInvariantHomeo smaleTentHomeo smaleHorizStrip z) =
          bernoulliShift2 (Fin 2) (conj z)) ∧
      InducesCoinTossingChaos 2 smaleTentHomeo smaleSquare := by
  obtain ⟨conj, h1, h2⟩ := idealHorseshoe_topologicalConjugacy smaleHoriz_compact
    smaleHoriz_disjoint smale_hHV smale_box_nonempty smale_fiber_subsingleton
  have hHQ : ∀ i : Fin 2, smaleHorizStrip i ⊆ smaleSquare := fun i p hp ↦ by
    rcases fin2_eq i with rfl | rfl
    · simp only [smaleHorizStrip, ↓reduceIte, mem_sep_iff] at hp; exact hp.1
    · simp only [smaleHorizStrip, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        mem_sep_iff] at hp
      exact hp.1
  exact ⟨conj, h1, h2, inducesCoinTossingChaos_of_idealHorseshoe smaleHoriz_compact
    smaleHoriz_disjoint smale_hHV hHQ smale_box_nonempty smale_fiber_subsingleton⟩

end ConcreteHorseshoe

end Papers.arxiv_2212_11280
