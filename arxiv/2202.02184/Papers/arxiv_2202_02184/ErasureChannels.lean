module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02184.Channels
import Mathlib.Data.Nat.Choose.Sum

/-!
# Quantum erasure channels: single-use, block, and i.i.d.

This module defines the single-use erasure channel `𝓔_{q, δ}`, the fixed-subset erasure channel,
the uniform block erasure channel `𝓔_{q, w, n}`, and the `n`-fold i.i.d. erasure channel
`𝓔_{q, δ}^{⊗ n}`, and proves the tensor-power identity, the binomial expansion of `𝓔_{q, δ}^{⊗ n}`
into block erasure channels, and the degradability `𝓔_{q, v, n} = 𝓓_{v|w} ∘ 𝓔_{q, w, n}`
(`arXiv:2202.02184`, Sections 2, 5, and 6).

## Main definitions

* `erasureChannel`: single-use erasure channel `𝓔_{q, δ}` (`eq:erasure-channel-def`).
* `erasedSet`: set of erased coordinates `{j | y j = none}` of an output basis index.
* `eraseSubsetChannel`: fixed-subset erasure channel erasing coordinates `J`.
* `blockErasureChannel`: uniform `w`-erasure block channel `𝓔_{q, w, n}`
  (`eq:block-erasure-channel-def`).
* `iidErasureChannel`: `n`-fold i.i.d. erasure channel `𝓔_{q, δ}^{⊗ n}`.

## Main results

* `iidErasureChannel_piTensorMatrix`: `iidErasureChannel` matches `𝓔_{q, δ}^{⊗ n}` on product
  matrices.
* `iidErasureChannel_eq_sum_blockErasure`: binomial expansion of `𝓔_{q, δ}^{⊗ n}`.
* `exists_degrading_blockErasure`: degradability `𝓔_{q, v, n} = 𝓓_{v|w} ∘ 𝓔_{q, w, n}` for
  `w ≤ v ≤ n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

section ErasureChannels

/-- Single-use quantum erasure channel `𝓔_{q, δ} : L(ℂ^q) → L(ℂ^q ⊕ ℂ|⊥⟩)`
(`main.tex:636`):
`𝓔_{q, δ}(ρ) = (1 - δ) ρ ⊕ δ Tr(ρ) |⊥⟩⟨⊥|`. -/
def erasureChannel (q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    QuantumChannel (Fin q) (Option (Fin q)) :=
  QuantumChannel.ofKraus (Finset.univ : Finset (Option (Fin q)))
    (fun k => match k with
      | none => Matrix.of fun b a =>
          match b with
          | some i => if i = a then (Real.sqrt (1 - δ) : ℂ) else 0
          | none => 0
      | some a₀ => Matrix.of fun b a =>
          match b with
          | none => if a = a₀ then (Real.sqrt δ : ℂ) else 0
          | some _ => 0)
    (by
      ext i j
      rw [Matrix.sum_apply, Fintype.sum_option, Matrix.one_apply]
      have hnone : ((Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
          match b with
          | some r => if r = a then (Real.sqrt (1 - δ) : ℂ) else 0
          | none => 0)ᴴ *
          Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
          match b with
          | some r => if r = a then (Real.sqrt (1 - δ) : ℂ) else 0
          | none => 0) i j = if i = j then ((1 - δ : ℝ) : ℂ) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_option]
        simp only [conjTranspose_apply, Matrix.of_apply, star_zero, zero_mul, zero_add]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            simp only [ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
            rw [Real.mul_self_sqrt (by linarith)]
          · simp [hij]
        · intro r _ hr; simp [hr]
        · simp
      have hsome : ∑ a₀ : Fin q, ((Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
          match b with
          | none => if a = a₀ then (Real.sqrt δ : ℂ) else 0
          | some _ => 0)ᴴ *
          Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
          match b with
          | none => if a = a₀ then (Real.sqrt δ : ℂ) else 0
          | some _ => 0) i j = if i = j then (δ : ℂ) else 0 := by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.mul_apply, Fintype.sum_option]
          simp only [conjTranspose_apply, Matrix.of_apply, star_zero, zero_mul,
            Finset.sum_const_zero, add_zero, ite_true]
          by_cases hij : i = j
          · subst hij
            simp only [ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hδ0]
          · simp [Ne.symm hij, hij]
        · intro a₀ _ ha₀
          rw [Matrix.mul_apply, Fintype.sum_option]
          simp [conjTranspose_apply, Ne.symm ha₀]
        · simp
      rw [hnone, hsome]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij])

theorem erasureChannel_apply_some_some (q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ρ : Matrix (Fin q) (Fin q) ℂ) (i j : Fin q) :
    erasureChannel q δ hδ0 hδ1 ρ (some i) (some j) = ((1 - δ : ℝ) : ℂ) * ρ i j := by
  rw [erasureChannel, QuantumChannel.ofKraus_apply, Matrix.sum_apply, Fintype.sum_option]
  have hsum0 : ∑ a₀ : Fin q, ((Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
      match b with
      | none => if a = a₀ then (Real.sqrt δ : ℂ) else 0
      | some _ => 0) * ρ *
      (Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
      match b with
      | none => if a = a₀ then (Real.sqrt δ : ℂ) else 0
      | some _ => 0)ᴴ) (some i) (some j) = 0 :=
    Finset.sum_eq_zero fun a₀ _ => by simp [Matrix.mul_apply]
  rw [hsum0, add_zero, Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (1 - δ) : ℂ) * (Real.sqrt (1 - δ) : ℂ) = ((1 - δ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      calc
        (Real.sqrt (1 - δ) : ℂ) * ρ i j * (Real.sqrt (1 - δ) : ℂ)
            = ((Real.sqrt (1 - δ) : ℂ) * (Real.sqrt (1 - δ) : ℂ)) * ρ i j := by ring
        _ = ((1 - δ : ℝ) : ℂ) * ρ i j := by rw [hsq]
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp

theorem erasureChannel_apply_none_none (q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ρ : Matrix (Fin q) (Fin q) ℂ) :
    erasureChannel q δ hδ0 hδ1 ρ none none = (δ : ℂ) * ρ.trace := by
  rw [erasureChannel, QuantumChannel.ofKraus_apply, Matrix.sum_apply, Fintype.sum_option]
  have hnone0 : ((Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
      match b with
      | some r => if r = a then (Real.sqrt (1 - δ) : ℂ) else 0
      | none => 0) * ρ *
      (Matrix.of fun (b : Option (Fin q)) (a : Fin q) =>
      match b with
      | some r => if r = a then (Real.sqrt (1 - δ) : ℂ) else 0
      | none => 0)ᴴ) none none = 0 := by simp [Matrix.mul_apply]
  rw [hnone0, zero_add, Matrix.trace, Finset.mul_sum]
  refine sum_congr rfl fun a₀ _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, diag_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single a₀]
    · simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt δ : ℂ) * (Real.sqrt δ : ℂ) = (δ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hδ0]
      calc
        (Real.sqrt δ : ℂ) * ρ a₀ a₀ * (Real.sqrt δ : ℂ)
            = ((Real.sqrt δ : ℂ) * (Real.sqrt δ : ℂ)) * ρ a₀ a₀ := by ring
        _ = (δ : ℂ) * ρ a₀ a₀ := by rw [hsq]
    · intro r _ hr; simp [hr]
    · simp
  · intro r _ hr; simp [hr]
  · simp

theorem erasureChannel_apply_some_none (q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ρ : Matrix (Fin q) (Fin q) ℂ) (i : Fin q) :
    erasureChannel q δ hδ0 hδ1 ρ (some i) none = 0 := by
  rw [erasureChannel, QuantumChannel.ofKraus_apply, Matrix.sum_apply, Fintype.sum_option]
  simp [Matrix.mul_apply, conjTranspose_apply]

theorem erasureChannel_apply_none_some (q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ρ : Matrix (Fin q) (Fin q) ℂ) (j : Fin q) :
    erasureChannel q δ hδ0 hδ1 ρ none (some j) = 0 := by
  rw [erasureChannel, QuantumChannel.ofKraus_apply, Matrix.sum_apply, Fintype.sum_option]
  simp [Matrix.mul_apply, conjTranspose_apply]

/-- Pattern predicate: `y` erases precisely coordinates `J` and maps `x` on `Jᶜ` via `some`,
while `x` agrees with `z` on `J`. -/
private def eraseKrausCond {q n : ℕ} (J : Finset (Fin n)) (z : {j : Fin n // j ∈ J} → Fin q)
    (y : Fin n → Option (Fin q)) (x : Fin n → Fin q) : Prop :=
  ∀ j : Fin n, if h : j ∈ J then y j = none ∧ x j = z ⟨j, h⟩ else y j = some (x j)

private instance {q n : ℕ} (J : Finset (Fin n)) (z : {j : Fin n // j ∈ J} → Fin q)
    (y : Fin n → Option (Fin q)) (x : Fin n → Fin q) :
    Decidable (eraseKrausCond J z y x) := by
  unfold eraseKrausCond; infer_instance

/-- Fixed-subset erasure channel `ρ ↦ (Tr_{A_J} ρ)^{B_{Jᶜ}} ⊗ |⊥⟩⟨⊥|^{B_J}`. -/
def eraseSubsetChannel (q n : ℕ) (J : Finset (Fin n)) :
    QuantumChannel (Fin n → Fin q) (Fin n → Option (Fin q)) :=
  QuantumChannel.ofKraus (Finset.univ : Finset ({j : Fin n // j ∈ J} → Fin q))
    (fun z => Matrix.of fun y x => if eraseKrausCond J z y x then 1 else 0)
    (by
      ext x₁ x₂
      rw [Matrix.sum_apply, Matrix.one_apply]
      let z₀ : {j : Fin n // j ∈ J} → Fin q := fun j => x₁ j.1
      let y₀ : Fin n → Option (Fin q) := fun j => if j ∈ J then none else some (x₁ j)
      have hcond0 : eraseKrausCond J z₀ y₀ x₁ := by
        intro j; by_cases h : j ∈ J <;> simp [h, y₀, z₀]
      rw [Finset.sum_eq_single z₀]
      · rw [Matrix.mul_apply, Finset.sum_eq_single y₀]
        · simp only [conjTranspose_apply, Matrix.of_apply, hcond0, ite_true, star_one, one_mul]
          by_cases hx : x₁ = x₂
          · subst hx; simp [hcond0]
          · simp only [hx, ite_false]
            have hnot : ¬ eraseKrausCond J z₀ y₀ x₂ := fun h2 => by
              apply hx; funext j
              have h1j := hcond0 j
              have h2j := h2 j
              by_cases hj : j ∈ J
              · simp only [hj, ↓reduceDIte] at h1j h2j; exact h1j.2.trans h2j.2.symm
              · simp only [hj, ↓reduceDIte] at h1j h2j
                exact Option.some.inj (h1j.symm.trans h2j)
            simp [hnot]
        · intro y _ hy
          simp only [conjTranspose_apply, Matrix.of_apply]
          have hnot : ¬ eraseKrausCond J z₀ y x₁ := by
            intro hc; apply hy; funext j
            have hcj := hc j
            by_cases hj : j ∈ J
            · simp only [hj, ↓reduceDIte] at hcj; simp [y₀, hj, hcj.1]
            · simp only [hj, ↓reduceDIte] at hcj; simp [y₀, hj, hcj]
          simp [hnot]
        · simp
      · intro z _ hz
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [conjTranspose_apply, Matrix.of_apply]
        have hnot : ¬ eraseKrausCond J z y x₁ := by
          intro hc; apply hz; funext ⟨j, hj⟩
          have hcj := hc j; simp only [hj, ↓reduceDIte] at hcj; exact hcj.2.symm
        simp [hnot]
      · simp)

/-- The erased-coordinate set `{j | y j = none}` of an output basis vector `y`. -/
@[expose] def erasedSet {q n : ℕ} (y : Fin n → Option (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun j => y j = none

theorem mem_erasedSet {q n : ℕ} {y : Fin n → Option (Fin q)} {j : Fin n} :
    j ∈ erasedSet y ↔ y j = none := by
  simp [erasedSet]

theorem eraseSubsetChannel_apply_eq_zero_of_ne {q n : ℕ} (J : Finset (Fin n))
    (ρ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    {y₁ y₂ : Fin n → Option (Fin q)} (h : erasedSet y₁ ≠ J ∨ erasedSet y₂ ≠ J) :
    eraseSubsetChannel q n J ρ y₁ y₂ = 0 := by
  rw [eraseSubsetChannel, QuantumChannel.ofKraus_apply, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x₂ _ => ?_
  rw [Matrix.mul_apply]
  rcases h with h1 | h2
  · suffices h0 : ∑ x₁, (Matrix.of fun y x => if eraseKrausCond J z y x then (1 : ℂ) else 0)
        y₁ x₁ * ρ x₁ x₂ = 0 by rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun x₁ _ => ?_
    have hnot : ¬ eraseKrausCond J z y₁ x₁ := by
      intro hc; apply h1; ext j
      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcj := hc j
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceDIte] at hcj; exact ⟨fun _ => hj, fun _ => hcj.1⟩
      · simp only [hj, ↓reduceDIte] at hcj; simp [hcj, hj]
    simp [hnot]
  · have hnot : ∀ x₂, ¬ eraseKrausCond J z y₂ x₂ := fun x₂ hc => by
      apply h2; ext j
      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcj := hc j
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceDIte] at hcj; exact ⟨fun _ => hj, fun _ => hcj.1⟩
      · simp only [hj, ↓reduceDIte] at hcj; simp [hcj, hj]
    simp [conjTranspose_apply, hnot x₂]

/-- Entrywise formula for `eraseSubsetChannel q n J ρ` when both indices have erased set `J`. -/
theorem eraseSubsetChannel_apply_of_erasedSet_eq {q n : ℕ} (J : Finset (Fin n))
    (ρ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    {y₁ y₂ : Fin n → Option (Fin q)} (h1 : erasedSet y₁ = J) (h2 : erasedSet y₂ = J) :
    eraseSubsetChannel q n J ρ y₁ y₂ =
      ∑ z : {j : Fin n // j ∈ J} → Fin q,
        ρ (fun j => if hj : j ∈ J then z ⟨j, hj⟩ else (y₁ j).get (by
            have : j ∉ erasedSet y₁ := h1.symm ▸ hj
            simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact Option.isSome_iff_ne_none.mpr this))
          (fun j => if hj : j ∈ J then z ⟨j, hj⟩ else (y₂ j).get (by
            have : j ∉ erasedSet y₂ := h2.symm ▸ hj
            simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact Option.isSome_iff_ne_none.mpr this)) := by
  rw [eraseSubsetChannel, QuantumChannel.ofKraus_apply, Matrix.sum_apply]
  refine sum_congr rfl fun z _ => ?_
  let x₁ : Fin n → Fin q := fun j => if hj : j ∈ J then z ⟨j, hj⟩ else (y₁ j).get (by
    have : j ∉ erasedSet y₁ := h1.symm ▸ hj
    simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Option.isSome_iff_ne_none.mpr this)
  let x₂ : Fin n → Fin q := fun j => if hj : j ∈ J then z ⟨j, hj⟩ else (y₂ j).get (by
    have : j ∉ erasedSet y₂ := h2.symm ▸ hj
    simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Option.isSome_iff_ne_none.mpr this)
  have hc1 : eraseKrausCond J z y₁ x₁ := fun j => by
    by_cases hj : j ∈ J
    · have hj' : j ∈ erasedSet y₁ := h1.symm ▸ hj
      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp [hj, hj', x₁]
    · simp only [hj, ↓reduceDIte, x₁, Option.some_get]
  have hc2 : eraseKrausCond J z y₂ x₂ := fun j => by
    by_cases hj : j ∈ J
    · have hj' : j ∈ erasedSet y₂ := h2.symm ▸ hj
      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp [hj, hj', x₂]
    · simp only [hj, ↓reduceDIte, x₂, Option.some_get]
  rw [Matrix.mul_apply, Finset.sum_eq_single x₂]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x₁]
    · simp only [conjTranspose_apply, Matrix.of_apply, hc1, hc2, ite_true, one_mul, star_one,
        mul_one]
      rfl
    · intro x _ hx
      have hnot : ¬ eraseKrausCond J z y₁ x := fun hc => by
        apply hx; funext j
        have ha := hc j; have hb := hc1 j
        by_cases hj : j ∈ J
        · simp only [hj, ↓reduceDIte] at ha hb; exact ha.2.trans hb.2.symm
        · simp only [hj, ↓reduceDIte] at ha hb; exact Option.some.inj (ha.symm.trans hb)
      simp [hnot]
    · simp
  · intro x _ hx
    have hnot : ¬ eraseKrausCond J z y₂ x := fun hc => by
      apply hx; funext j
      have ha := hc j; have hb := hc2 j
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceDIte] at ha hb; exact ha.2.trans hb.2.symm
      · simp only [hj, ↓reduceDIte] at ha hb; exact Option.some.inj (ha.symm.trans hb)
    simp [conjTranspose_apply, hnot]
  · simp

/-- Uniform block erasure channel `𝓔_{q, w, n}` (`main.tex:331, 704`): uniformly randomly erases
`w` of the `n` qudits. -/
def blockErasureChannel (q w n : ℕ) (hw : w ≤ n) :
    QuantumChannel (Fin n → Fin q) (Fin n → Option (Fin q)) :=
  QuantumChannel.mix
    ((Finset.univ : Finset (Fin n)).powersetCard w)
    (fun _ => (Nat.choose n w : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by
      have hpos : 0 < Nat.choose n w := Nat.choose_pos hw
      simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'))
    (fun J => eraseSubsetChannel q n J)

theorem blockErasureChannel_apply (q w n : ℕ) (hw : w ≤ n)
    (ρ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    blockErasureChannel q w n hw ρ =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        ((Nat.choose n w : ℝ)⁻¹) • eraseSubsetChannel q n J ρ := by
  simp [blockErasureChannel]

/-- The `n`-fold i.i.d. erasure channel `𝓔_{q, δ}^{⊗ n}` on `n` qudits of dimension `q`. -/
def iidErasureChannel (q n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    QuantumChannel (Fin n → Fin q) (Fin n → Option (Fin q)) :=
  QuantumChannel.mix
    (Finset.univ : Finset (Finset (Fin n)))
    (fun J => δ ^ #J * (1 - δ) ^ (n - #J))
    (fun J _ => mul_nonneg (pow_nonneg hδ0 _) (pow_nonneg (by linarith) _))
    (by
      have hbin := add_pow δ (1 - δ) n
      rw [add_sub_cancel, one_pow] at hbin
      conv_rhs => rw [hbin]
      have hpart : ∑ J : Finset (Fin n), δ ^ #J * (1 - δ) ^ (n - #J) =
          ∑ v ∈ Finset.range (n + 1),
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
              δ ^ #J * (1 - δ) ^ (n - #J) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext J; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
          exact ⟨#J, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J), rfl⟩
        · intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro J hJa hJb
          simp only [Finset.mem_powersetCard] at hJa hJb
          exact hab (hJa.2.symm.trans hJb.2)
      rw [hpart]
      refine sum_congr rfl fun v _ => ?_
      have hsum : ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
          δ ^ #J * (1 - δ) ^ (n - #J) =
          ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
            δ ^ v * (1 - δ) ^ (n - v) :=
        sum_congr rfl fun J hJ => by rw [(Finset.mem_powersetCard.mp hJ).2]
      rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring)
    (fun J => eraseSubsetChannel q n J)

theorem iidErasureChannel_apply (q n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ρ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    iidErasureChannel q n δ hδ0 hδ1 ρ =
      ∑ J : Finset (Fin n),
        (δ ^ #J * (1 - δ) ^ (n - #J)) • eraseSubsetChannel q n J ρ := by
  simp [iidErasureChannel]

/-- Tensor-product matrix `⨂_{i : Fin n} M i` on `Fin n → ι`. -/
@[expose] def piTensorMatrix {n : ℕ} {ι : Type*} (M : Fin n → Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, M i (x i) (y i)

theorem piTensorMatrix_apply {n : ℕ} {ι : Type*} (M : Fin n → Matrix ι ι ℂ) (x y : Fin n → ι) :
    piTensorMatrix M x y = ∏ i : Fin n, M i (x i) (y i) := rfl

/-- Verification that `iidErasureChannel q n δ` acts as the exact `n`-fold tensor power
`𝓔_{q, δ}^{⊗ n}` on every product matrix `⨂_i ρ_i`. -/
theorem iidErasureChannel_piTensorMatrix (q n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ρ : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    iidErasureChannel q n δ hδ0 hδ1 (piTensorMatrix ρ) =
      piTensorMatrix (fun i => erasureChannel q δ hδ0 hδ1 (ρ i)) := by
  ext y₁ y₂
  rw [iidErasureChannel, QuantumChannel.mix_apply, Matrix.sum_apply]
  conv_rhs => rw [piTensorMatrix, Matrix.of_apply]
  by_cases hsame : erasedSet y₁ = erasedSet y₂
  · set J := erasedSet y₁
    have hget1 (i : {i : Fin n // i ∈ Jᶜ}) : (y₁ i.1).isSome := by
      have hi : i.1 ∉ erasedSet y₁ := Finset.mem_compl.mp i.2
      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Option.isSome_iff_ne_none.mpr hi
    have hget2 (i : {i : Fin n // i ∈ Jᶜ}) : (y₂ i.1).isSome := by
      have hi : i.1 ∉ erasedSet y₂ := hsame ▸ Finset.mem_compl.mp i.2
      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Option.isSome_iff_ne_none.mpr hi
    rw [Finset.sum_eq_single J]
    · rw [Matrix.smul_apply, Complex.real_smul,
        eraseSubsetChannel_apply_of_erasedSet_eq J (piTensorMatrix ρ) rfl hsame.symm]
      have hprod_split :
          ∏ i : Fin n, erasureChannel q δ hδ0 hδ1 (ρ i) (y₁ i) (y₂ i) =
            (∏ i ∈ J, ((δ : ℂ) * (ρ i).trace)) *
              (∏ i : {i : Fin n // i ∈ Jᶜ}, ((1 - δ : ℝ) : ℂ) *
                ρ i.1 ((y₁ i.1).get (hget1 i)) ((y₂ i.1).get (hget2 i))) := by
        rw [← Finset.prod_mul_prod_compl J]
        congr 1
        · refine prod_congr rfl fun i hi => ?_
          have h1 : y₁ i = none := (Finset.mem_filter.mp hi).2
          have hi2 : i ∈ erasedSet y₂ := hsame ▸ hi
          have h2 : y₂ i = none := (Finset.mem_filter.mp hi2).2
          rw [h1, h2, erasureChannel_apply_none_none]
        · rw [← Finset.prod_coe_sort Jᶜ]
          refine prod_congr rfl fun i _ => ?_
          have h1 : y₁ i.1 = some ((y₁ i.1).get (hget1 i)) := (Option.some_get _).symm
          have h2 : y₂ i.1 = some ((y₂ i.1).get (hget2 i)) := (Option.some_get _).symm
          conv_lhs => rw [h1, h2]
          exact erasureChannel_apply_some_some q δ hδ0 hδ1 (ρ i.1) _ _
      rw [hprod_split, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      have htr_prod :
          (∏ i ∈ J, (ρ i).trace) =
            ∑ z : {j : Fin n // j ∈ J} → Fin q,
              ∏ i : {j : Fin n // j ∈ J}, ρ i.1 (z i) (z i) := by
        rw [← Finset.prod_coe_sort J (fun i => (ρ i).trace)]
        simp only [Matrix.trace, diag_apply]
        exact Fintype.prod_sum fun (i : {j : Fin n // j ∈ J}) (a : Fin q) => ρ i.1 a a
      have hsum_pi :
          ∑ z : {j : Fin n // j ∈ J} → Fin q,
            piTensorMatrix ρ
              (fun j => if hj : j ∈ J then z ⟨j, hj⟩ else (y₁ j).get (by
                have : j ∉ erasedSet y₁ := hj
                simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact Option.isSome_iff_ne_none.mpr this))
              (fun j => if hj : j ∈ J then z ⟨j, hj⟩ else (y₂ j).get (by
                have : j ∉ erasedSet y₂ := hsame ▸ hj
                simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact Option.isSome_iff_ne_none.mpr this)) =
          (∏ i ∈ J, (ρ i).trace) *
            ∏ i : {i : Fin n // i ∈ Jᶜ},
              ρ i.1 ((y₁ i.1).get (hget1 i)) ((y₂ i.1).get (hget2 i)) := by
        rw [htr_prod, Finset.sum_mul]
        refine sum_congr rfl fun z _ => ?_
        rw [piTensorMatrix, Matrix.of_apply, ← Finset.prod_mul_prod_compl J]
        congr 1
        · rw [← Finset.prod_coe_sort J]
          refine prod_congr rfl fun i _ => ?_
          simp [i.2]
        · rw [← Finset.prod_coe_sort Jᶜ]
          refine prod_congr rfl fun i _ => ?_
          have hni : i.1 ∉ J := Finset.mem_compl.mp i.2
          simp [hni]
      rw [hsum_pi]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · intro J' _ hJ'
      rw [Matrix.smul_apply, eraseSubsetChannel_apply_eq_zero_of_ne J' _ (Or.inl (Ne.symm hJ')),
        smul_zero]
    · simp
  · have hL : ∑ J : Finset (Fin n),
        ((δ ^ #J * (1 - δ) ^ (n - #J)) • eraseSubsetChannel q n J (piTensorMatrix ρ)) y₁ y₂ =
        0 := by
      refine Finset.sum_eq_zero fun J _ => ?_
      rw [Matrix.smul_apply]
      have hne : erasedSet y₁ ≠ J ∨ erasedSet y₂ ≠ J := by
        by_contra h
        push Not at h
        exact hsame (h.1.trans h.2.symm)
      rw [eraseSubsetChannel_apply_eq_zero_of_ne J _ hne, smul_zero]
    have hR : ∏ i : Fin n, erasureChannel q δ hδ0 hδ1 (ρ i) (y₁ i) (y₂ i) = 0 := by
      have hex : ∃ i : Fin n, (y₁ i = none ∧ y₂ i ≠ none) ∨ (y₁ i ≠ none ∧ y₂ i = none) := by
        by_contra hall
        push Not at hall
        apply hsame; ext i
        simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h1 => (hall i).1 h1, fun h2 => by_contra fun h1 => (hall i).2 h1 h2⟩
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a₂, ha₂⟩ := Option.ne_none_iff_exists'.mp h2
        rw [h1, ha₂, erasureChannel_apply_none_some]
      · obtain ⟨a₁, ha₁⟩ := Option.ne_none_iff_exists'.mp h1
        rw [ha₁, h2, erasureChannel_apply_some_none]
    rw [hL, hR]

/-- **Binomial expansion of the i.i.d. erasure channel** (`main.tex:709-710`):
`𝓔_{q, δ}^{⊗ n} = ∑_{v=0}^n C(n, v) δ^v (1 - δ)^{n - v} 𝓔_{q, v, n}`. -/
theorem iidErasureChannel_eq_sum_blockErasure (q n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ρ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    iidErasureChannel q n δ hδ0 hδ1 ρ =
      ∑ v : Fin (n + 1),
        ((Nat.choose n v.1 : ℝ) * δ ^ v.1 * (1 - δ) ^ (n - v.1)) •
          blockErasureChannel q v.1 n (Nat.lt_succ_iff.mp v.2) ρ := by
  rw [iidErasureChannel, QuantumChannel.mix_apply]
  have hpart :
      ∑ J : Finset (Fin n), (δ ^ #J * (1 - δ) ^ (n - #J)) • eraseSubsetChannel q n J ρ =
        ∑ v : Fin (n + 1), ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard v.1,
          (δ ^ #J * (1 - δ) ^ (n - #J)) • eraseSubsetChannel q n J ρ := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext J
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, true_iff]
      exact ⟨⟨#J, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J)⟩, rfl⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro J hJa hJb
      simp only [Finset.mem_powersetCard] at hJa hJb
      exact hab (Fin.ext (hJa.2.symm.trans hJb.2))
  rw [hpart]
  refine sum_congr rfl fun v _ => ?_
  rw [blockErasureChannel_apply, Finset.smul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hcard : #J = v.1 := (Finset.mem_powersetCard.mp hJ).2
  have hpos : (Nat.choose n v.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp v.2)).ne'
  rw [hcard, smul_smul]
  congr 1
  field_simp [hpos]

/-- **Degradability of block erasure channels** (`main.tex:712`): for any `w ≤ v ≤ n`,
there exists a CPTP map `𝓓_{v|w} : L(B^n) → L(B^n)` such that
`𝓔_{q, v, n} = 𝓓_{v|w} ∘ 𝓔_{q, w, n}`. -/
theorem exists_degrading_blockErasure (q w v n : ℕ) (hwv : w ≤ v) (hvn : v ≤ n) :
    ∃ D : QuantumChannel (Fin n → Option (Fin q)) (Fin n → Option (Fin q)),
      D.comp (blockErasureChannel q w n (hwv.trans hvn)) = blockErasureChannel q v n hvn := by
  let eraseMore (K : Finset (Fin n)) (J : Finset (Fin n)) (_hKJ : Disjoint K J)
      (z : {j : Fin n // j ∈ K} → Fin q) :
      Matrix (Fin n → Option (Fin q)) (Fin n → Option (Fin q)) ℂ :=
    Matrix.of fun y' y =>
      if erasedSet y = J ∧
        (∀ j : Fin n, if hk : j ∈ K then y' j = none ∧ y j = some (z ⟨j, hk⟩) else y' j = y j)
      then 1 else 0
  let keepOther : Matrix (Fin n → Option (Fin q)) (Fin n → Option (Fin q)) ℂ :=
    Matrix.of fun y' y => if y' = y ∧ #(erasedSet y) ≠ w then 1 else 0
  let Idx := Option (Σ (J : {J : Finset (Fin n) // #J = w}),
    Σ (K : {K : Finset (Fin n) // #K = v - w ∧ Disjoint K J.1}),
      ({j : Fin n // j ∈ K.1} → Fin q))
  have hc_pos : 0 < Nat.choose (n - w) (v - w) :=
    Nat.choose_pos (Nat.sub_le_sub_right hvn w)
  let c : ℝ := ((Nat.choose (n - w) (v - w) : ℝ)⁻¹).sqrt
  have hc_sq : (c : ℂ) * (c : ℂ) = ((Nat.choose (n - w) (v - w) : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  let K_op : Idx → Matrix (Fin n → Option (Fin q)) (Fin n → Option (Fin q)) ℂ :=
    fun idx => match idx with
      | none => keepOther
      | some ⟨J, K, z⟩ => (c : ℂ) • eraseMore K.1 J.1 K.2.2 z
  have hK_complete : ∑ idx : Idx, (K_op idx)ᴴ * K_op idx = 1 := by
    ext y₁ y₂
    rw [Matrix.sum_apply, Fintype.sum_option, Matrix.one_apply]
    have hkeep : (keepOtherᴴ * keepOther) y₁ y₂ =
        if y₁ = y₂ ∧ #(erasedSet y₁) ≠ w then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single y₁]
      · simp only [keepOther, conjTranspose_apply, Matrix.of_apply]
        by_cases h1 : #(erasedSet y₁) ≠ w
        · by_cases h12 : y₁ = y₂
          · subst h12; simp [h1]
          · simp [h1, h12]
        · simp [h1]
      · intro y' _ hy'; simp [keepOther, conjTranspose_apply, hy']
      · simp
    have hsome : (∑ p : Σ (J : {J : Finset (Fin n) // #J = w}),
          Σ (K : {K : Finset (Fin n) // #K = v - w ∧ Disjoint K J.1}),
            ({j : Fin n // j ∈ K.1} → Fin q),
          ((K_op (some p))ᴴ * K_op (some p)) y₁ y₂) =
        if y₁ = y₂ ∧ #(erasedSet y₁) = w then 1 else 0 := by
      rw [Fintype.sum_sigma]
      by_cases hw1 : #(erasedSet y₁) = w
      · let J₁ : {J : Finset (Fin n) // #J = w} := ⟨erasedSet y₁, hw1⟩
        rw [Finset.sum_eq_single J₁]
        · rw [Fintype.sum_sigma]
          have hKterm (K : {K : Finset (Fin n) // #K = v - w ∧ Disjoint K J₁.1}) :
              ∑ z : {j : Fin n // j ∈ K.1} → Fin q,
                ((K_op (some ⟨J₁, K, z⟩))ᴴ * K_op (some ⟨J₁, K, z⟩)) y₁ y₂ =
                if y₁ = y₂ then ((Nat.choose (n - w) (v - w) : ℝ)⁻¹ : ℂ) else 0 := by
            let z₁ : {j : Fin n // j ∈ K.1} → Fin q := fun ⟨j, hj⟩ => (y₁ j).get (by
              have hnj : j ∉ erasedSet y₁ := Finset.disjoint_left.mp K.2.2 hj
              simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnj
              exact Option.isSome_iff_ne_none.mpr hnj)
            let y'₁ : Fin n → Option (Fin q) := fun j => if j ∈ K.1 then none else y₁ j
            have hc1 : erasedSet y₁ = J₁.1 ∧
                (∀ j : Fin n, if hk : j ∈ K.1 then y'₁ j = none ∧ y₁ j = some (z₁ ⟨j, hk⟩)
                  else y'₁ j = y₁ j) := by
              refine ⟨rfl, fun j => ?_⟩
              by_cases hk : j ∈ K.1
              · simp [hk, y'₁, z₁]
              · simp [hk, y'₁]
            rw [Finset.sum_eq_single z₁]
            · simp only [K_op, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
              have hmul :
                  ((eraseMore K.1 J₁.1 K.2.2 z₁)ᴴ * eraseMore K.1 J₁.1 K.2.2 z₁) y₁ y₂ =
                  if y₁ = y₂ then 1 else 0 := by
                rw [Matrix.mul_apply, Finset.sum_eq_single y'₁]
                · simp only [eraseMore, conjTranspose_apply, Matrix.of_apply, hc1]
                  by_cases h12 : y₁ = y₂
                  · subst h12; simp [hc1]
                  · simp only [h12, ite_false]
                    have hnot : ¬ (erasedSet y₂ = J₁.1 ∧ ∀ j : Fin n,
                        if hk : j ∈ K.1 then y'₁ j = none ∧ y₂ j = some (z₁ ⟨j, hk⟩)
                        else y'₁ j = y₂ j) := fun hc2 => by
                      apply h12; funext j
                      have ha := hc1.2 j; have hb := hc2.2 j
                      by_cases hk : j ∈ K.1
                      · simp only [hk, ↓reduceDIte] at ha hb; exact ha.2.trans hb.2.symm
                      · simp only [hk, ↓reduceDIte] at ha hb; exact ha.symm.trans hb
                    simp [hnot]
                · intro y' _ hy'
                  simp only [eraseMore, conjTranspose_apply, Matrix.of_apply]
                  have hnot : ¬ (erasedSet y₁ = J₁.1 ∧ ∀ j : Fin n,
                      if hk : j ∈ K.1 then y' j = none ∧ y₁ j = some (z₁ ⟨j, hk⟩)
                      else y' j = y₁ j) := by
                    intro hc; apply hy'; funext j
                    have hcj := hc.2 j
                    by_cases hk : j ∈ K.1
                    · simp only [hk, ↓reduceDIte] at hcj; simp [y'₁, hk, hcj.1]
                    · simp only [hk, ↓reduceDIte] at hcj; simp [y'₁, hk, hcj]
                  simp [hnot]
                · simp
              rw [hmul]
              by_cases h12 : y₁ = y₂
              · subst h12; simp [hc_sq]
              · simp [h12]
            · intro z _ hz
              simp only [K_op, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_apply, smul_eq_mul]
              suffices h0 :
                  ((eraseMore K.1 J₁.1 K.2.2 z)ᴴ * eraseMore K.1 J₁.1 K.2.2 z) y₁ y₂ = 0 by
                rw [h0, mul_zero, mul_zero]
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun y' _ => ?_
              simp only [eraseMore, conjTranspose_apply, Matrix.of_apply]
              have hnot : ¬ (erasedSet y₁ = J₁.1 ∧ ∀ j : Fin n,
                  if hk : j ∈ K.1 then y' j = none ∧ y₁ j = some (z ⟨j, hk⟩)
                  else y' j = y₁ j) := by
                intro hc; apply hz; funext ⟨j, hj⟩
                have ha := hc1.2 j; have hb := hc.2 j
                simp only [hj, ↓reduceDIte] at ha hb
                exact Option.some.inj (hb.2.symm.trans ha.2)
              simp [hnot]
            · simp
          simp_rw [hKterm]
          by_cases h12 : y₁ = y₂
          · subst h12
            simp only [ite_true, hw1, and_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcardK : Fintype.card {K : Finset (Fin n) // #K = v - w ∧ Disjoint K J₁.1} =
                Nat.choose (n - w) (v - w) := by
              have heq : Fintype.card {K : Finset (Fin n) // #K = v - w ∧ Disjoint K J₁.1} =
                  #(J₁.1ᶜ.powersetCard (v - w)) := by
                rw [← Fintype.card_coe]
                refine Fintype.card_congr
                  { toFun := fun K => ⟨K.1, Finset.mem_powersetCard.mpr
                      ⟨Finset.subset_compl_iff_disjoint_right.mpr K.2.2, K.2.1⟩⟩
                    invFun := fun K => ⟨K.1, (Finset.mem_powersetCard.mp K.2).2,
                      Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powersetCard.mp K.2).1⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              rw [heq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, J₁.2]
            rw [hcardK]
            simp only [Complex.ofReal_natCast]
            exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc_pos.ne')
          · simp [h12]
        · intro J _ hJ
          rw [Fintype.sum_sigma]
          refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun z _ => ?_
          simp only [K_op, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
            smul_eq_mul]
          suffices h0 : ((eraseMore K.1 J.1 K.2.2 z)ᴴ * eraseMore K.1 J.1 K.2.2 z) y₁ y₂ = 0 by
            rw [h0, mul_zero, mul_zero]
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hne : erasedSet y₁ ≠ J.1 := fun h => hJ (Subtype.ext h.symm)
          simp [eraseMore, conjTranspose_apply, hne]
        · simp
      · simp only [hw1, and_false, ite_false]
        refine Finset.sum_eq_zero fun J _ => ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun z _ => ?_
        simp only [K_op, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
          smul_eq_mul]
        suffices h0 : ((eraseMore K.1 J.1 K.2.2 z)ᴴ * eraseMore K.1 J.1 K.2.2 z) y₁ y₂ = 0 by
          rw [h0, mul_zero, mul_zero]
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y' _ => ?_
        have hne : erasedSet y₁ ≠ J.1 := fun h => hw1 (h ▸ J.2)
        simp [eraseMore, conjTranspose_apply, hne]
    change (keepOtherᴴ * keepOther) y₁ y₂ + _ = _
    rw [hkeep, hsome]
    by_cases h12 : y₁ = y₂
    · subst h12
      by_cases hw1 : #(erasedSet y₁) = w <;> simp [hw1]
    · simp [h12]
  let D := QuantumChannel.ofKraus Finset.univ K_op hK_complete
  refine ⟨D, ?_⟩
  ext ρ y₁ y₂
  change (D.comp (blockErasureChannel q w n (hwv.trans hvn))) ρ y₁ y₂ =
    blockErasureChannel q v n hvn ρ y₁ y₂
  rw [QuantumChannel.comp_apply, blockErasureChannel_apply, D.map_sum,
    blockErasureChannel_apply, Matrix.sum_apply, Matrix.sum_apply]
  have hDJ (J : Finset (Fin n)) (hJw : #J = w) :
      D (eraseSubsetChannel q n J ρ) y₁ y₂ =
        ∑ K ∈ (Jᶜ.powersetCard (v - w)),
          ((Nat.choose (n - w) (v - w) : ℝ)⁻¹ : ℂ) * eraseSubsetChannel q n (J ∪ K) ρ y₁ y₂ := by
    change (QuantumChannel.ofKraus Finset.univ K_op hK_complete)
        (eraseSubsetChannel q n J ρ) y₁ y₂ = _
    rw [QuantumChannel.ofKraus_apply, Matrix.sum_apply, Fintype.sum_option]
    have hnone : (keepOther * eraseSubsetChannel q n J ρ * keepOtherᴴ) y₁ y₂ = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u₂ _ => ?_
      rw [Matrix.mul_apply]
      by_cases hu₂ : #(erasedSet u₂) = w
      · simp [keepOther, conjTranspose_apply, hu₂]
      · suffices h0 : ∑ u₁, keepOther y₁ u₁ * eraseSubsetChannel q n J ρ u₁ u₂ = 0 by
          rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun u₁ _ => ?_
        have hne : erasedSet u₂ ≠ J := fun h => hu₂ (h ▸ hJw)
        rw [eraseSubsetChannel_apply_eq_zero_of_ne J ρ (Or.inr hne), mul_zero]
    rw [hnone, zero_add, Fintype.sum_sigma]
    let Jsub : {J' : Finset (Fin n) // #J' = w} := ⟨J, hJw⟩
    rw [Finset.sum_eq_single Jsub]
    · rw [Fintype.sum_sigma]
      let eK : {K : Finset (Fin n) // #K = v - w ∧ Disjoint K J} ≃
          ↥(Jᶜ.powersetCard (v - w)) :=
        { toFun := fun K => ⟨K.1, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_compl_iff_disjoint_right.mpr K.2.2, K.2.1⟩⟩
          invFun := fun K => ⟨K.1, (Finset.mem_powersetCard.mp K.2).2,
            Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powersetCard.mp K.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_coe_sort (Jᶜ.powersetCard (v - w))]
      refine Fintype.sum_equiv eK _ _ fun K => ?_
      have hterm :
          ∑ z : {j : Fin n // j ∈ K.1} → Fin q,
            (K_op (some ⟨Jsub, K, z⟩) * eraseSubsetChannel q n J ρ *
              (K_op (some ⟨Jsub, K, z⟩))ᴴ) y₁ y₂ =
          ((Nat.choose (n - w) (v - w) : ℝ)⁻¹ : ℂ) *
            eraseSubsetChannel q n (J ∪ K.1) ρ y₁ y₂ := by
        have hsmul : ∀ z : {j : Fin n // j ∈ K.1} → Fin q,
            (K_op (some ⟨Jsub, K, z⟩) * eraseSubsetChannel q n J ρ *
              (K_op (some ⟨Jsub, K, z⟩))ᴴ) y₁ y₂ =
            ((Nat.choose (n - w) (v - w) : ℝ)⁻¹ : ℂ) *
              (eraseMore K.1 J K.2.2 z * eraseSubsetChannel q n J ρ *
                (eraseMore K.1 J K.2.2 z)ᴴ) y₁ y₂ := fun z => by
          simp only [K_op, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul,
            Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          calc
            (c : ℂ) * ((c : ℂ) * (eraseMore K.1 J K.2.2 z * eraseSubsetChannel q n J ρ *
                (eraseMore K.1 J K.2.2 z)ᴴ) y₁ y₂)
                = ((c : ℂ) * (c : ℂ)) * (eraseMore K.1 J K.2.2 z * eraseSubsetChannel q n J ρ *
                    (eraseMore K.1 J K.2.2 z)ᴴ) y₁ y₂ := by ring
            _ = _ := by rw [hc_sq]
        simp_rw [hsmul, ← Finset.mul_sum]
        congr 1
        change ∑ z : {j : Fin n // j ∈ K.1} → Fin q,
            (eraseMore K.1 J K.2.2 z * eraseSubsetChannel q n J ρ *
              (eraseMore K.1 J K.2.2 z)ᴴ) y₁ y₂ =
          eraseSubsetChannel q n (J ∪ K.1) ρ y₁ y₂
        by_cases hI : erasedSet y₁ = J ∪ K.1 ∧ erasedSet y₂ = J ∪ K.1
        · obtain ⟨hI1, hI2⟩ := hI
          rw [eraseSubsetChannel_apply_of_erasedSet_eq (J ∪ K.1) ρ hI1 hI2]
          have hpair (z : {j : Fin n // j ∈ K.1} → Fin q) :
              (eraseMore K.1 J K.2.2 z * eraseSubsetChannel q n J ρ *
                (eraseMore K.1 J K.2.2 z)ᴴ) y₁ y₂ =
              ∑ zJ : {j : Fin n // j ∈ J} → Fin q,
                ρ (fun j => if hj : j ∈ J then zJ ⟨j, hj⟩
                    else if hk : j ∈ K.1 then z ⟨j, hk⟩
                    else (y₁ j).get (by
                      have : j ∉ erasedSet y₁ := hI1.symm ▸ (by simp [hj, hk])
                      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
                      exact Option.isSome_iff_ne_none.mpr this))
                  (fun j => if hj : j ∈ J then zJ ⟨j, hj⟩
                    else if hk : j ∈ K.1 then z ⟨j, hk⟩
                    else (y₂ j).get (by
                      have : j ∉ erasedSet y₂ := hI2.symm ▸ (by simp [hj, hk])
                      simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
                      exact Option.isSome_iff_ne_none.mpr this)) := by
            let u₁ : Fin n → Option (Fin q) := fun j =>
              if hk : j ∈ K.1 then some (z ⟨j, hk⟩) else y₁ j
            let u₂ : Fin n → Option (Fin q) := fun j =>
              if hk : j ∈ K.1 then some (z ⟨j, hk⟩) else y₂ j
            have hu₁_set : erasedSet u₁ = J := by
              ext j
              simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and, u₁]
              by_cases hk : j ∈ K.1
              · simp only [hk, ↓reduceDIte, reduceCtorEq, false_iff]
                exact Finset.disjoint_left.mp K.2.2 hk
              · simp only [hk, ↓reduceDIte]
                have := Finset.ext_iff.mp hI1 j
                simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, hk, or_false] at this
                exact this
            have hu₂_set : erasedSet u₂ = J := by
              ext j
              simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and, u₂]
              by_cases hk : j ∈ K.1
              · simp only [hk, ↓reduceDIte, reduceCtorEq, false_iff]
                exact Finset.disjoint_left.mp K.2.2 hk
              · simp only [hk, ↓reduceDIte]
                have := Finset.ext_iff.mp hI2 j
                simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, hk, or_false] at this
                exact this
            have hc1 : erasedSet u₁ = J ∧ ∀ j, if hk : j ∈ K.1 then y₁ j = none ∧
                u₁ j = some (z ⟨j, hk⟩) else y₁ j = u₁ j := by
              refine ⟨hu₁_set, fun j => ?_⟩
              by_cases hk : j ∈ K.1
              · have hj1 : j ∈ erasedSet y₁ := hI1.symm ▸ Finset.mem_union_right J hk
                simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
                simp [hk, hj1, u₁]
              · simp [hk, u₁]
            have hc2 : erasedSet u₂ = J ∧ ∀ j, if hk : j ∈ K.1 then y₂ j = none ∧
                u₂ j = some (z ⟨j, hk⟩) else y₂ j = u₂ j := by
              refine ⟨hu₂_set, fun j => ?_⟩
              by_cases hk : j ∈ K.1
              · have hj2 : j ∈ erasedSet y₂ := hI2.symm ▸ Finset.mem_union_right J hk
                simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj2
                simp [hk, hj2, u₂]
              · simp [hk, u₂]
            rw [Matrix.mul_apply, Finset.sum_eq_single u₂]
            · rw [Matrix.mul_apply, Finset.sum_eq_single u₁]
              · have hm1 : eraseMore K.1 J K.2.2 z y₁ u₁ = 1 := by simp [eraseMore, hc1]
                have hm2 : (eraseMore K.1 J K.2.2 z)ᴴ u₂ y₂ = 1 := by
                  simp [eraseMore, conjTranspose_apply, hc2]
                rw [hm1, hm2, one_mul, mul_one]
                change eraseSubsetChannel q n J ρ u₁ u₂ = _
                rw [eraseSubsetChannel_apply_of_erasedSet_eq J ρ hu₁_set hu₂_set]
                refine sum_congr rfl fun zJ _ => ?_
                congr 1 <;> funext j <;> by_cases hj : j ∈ J
                · simp [hj]
                · by_cases hk : j ∈ K.1 <;> simp [hj, hk, u₁]
                · simp [hj]
                · by_cases hk : j ∈ K.1 <;> simp [hj, hk, u₂]
              · intro u _ hu
                have hnot : ¬ (erasedSet u = J ∧ ∀ j, if hk : j ∈ K.1 then y₁ j = none ∧
                    u j = some (z ⟨j, hk⟩) else y₁ j = u j) := fun hc => by
                  apply hu; funext j
                  have ha := hc.2 j
                  by_cases hk : j ∈ K.1
                  · simp only [hk, ↓reduceDIte] at ha; simp [u₁, hk, ha.2]
                  · simp only [hk, ↓reduceDIte] at ha; simp [u₁, hk, ha]
                simp [eraseMore, hnot]
              · simp
            · intro u _ hu
              have hnot : ¬ (erasedSet u = J ∧ ∀ j, if hk : j ∈ K.1 then y₂ j = none ∧
                  u j = some (z ⟨j, hk⟩) else y₂ j = u j) := fun hc => by
                apply hu; funext j
                have ha := hc.2 j
                by_cases hk : j ∈ K.1
                · simp only [hk, ↓reduceDIte] at ha; simp [u₂, hk, ha.2]
                · simp only [hk, ↓reduceDIte] at ha; simp [u₂, hk, ha]
              simp [eraseMore, conjTranspose_apply, hnot]
            · simp
          simp_rw [hpair]
          let eZ : (({j : Fin n // j ∈ K.1} → Fin q) × ({j : Fin n // j ∈ J} → Fin q)) ≃
              ({j : Fin n // j ∈ J ∪ K.1} → Fin q) :=
            { toFun := fun ⟨zK, zJ⟩ ⟨j, hj⟩ =>
                if hJ : j ∈ J then zJ ⟨j, hJ⟩
                else zK ⟨j, (Finset.mem_union.mp hj).resolve_left hJ⟩
              invFun := fun zJK =>
                (fun ⟨j, hk⟩ => zJK ⟨j, Finset.mem_union_right J hk⟩,
                 fun ⟨j, hj⟩ => zJK ⟨j, Finset.mem_union_left K.1 hj⟩)
              left_inv := fun ⟨zK, zJ⟩ => by
                refine Prod.ext ?_ ?_
                · funext ⟨j, hk⟩
                  have hnj : j ∉ J := Finset.disjoint_left.mp K.2.2 hk
                  simp [hnj]
                · funext ⟨j, hj⟩; simp [hj]
              right_inv := fun zJK => by
                funext ⟨j, hj⟩
                by_cases hJ : j ∈ J <;> simp [hJ] }
          rw [← eZ.sum_comp, Fintype.sum_prod_type]
          refine sum_congr rfl fun zK _ => sum_congr rfl fun zJ _ => ?_
          congr 1 <;> funext j <;> by_cases hj : j ∈ J
          · simp [hj, Finset.mem_union_left K.1 hj, eZ]
          · by_cases hk : j ∈ K.1
            · simp [hj, hk, Finset.mem_union_right J hk, eZ]
            · have hnjk : j ∉ J ∪ K.1 := by simp [hj, hk]
              simp [hj, hk, hnjk]
          · simp [hj, Finset.mem_union_left K.1 hj, eZ]
          · by_cases hk : j ∈ K.1
            · simp [hj, hk, Finset.mem_union_right J hk, eZ]
            · have hnjk : j ∉ J ∪ K.1 := by simp [hj, hk]
              simp [hj, hk, hnjk]
        · have hne : erasedSet y₁ ≠ J ∪ K.1 ∨ erasedSet y₂ ≠ J ∪ K.1 := by
            by_contra h; push Not at h; exact hI h
          rw [eraseSubsetChannel_apply_eq_zero_of_ne (J ∪ K.1) ρ hne]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun u₂ _ => ?_
          rw [Matrix.mul_apply]
          rcases hne with h1 | h2
          · suffices h0 : ∑ u₁, eraseMore K.1 J K.2.2 z y₁ u₁ *
                eraseSubsetChannel q n J ρ u₁ u₂ = 0 by rw [h0, zero_mul]
            refine Finset.sum_eq_zero fun u₁ _ => ?_
            have hnot : ¬ (erasedSet u₁ = J ∧ ∀ j, if hk : j ∈ K.1 then y₁ j = none ∧
                u₁ j = some (z ⟨j, hk⟩) else y₁ j = u₁ j) := fun hc => by
              apply h1; ext j
              simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              have hcj := hc.2 j
              by_cases hk : j ∈ K.1
              · simp only [hk, ↓reduceDIte] at hcj; simp [hcj.1, hk]
              · simp only [hk, ↓reduceDIte] at hcj
                rw [hcj]
                have hmem : j ∈ J ↔ u₁ j = none := by rw [← hc.1]; simp [erasedSet]
                simp [hmem, hk]
            simp [eraseMore, hnot]
          · have hnot : ¬ (erasedSet u₂ = J ∧ ∀ j, if hk : j ∈ K.1 then y₂ j = none ∧
                u₂ j = some (z ⟨j, hk⟩) else y₂ j = u₂ j) := fun hc => by
              apply h2; ext j
              simp only [erasedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              have hcj := hc.2 j
              by_cases hk : j ∈ K.1
              · simp only [hk, ↓reduceDIte] at hcj; simp [hcj.1, hk]
              · simp only [hk, ↓reduceDIte] at hcj
                rw [hcj]
                have hmem : j ∈ J ↔ u₂ j = none := by rw [← hc.1]; simp [erasedSet]
                simp [hmem, hk]
            simp [eraseMore, conjTranspose_apply, hnot]
      exact hterm
    · intro J' _ hJ'
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun z _ => ?_
      simp only [K_op, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul, Matrix.smul_apply,
        smul_eq_mul]
      suffices h0 : (eraseMore K.1 J'.1 K.2.2 z * eraseSubsetChannel q n J ρ *
          (eraseMore K.1 J'.1 K.2.2 z)ᴴ) y₁ y₂ = 0 by rw [h0, mul_zero, mul_zero]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u₂ _ => ?_
      rw [Matrix.mul_apply]
      by_cases hu₂ : erasedSet u₂ = J'.1
      · have hne : erasedSet u₂ ≠ J := by
          intro h; exact hJ' (Subtype.ext (hu₂.symm.trans h))
        suffices h0 : ∑ u₁, eraseMore K.1 J'.1 K.2.2 z y₁ u₁ *
            eraseSubsetChannel q n J ρ u₁ u₂ = 0 by rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun u₁ _ => ?_
        rw [eraseSubsetChannel_apply_eq_zero_of_ne J ρ (Or.inr hne), mul_zero]
      · simp [eraseMore, conjTranspose_apply, hu₂]
    · simp
  have hLHS : ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        D (((Nat.choose n w : ℝ)⁻¹) • eraseSubsetChannel q n J ρ) y₁ y₂ =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        ∑ K ∈ Jᶜ.powersetCard (v - w),
          (((Nat.choose n w : ℝ) * (Nat.choose (n - w) (v - w) : ℝ))⁻¹ : ℂ) *
            eraseSubsetChannel q n (J ∪ K) ρ y₁ y₂ := by
    refine sum_congr rfl fun J hJ => ?_
    rw [D.map_real_smul, Matrix.smul_apply, Complex.real_smul,
      hDJ J (Finset.mem_powersetCard.mp hJ).2, Finset.mul_sum]
    refine sum_congr rfl fun K _ => ?_
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv]
    ring
  rw [hLHS]
  have hcount :
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        ∑ K ∈ Jᶜ.powersetCard (v - w),
          (((Nat.choose n w : ℝ) * (Nat.choose (n - w) (v - w) : ℝ))⁻¹ : ℂ) *
            eraseSubsetChannel q n (J ∪ K) ρ y₁ y₂ =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
        ∑ _J ∈ I.powersetCard w,
          (((Nat.choose n w : ℝ) * (Nat.choose (n - w) (v - w) : ℝ))⁻¹ : ℂ) *
            eraseSubsetChannel q n I ρ y₁ y₂ := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨J, K⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp ⊢
      have hdisj : Disjoint J K :=
        (Finset.subset_compl_iff_disjoint_right.mp hp.2.1).symm
      refine ⟨?_, Finset.subset_union_left, hp.1⟩
      rw [Finset.card_union_of_disjoint hdisj, hp.1, hp.2.2]
      omega
    · rintro ⟨J₁, K₁⟩ hp₁ ⟨J₂, K₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hU, hJ⟩ := heq
      subst hJ
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
      have hd1 : Disjoint J₁ K₁ := (Finset.subset_compl_iff_disjoint_right.mp hp₁.2.1).symm
      have hd2 : Disjoint J₁ K₂ := (Finset.subset_compl_iff_disjoint_right.mp hp₂.2.1).symm
      have hK : K₁ = K₂ := by
        calc
          K₁ = (J₁ ∪ K₁) \ J₁ := (Finset.union_sdiff_cancel_left hd1).symm
          _ = (J₁ ∪ K₂) \ J₁ := by rw [hU]
          _ = K₂ := Finset.union_sdiff_cancel_left hd2
      subst hK; rfl
    · rintro ⟨I, J⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
      refine ⟨⟨J, I \ J⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨hp.2.2, Finset.subset_compl_iff_disjoint_right.mpr Finset.sdiff_disjoint, ?_⟩
        rw [Finset.card_sdiff_of_subset hp.2.1, hp.1, hp.2.2]
      · simp [Finset.union_sdiff_of_subset hp.2.1]
    · rintro ⟨J, K⟩ _; rfl
  rw [hcount]
  refine sum_congr rfl fun I hI => ?_
  have hIv : #I = v := (Finset.mem_powersetCard.mp hI).2
  rw [Finset.sum_const, Finset.card_powersetCard, hIv, nsmul_eq_mul, Matrix.smul_apply,
    Complex.real_smul, ← mul_assoc]
  congr 1
  have hbinom : Nat.choose n w * Nat.choose (n - w) (v - w) = Nat.choose n v * Nat.choose v w :=
    (Nat.choose_mul (n := n) hwv).symm
  have hpos_nw : (Nat.choose n w : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hwv.trans hvn)).ne'
  have hpos_rem : (Nat.choose (n - w) (v - w) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hc_pos.ne'
  have hpos2 : (Nat.choose n v : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hvn).ne'
  have hbinomC : (Nat.choose n w : ℂ) * (Nat.choose (n - w) (v - w) : ℂ) =
      (Nat.choose n v : ℂ) * (Nat.choose v w : ℂ) := by exact_mod_cast hbinom
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp [hpos_nw, hpos_rem, hpos2]
  linear_combination -hbinomC

end ErasureChannels

end Papers.arxiv_2202_02184
