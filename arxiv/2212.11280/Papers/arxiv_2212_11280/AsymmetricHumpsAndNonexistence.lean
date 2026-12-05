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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Asymmetric Multi-Hump Poincaré Factorizations, Theorem 2.5, and Nonexistence (Lemma 2.2)

General alternating multi-hump Poincaré chains `humpChainAB` and `humpChainBA`, cyclic shear
conjugacies, general `AB`/`BA` and asymmetric `(m + 1, m)`/`(m, m + 1)` flow factorizations,
Theorem 2.5 (`\label{th2.5}`, `(ii.39)` and `(ii.40)`), and Lemma 2.2: constant
counterexample to `(i)`, true nonconstant uniqueness repair for `k + ℓ = 1`, and nonexistence of
`T`-periodic coexistence states for `k + ℓ = 3` (`arXiv:2212.11280v1`, `LG-MH-Z4.tex`). -/

public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral Real Set

/-! ### 1. General Alternating Multi-Hump Chains and Shear Conjugacies -/
/-- `betaShear lam B` is injective on `ℝ × ℝ`. -/
theorem betaShear_injective (lam B : ℝ) : Injective (betaShear lam B) :=
  (show LeftInverse (betaShear (-lam) B) (betaShear lam B) from betaShear_inv lam B).injective
/-- Characterization of `(1, 1)` as the unique preimage of `(1, 1)` under `betaShear`. -/
theorem betaShear_eq_one_iff (lam B : ℝ) {p : ℝ × ℝ} : betaShear lam B p = (1, 1) ↔ p = (1, 1) :=
  ⟨fun h ↦ betaShear_injective lam B (h.trans (by ext <;> simp [betaShear_apply])),
   by rintro rfl; ext <;> simp [betaShear_apply]⟩

/-- Composite `m`-hump `AB` Poincaré chain folding `singleHumpMapAB lam (A i) (B i)`. -/
noncomputable def humpChainAB (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Fin.foldl m (fun q i ↦ singleHumpMapAB lam (A i) (B i) q) p
theorem humpChainAB_def (lam : ℝ) (m : ℕ) : humpChainAB lam m =
    fun A B p ↦ Fin.foldl m (fun q i ↦ singleHumpMapAB lam (A i) (B i) q) p := by rfl
theorem humpChainAB_apply (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) :
    humpChainAB lam m A B p = Fin.foldl m (fun q i ↦ singleHumpMapAB lam (A i) (B i) q) p := by
  rfl
@[simp] theorem humpChainAB_zero (lam : ℝ) (A B : Fin 0 → ℝ) (p : ℝ × ℝ) :
    humpChainAB lam 0 A B p = p := by simp [humpChainAB]
theorem humpChainAB_succ (lam : ℝ) (m : ℕ) (A B : Fin (m + 1) → ℝ) (p : ℝ × ℝ) :
    humpChainAB lam (m + 1) A B p = humpChainAB lam m (fun i ↦ A i.succ) (fun i ↦ B i.succ)
      (singleHumpMapAB lam (A 0) (B 0) p) := by simp only [humpChainAB_apply, Fin.foldl_succ]
theorem humpChainAB_succ_last (lam : ℝ) (m : ℕ) (A B : Fin (m + 1) → ℝ) (p : ℝ × ℝ) :
    humpChainAB lam (m + 1) A B p = singleHumpMapAB lam (A (Fin.last m)) (B (Fin.last m))
      (humpChainAB lam m (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) p) := by
  simp only [humpChainAB_apply, Fin.foldl_succ_last]
@[simp] theorem humpChainAB_one (lam : ℝ) (A B : Fin 1 → ℝ) (p : ℝ × ℝ) :
    humpChainAB lam 1 A B p = singleHumpMapAB lam (A 0) (B 0) p := by
  rw [humpChainAB_succ, humpChainAB_zero]
theorem humpChainAB_const_eq_iterate (lam A B : ℝ) (m : ℕ) (p : ℝ × ℝ) :
    humpChainAB lam m (fun _ ↦ A) (fun _ ↦ B) p = (singleHumpMapAB lam A B)^[m] p := by
  induction m with | zero => simp | succ _ ih => rw [humpChainAB_succ_last, iterate_succ_apply', ih]
theorem humpChainAB_eq_one_mul (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) :
    humpChainAB lam m A B p = humpChainAB 1 m (fun i ↦ lam * A i) (fun i ↦ lam * B i) p := by
  induction m generalizing p with | zero => simp | succ _ ih =>
    rw [humpChainAB_succ, humpChainAB_succ, singleHumpMapAB_eq_one_mul]; exact ih _ _ _

/-- Composite `m`-hump `BA` Poincaré chain folding `singleHumpMapBA lam (A i) (B i)`. -/
noncomputable def humpChainBA (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Fin.foldl m (fun q i ↦ singleHumpMapBA lam (A i) (B i) q) p
theorem humpChainBA_def (lam : ℝ) (m : ℕ) : humpChainBA lam m =
    fun A B p ↦ Fin.foldl m (fun q i ↦ singleHumpMapBA lam (A i) (B i) q) p := by rfl
theorem humpChainBA_apply (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) :
    humpChainBA lam m A B p = Fin.foldl m (fun q i ↦ singleHumpMapBA lam (A i) (B i) q) p := by
  rfl
@[simp] theorem humpChainBA_zero (lam : ℝ) (A B : Fin 0 → ℝ) (p : ℝ × ℝ) :
    humpChainBA lam 0 A B p = p := by simp [humpChainBA]
theorem humpChainBA_succ (lam : ℝ) (m : ℕ) (A B : Fin (m + 1) → ℝ) (p : ℝ × ℝ) :
    humpChainBA lam (m + 1) A B p = humpChainBA lam m (fun i ↦ A i.succ) (fun i ↦ B i.succ)
      (singleHumpMapBA lam (A 0) (B 0) p) := by simp only [humpChainBA_apply, Fin.foldl_succ]
theorem humpChainBA_succ_last (lam : ℝ) (m : ℕ) (A B : Fin (m + 1) → ℝ) (p : ℝ × ℝ) :
    humpChainBA lam (m + 1) A B p = singleHumpMapBA lam (A (Fin.last m)) (B (Fin.last m))
      (humpChainBA lam m (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) p) := by
  simp only [humpChainBA_apply, Fin.foldl_succ_last]
@[simp] theorem humpChainBA_one (lam : ℝ) (A B : Fin 1 → ℝ) (p : ℝ × ℝ) :
    humpChainBA lam 1 A B p = singleHumpMapBA lam (A 0) (B 0) p := by
  rw [humpChainBA_succ, humpChainBA_zero]
theorem humpChainBA_const_eq_iterate (lam A B : ℝ) (m : ℕ) (p : ℝ × ℝ) :
    humpChainBA lam m (fun _ ↦ A) (fun _ ↦ B) p = (singleHumpMapBA lam A B)^[m] p := by
  induction m with | zero => simp | succ _ ih => rw [humpChainBA_succ_last, iterate_succ_apply', ih]
theorem humpChainBA_eq_one_mul (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) :
    humpChainBA lam m A B p = humpChainBA 1 m (fun i ↦ lam * A i) (fun i ↦ lam * B i) p := by
  induction m generalizing p with | zero => simp | succ _ ih =>
    rw [humpChainBA_succ, humpChainBA_succ, singleHumpMapBA_eq_one_mul]; exact ih _ _ _

/-- Reverse-order inverse: `humpChainBA (-lam)` with reversed weights inverts `humpChainAB`. -/
theorem humpChainBA_neg_rev_comp_AB (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) :
    humpChainBA (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev) (humpChainAB lam m A B p) = p := by
  induction m with | zero => simp | succ _ ih =>
    rw [humpChainAB_succ_last, humpChainBA_succ, Fin.rev_zero, singleHumpMapBA_neg_comp_AB]
    simpa only [Fin.rev_succ] using ih (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc)
/-- Reverse-order inverse: `humpChainAB (-lam)` with reversed weights inverts `humpChainBA`. -/
theorem humpChainAB_neg_rev_comp_BA (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) (p : ℝ × ℝ) :
    humpChainAB (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev) (humpChainBA lam m A B p) = p := by
  induction m with | zero => simp | succ _ ih =>
    rw [humpChainBA_succ_last, humpChainAB_succ, Fin.rev_zero, singleHumpMapAB_neg_comp_BA]
    simpa only [Fin.rev_succ] using ih (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc)
theorem mapsTo_humpChainAB_posQuadrant (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    MapsTo (humpChainAB lam m A B) posQuadrant posQuadrant := by
  induction m with | zero => exact fun _ h ↦ by simpa using h | succ _ ih =>
    exact fun _ h ↦ humpChainAB_succ_last _ _ _ _ _ ▸
      (bijOn_singleHumpMapAB_posQuadrant lam _ _).mapsTo (ih _ _ h)
theorem mapsTo_humpChainBA_posQuadrant (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    MapsTo (humpChainBA lam m A B) posQuadrant posQuadrant := by
  induction m with | zero => exact fun _ h ↦ by simpa using h | succ _ ih =>
    exact fun _ h ↦ humpChainBA_succ_last _ _ _ _ _ ▸
      (bijOn_singleHumpMapBA_posQuadrant lam _ _).mapsTo (ih _ _ h)
theorem humpChainAB_injective (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    Injective (humpChainAB lam m A B) :=
  (show LeftInverse (humpChainBA (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev))
    (humpChainAB lam m A B) from humpChainBA_neg_rev_comp_AB lam m A B).injective
theorem humpChainBA_injective (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    Injective (humpChainBA lam m A B) :=
  (show LeftInverse (humpChainAB (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev))
    (humpChainBA lam m A B) from humpChainAB_neg_rev_comp_BA lam m A B).injective
private lemma bijOn_posQ {F G : ℝ × ℝ → ℝ × ℝ} (hF : MapsTo F posQuadrant posQuadrant)
    (hG : MapsTo G posQuadrant posQuadrant) (h1 : LeftInverse G F) (h2 : LeftInverse F G) :
    BijOn F posQuadrant posQuadrant := ⟨hF, h1.injective.injOn, fun q hq ↦ ⟨G q, hG hq, h2 q⟩⟩
theorem bijOn_humpChainAB_posQuadrant (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    BijOn (humpChainAB lam m A B) posQuadrant posQuadrant :=
  bijOn_posQ (mapsTo_humpChainAB_posQuadrant lam m A B)
    (mapsTo_humpChainBA_posQuadrant (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev))
    (humpChainBA_neg_rev_comp_AB lam m A B) fun q ↦ by
      simpa [neg_neg, Fin.rev_rev] using
        humpChainAB_neg_rev_comp_BA (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev) q
theorem bijOn_humpChainBA_posQuadrant (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    BijOn (humpChainBA lam m A B) posQuadrant posQuadrant :=
  bijOn_posQ (mapsTo_humpChainBA_posQuadrant lam m A B)
    (mapsTo_humpChainAB_posQuadrant (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev))
    (humpChainAB_neg_rev_comp_BA lam m A B) fun q ↦ by
      simpa [neg_neg, Fin.rev_rev] using
        humpChainBA_neg_rev_comp_AB (-lam) m (fun i ↦ A i.rev) (fun i ↦ B i.rev) q
@[simp] theorem humpChainAB_equilibrium (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    humpChainAB lam m A B (1, 1) = (1, 1) := by
  induction m with | zero => simp | succ _ ih =>
    rw [humpChainAB_succ_last, ih]; ext <;> simp [singleHumpMapAB_apply, alphaShear_apply,
      betaShear_apply]
@[simp] theorem humpChainBA_equilibrium (lam : ℝ) (m : ℕ) (A B : Fin m → ℝ) :
    humpChainBA lam m A B (1, 1) = (1, 1) := by
  induction m with | zero => simp | succ _ ih =>
    rw [humpChainBA_succ_last, ih]; ext <;> simp [singleHumpMapBA_apply, alphaShear_apply,
      betaShear_apply]

private lemma cyclic_ext_succ {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) (i : Fin m) :
    (if h : i.succ.1 < m then f ⟨i.succ.1, h⟩ else f ⟨0, hm⟩) =
      f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ := by
  split_ifs with h
  · congr 2; simp only [Fin.val_succ] at h ⊢; exact (Nat.mod_eq_of_lt h).symm
  · have : (i.1 + 1) % m = 0 := by
      have := i.isLt; simp only [Fin.val_succ] at h
      rw [show i.1 + 1 = m by omega, Nat.mod_self]
    congr 2; exact this.symm

private lemma betaShear_foldl_BA (lam : ℝ) : ∀ (k : ℕ) (A : Fin k → ℝ) (B : Fin (k + 1) → ℝ)
    (p : ℝ × ℝ), betaShear lam (B (Fin.last k))
      (Fin.foldl k (fun q i ↦ alphaShear lam (A i) (betaShear lam (B i.castSucc) q)) p) =
      humpChainAB lam k A (fun i ↦ B i.succ) (betaShear lam (B 0) p)
  | 0, _, _, _ => by simp
  | k + 1, A, B, p => by
    rw [Fin.foldl_succ_last, humpChainAB_succ_last, singleHumpMapAB_apply, Fin.succ_last]
    congr 1; congr 1
    simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using
      betaShear_foldl_BA lam k (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) p

/-- Cyclic `betaShear` conjugacy from `humpChainBA` to `humpChainAB` with shifted `B`. -/
theorem betaShear_humpChainBA_conj {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (A B : Fin m → ℝ)
    (p : ℝ × ℝ) : betaShear lam (B ⟨0, hm⟩) (humpChainBA lam m A B (betaShear (-lam)
      (B ⟨0, hm⟩) p)) = humpChainAB lam m A (fun i ↦ B ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) p := by
  let Bext : Fin (m + 1) → ℝ := fun k ↦ if hk : k.1 < m then B ⟨k.1, hk⟩ else B ⟨0, hm⟩
  have hBA (q) : Fin.foldl m
      (fun r i ↦ alphaShear lam (A i) (betaShear lam (Bext i.castSucc) r)) q =
      humpChainBA lam m A B q := by
    rw [humpChainBA_apply]; congr 1; funext r i
    simp only [Bext, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, singleHumpMapBA_apply]
  have hconj := betaShear_foldl_BA lam m A Bext (betaShear (-lam) (B ⟨0, hm⟩) p)
  have hBext0 : Bext 0 = B ⟨0, hm⟩ := by
    have hm0 : 0 < m := hm
    simp only [Bext, Fin.val_zero, hm0, ↓reduceDIte]
  rw [show Bext (Fin.last m) = B ⟨0, hm⟩ by simp [Bext], hBA, hBext0,
    show betaShear lam (B ⟨0, hm⟩) (betaShear (-lam) (B ⟨0, hm⟩) p) = p by
      simpa using betaShear_inv (-lam) (B ⟨0, hm⟩) p] at hconj
  exact hconj.trans (congrArg (fun f ↦ humpChainAB lam m A f p) (funext (cyclic_ext_succ hm B)))

private lemma alphaShear_foldl_AB (lam : ℝ) : ∀ (k : ℕ) (A : Fin (k + 1) → ℝ) (B : Fin k → ℝ)
    (p : ℝ × ℝ), alphaShear lam (A (Fin.last k))
      (Fin.foldl k (fun q i ↦ betaShear lam (B i) (alphaShear lam (A i.castSucc) q)) p) =
      humpChainBA lam k (fun i ↦ A i.succ) B (alphaShear lam (A 0) p)
  | 0, _, _, _ => by simp
  | k + 1, A, B, p => by
    rw [Fin.foldl_succ_last, humpChainBA_succ_last, singleHumpMapBA_apply, Fin.succ_last]
    congr 1; congr 1
    simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using
      alphaShear_foldl_AB lam k (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) p

/-- Cyclic `alphaShear` conjugacy from `humpChainAB` to `humpChainBA` with shifted `A`. -/
theorem alphaShear_humpChainAB_conj {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (A B : Fin m → ℝ)
    (p : ℝ × ℝ) : alphaShear lam (A ⟨0, hm⟩) (humpChainAB lam m A B (alphaShear (-lam)
      (A ⟨0, hm⟩) p)) = humpChainBA lam m (fun i ↦ A ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) B p := by
  let Aext : Fin (m + 1) → ℝ := fun k ↦ if hk : k.1 < m then A ⟨k.1, hk⟩ else A ⟨0, hm⟩
  have hAB (q) : Fin.foldl m
      (fun r i ↦ betaShear lam (B i) (alphaShear lam (Aext i.castSucc) r)) q =
      humpChainAB lam m A B q := by
    rw [humpChainAB_apply]; congr 1; funext r i
    simp only [Aext, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, singleHumpMapAB_apply]
  have hconj := alphaShear_foldl_AB lam m Aext B (alphaShear (-lam) (A ⟨0, hm⟩) p)
  have hAext0 : Aext 0 = A ⟨0, hm⟩ := by
    have hm0 : 0 < m := hm
    simp only [Aext, Fin.val_zero, hm0, ↓reduceDIte]
  rw [show Aext (Fin.last m) = A ⟨0, hm⟩ by simp [Aext], hAB, hAext0,
    show alphaShear lam (A ⟨0, hm⟩) (alphaShear (-lam) (A ⟨0, hm⟩) p) = p by
      simpa using alphaShear_inv (-lam) (A ⟨0, hm⟩) p] at hconj
  exact hconj.trans (congrArg (fun f ↦ humpChainBA lam m f B p) (funext (cyclic_ext_succ hm A)))

/-- Merging the trailing `α`-weight `A (Fin.last m)` into the initial `α`-weight `A 0`. -/
theorem humpChainAB_alphaShear_merge {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (A : Fin (m + 1) → ℝ)
    (B : Fin m → ℝ) (p : ℝ × ℝ) : humpChainAB lam m (fun i ↦ A i.castSucc) B p =
      humpChainAB lam m (fun i ↦ if i.1 = 0 then A 0 + A (Fin.last m) else A i.castSucc) B
        (alphaShear (-lam) (A (Fin.last m)) p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [humpChainAB_succ, humpChainAB_succ]; simp only [Fin.val_zero, ↓reduceIte]
  have h0 : singleHumpMapAB lam (A 0 + A (Fin.last (k + 1))) (B 0)
      (alphaShear (-lam) (A (Fin.last (k + 1))) p) =
      singleHumpMapAB lam (A (0 : Fin (k + 1)).castSucc) (B 0) p := by
    simp only [singleHumpMapAB_apply, Fin.castSucc_zero]
    rw [show alphaShear (-lam) (A (Fin.last (k + 1))) p =
        alphaShear lam (-A (Fin.last (k + 1))) p by ext <;> simp [alphaShear_apply],
      alphaShear_add, show -A (Fin.last (k + 1)) + (A 0 + A (Fin.last (k + 1))) = A 0 by ring]
  rw [h0]; exact congrArg (fun f ↦ humpChainAB lam k f (fun i ↦ B i.succ) _)
    (funext fun i ↦ by simp [Fin.val_succ])
/-- Merging the trailing `β`-weight `B (Fin.last m)` into the initial `β`-weight `B 0`. -/
theorem humpChainBA_betaShear_merge {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (A : Fin m → ℝ)
    (B : Fin (m + 1) → ℝ) (p : ℝ × ℝ) : humpChainBA lam m A (fun i ↦ B i.castSucc) p =
      humpChainBA lam m A (fun i ↦ if i.1 = 0 then B 0 + B (Fin.last m) else B i.castSucc)
        (betaShear (-lam) (B (Fin.last m)) p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [humpChainBA_succ, humpChainBA_succ]; simp only [Fin.val_zero, ↓reduceIte]
  have h0 : singleHumpMapBA lam (A 0) (B 0 + B (Fin.last (k + 1)))
      (betaShear (-lam) (B (Fin.last (k + 1))) p) =
      singleHumpMapBA lam (A 0) (B (0 : Fin (k + 1)).castSucc) p := by
    simp only [singleHumpMapBA_apply, Fin.castSucc_zero]
    rw [show betaShear (-lam) (B (Fin.last (k + 1))) p =
        betaShear lam (-B (Fin.last (k + 1))) p by ext <;> simp [betaShear_apply],
      betaShear_add, show -B (Fin.last (k + 1)) + (B 0 + B (Fin.last (k + 1))) = B 0 by ring]
  rw [h0]; exact congrArg (fun f ↦ humpChainBA lam k (fun i ↦ A i.succ) f _)
    (funext fun i ↦ by simp [Fin.val_succ])

/-! ### 2. General Multi-Hump and Asymmetric Flow Factorizations -/
private noncomputable def altStep (isAB : Bool) (lam T : ℝ) (w₀ w₁ : ℝ → ℝ) (q : ℝ × ℝ) :
    ℝ × ℝ :=
  if isAB then singleHumpMapAB lam (∫ s in 0..T, w₀ s) (∫ s in 0..T, w₁ s) q
  else singleHumpMapBA lam (∫ s in 0..T, w₁ s) (∫ s in 0..T, w₀ s) q

private lemma integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ s ∈ Ioo a b, f s = g s) : ∫ s in a..b, f s = ∫ s in a..b, g s :=
  intervalIntegral.integral_congr_ae <| MeasureTheory.ae_iff.mpr <|
    MeasureTheory.measure_mono_null (t := {b}) (fun _ hx ↦ by
      simp only [mem_ofPred_eq, not_imp, uIoc_of_le hab, mem_Ioc] at hx
      exact mem_singleton_iff.mpr (le_antisymm hx.1.2 (not_lt.mp fun hlt ↦
        hx.2 (h _ ⟨hx.1.1, hlt⟩)))) (MeasureTheory.measure_singleton b)

private lemma zero_uIcc_of_Ioo {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h0 : ∀ s ∈ Ioo a b, φ s = 0) : ∀ s ∈ uIcc a b, φ s = 0 := fun _ hs ↦
  closure_minimal (t := φ ⁻¹' {0}) h0 (isClosed_singleton.preimage hφ)
    (closure_Ioo hab.ne ▸ uIcc_of_le hab.le ▸ hs)

private lemma integral_Icc_sub_eq_full {a b c d T : ℝ} (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hdT : d ≤ T) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (hsupp : ∀ s ∈ Icc 0 T, s ∉ Icc a b → φ s = 0) : ∫ s in c..d, φ s = ∫ s in 0..T, φ s := by
  have hi {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ T) (huv : u ≤ v) :
      IntervalIntegrable φ MeasureTheory.volume u v :=
    (hφ.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have h1 : ∫ s in 0..c, φ s = 0 := by
    rw [integral_congr_Ioo hc0 (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ hsupp s
      ⟨hs.1.le, by linarith [hs.2]⟩ fun h ↦ by linarith [h.1, hs.2]]; simp
  have h2 : ∫ s in d..T, φ s = 0 := by
    rw [integral_congr_Ioo hdT (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ hsupp s
      ⟨by linarith [hs.1], hs.2.le⟩ fun h ↦ by linarith [h.2, hs.1]]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hi le_rfl (by linarith) hc0).trans
    (hi hc0 hdT (by linarith))) (hi (by linarith) le_rfl hdT),
    ← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl (by linarith) hc0)
      (hi hc0 hdT (by linarith)), h1, h2, zero_add, add_zero]

private lemma sum_eq_zero_on_Ioo {ι : Type*} [Fintype ι] {T c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ T)
    {w : ℝ → ℝ} {wᵢ : ι → ℝ → ℝ} {a b : ι → ℝ} (hw_sum : ∀ t ∈ Ioo c d, w t = ∑ j, wᵢ j t)
    (hw_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (a j) (b j) → wᵢ j t = 0)
    (hdisj : ∀ j, b j ≤ c ∨ d ≤ a j) : ∀ s ∈ Ioo c d, w s = 0 := fun s hs ↦ by
  rw [hw_sum s hs]; exact Finset.sum_eq_zero fun j _ ↦ hw_supp j s ⟨hc.trans hs.1.le,
    hs.2.le.trans hd⟩ fun hm ↦ by rcases hdisj j with h | h <;> linarith [hm.1, hm.2, hs.1, hs.2, h]

private lemma sum_eq_single_on_Ioo {ι : Type*} [Fintype ι] {T c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ T)
    {w : ℝ → ℝ} {wᵢ : ι → ℝ → ℝ} {a b : ι → ℝ} (k : ι)
    (hw_sum : ∀ t ∈ Ioo c d, w t = ∑ j, wᵢ j t)
    (hw_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (a j) (b j) → wᵢ j t = 0)
    (hdisj : ∀ j, j ≠ k → b j ≤ c ∨ d ≤ a j) : ∀ s ∈ Ioo c d, w s = wᵢ k s := fun s hs ↦ by
  rw [hw_sum s hs]; refine Finset.sum_eq_single k (fun j _ hj ↦ hw_supp j s ⟨hc.trans hs.1.le,
    hs.2.le.trans hd⟩ fun hm ↦ by
      rcases hdisj j hj with h | h <;> linarith [hm.1, hm.2, hs.1, hs.2, h]) (by simp)

private lemma chain_endpoint_le {T : ℝ} {m : ℕ} {t0 t1 t2 t3 : Fin m → ℝ}
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a < b) : t3 ⟨a, ha⟩ ≤ t0 ⟨b, hb⟩ := by
  induction b with | zero => omega | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt; · exact ht_link a hb
    have hk : k < m := by omega
    have hkt := ht ⟨k, hk⟩
    exact (ih hk hlt).trans (by linarith [hkt.2.1, hkt.2.2.1, hkt.2.2.2.1, ht_link k hb])

private lemma prefix_end_bounds {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {t0 t1 t2 t3 : Fin m → ℝ}
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩) :
    let b := if _ : m = 0 then 0 else t3 ⟨m - 1, by omega⟩
    0 ≤ b ∧ b ≤ T ∧ ∀ j : Fin m, t3 j ≤ b := by
  intro b; by_cases hm0 : m = 0
  · subst hm0; exact ⟨le_rfl, by simpa [b] using hT, fun j ↦ Fin.elim0 j⟩
  have hm1 := ht ⟨m - 1, by omega⟩
  refine ⟨by simp only [b, hm0, ↓reduceDIte]; linarith [hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.1],
    by simp only [b, hm0, ↓reduceDIte]; exact hm1.2.2.2.2, fun j ↦ ?_⟩
  simp only [b, hm0, ↓reduceDIte]
  rcases eq_or_lt_of_le (by omega : j.1 ≤ m - 1) with heq | hlt
  · exact (congrArg t3 (Fin.ext heq)).le
  · exact (chain_endpoint_le ht ht_link j.1 (m - 1) j.isLt (by omega) hlt).trans
      (by linarith [hm1.2.1, hm1.2.2.1, hm1.2.2.2.1])

private lemma volterraFlow_phase_step (isAB : Bool) {T lam c mid d : ℝ} (hlam : 0 ≤ lam)
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (hcm : c < mid) (hmd : mid < d)
    (h1 : ∀ s ∈ Ioo c mid, (if isAB then β s else α s) = 0)
    (h2 : ∀ s ∈ Ioo mid d, (if isAB then α s else β s) = 0) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β c d p = if isAB then
      singleHumpMapAB lam (∫ s in c..mid, α s) (∫ s in mid..d, β s) p else
      singleHumpMapBA lam (∫ s in mid..d, α s) (∫ s in c..mid, β s) p := by
  rw [← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg c mid d p]
  cases isAB
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    rw [volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 (zero_uIcc_of_Ioo hcm hw.2.1 h1) hp,
      volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 (zero_uIcc_of_Ioo hmd hw.2.2.1 h2)
        (by rw [betaShear_apply]; exact ⟨hp.1, mul_pos hp.2 (exp_pos _)⟩), singleHumpMapBA_apply]
  · simp only [↓reduceIte] at h1 h2 ⊢
    rw [volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 (zero_uIcc_of_Ioo hcm hw.2.2.1 h1) hp,
      volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 (zero_uIcc_of_Ioo hmd hw.2.1 h2)
        (by rw [alphaShear_apply]; exact ⟨mul_pos hp.1 (exp_pos _), hp.2⟩), singleHumpMapAB_apply]

private lemma volterraFlow_alt_prefix (isAB : Bool) {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {m : ℕ} (t0 t1 t2 t3 : Fin m → ℝ) (w₀ᵢ w₁ᵢ : Fin m → ℝ → ℝ)
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (hw₀_c : ∀ i, ContinuousOn (w₀ᵢ i) (Icc 0 T)) (hw₁_c : ∀ i, ContinuousOn (w₁ᵢ i) (Icc 0 T))
    (hw₀_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → w₀ᵢ i t = 0)
    (hw₁_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → w₁ᵢ i t = 0) (k : ℕ) (hk : k ≤ m)
    (hw₀_sum : ∀ t ∈ Ioo 0 (if _ : k = 0 then 0 else t3 ⟨k - 1, by omega⟩),
      (if isAB then α t else β t) = ∑ i : Fin m, w₀ᵢ i t)
    (hw₁_sum : ∀ t ∈ Ioo 0 (if _ : k = 0 then 0 else t3 ⟨k - 1, by omega⟩),
      (if isAB then β t else α t) = ∑ i : Fin m, w₁ᵢ i t)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β 0 (if _ : k = 0 then 0 else t3 ⟨k - 1, by omega⟩) p =
      Fin.foldl k (fun q i ↦ altStep isAB lam T (w₀ᵢ (Fin.castLE hk i))
        (w₁ᵢ (Fin.castLE hk i)) q) p := by
  induction k with | zero => simp [volterraFlow_init lam α β 0 hp] | succ k ih =>
    have hk' : k < m := by omega
    set c : ℝ := if _ : k = 0 then 0 else t3 ⟨k - 1, by omega⟩
    set mid : ℝ := t1 ⟨k, hk'⟩; set d : ℝ := t3 ⟨k, hk'⟩
    have hlink := chain_endpoint_le ht ht_link; have htk := ht ⟨k, hk'⟩
    have hc_nn : 0 ≤ c := by
      by_cases hk0 : k = 0; · simp [c, hk0]
      have h0 := ht ⟨k - 1, by omega⟩; simp only [c, hk0, ↓reduceDIte]
      linarith [h0.1, h0.2.1, h0.2.2]
    have hct0 : c ≤ t0 ⟨k, hk'⟩ := by
      by_cases hk0 : k = 0; · simpa [c, hk0] using htk.1
      simp only [c, hk0, ↓reduceDIte]; exact hlink (k - 1) k (by omega) hk' (by omega)
    have hcm : c < mid := lt_of_le_of_lt hct0 htk.2.1
    have hmd : mid < d := lt_of_le_of_lt htk.2.2.1 htk.2.2.2.1
    have hcd : c < d := hcm.trans hmd; have hmid_nn : 0 ≤ mid := hc_nn.trans hcm.le
    have ht3_le_c (j : Fin m) (hj : j.1 < k) : t3 j ≤ c := by
      have hk0 : k ≠ 0 := by omega
      simp only [c, hk0, ↓reduceDIte]
      rcases eq_or_lt_of_le (by omega : j.1 ≤ k - 1) with heq | hlt
      · exact (congrArg t3 (Fin.ext heq)).le
      · have h0 := ht ⟨k - 1, by omega⟩
        exact (hlink j.1 (k - 1) j.isLt (by omega) hlt).trans
          (by linarith [h0.2.1, h0.2.2.1, h0.2.2.2.1])
    have ih_c := ih (by omega) (fun t ht' ↦ hw₀_sum t ⟨ht'.1, ht'.2.trans hcd⟩)
      (fun t ht' ↦ hw₁_sum t ⟨ht'.1, ht'.2.trans hcd⟩)
    have h1 := sum_eq_zero_on_Ioo hc_nn (by linarith [htk.2.2.2.2]) (fun t ht' ↦
      hw₁_sum t ⟨lt_of_le_of_lt hc_nn ht'.1, ht'.2.trans hmd⟩) hw₁_supp fun j ↦ by
      rcases lt_trichotomy j.1 k with hjk | rfl | hjk
      · exact Or.inl (ht3_le_c j hjk)
      · exact Or.inr htk.2.2.1
      · have h0 := ht j; exact Or.inr (by linarith [hlink k j.1 hk' j.isLt hjk, h0.2.1, h0.2.2.1])
    have h2 := sum_eq_zero_on_Ioo hmid_nn htk.2.2.2.2 (fun t ht' ↦ hw₀_sum t
      ⟨lt_of_le_of_lt hmid_nn ht'.1, ht'.2⟩) hw₀_supp fun j ↦ by
        rcases lt_trichotomy j.1 k with hjk | rfl | hjk
        · have h0 := ht j; exact Or.inl (by linarith [ht3_le_c j hjk, h0.2.2.1, h0.2.2.2.1])
        · exact Or.inl le_rfl
        · exact Or.inr (by linarith [hlink k j.1 hk' j.isLt hjk])
    have hw₀_mid := sum_eq_single_on_Ioo hc_nn (by linarith [htk.2.2.2.2]) ⟨k, hk'⟩ (fun t ht' ↦
      hw₀_sum t ⟨lt_of_le_of_lt hc_nn ht'.1, ht'.2.trans hmd⟩) hw₀_supp fun j hj ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hjk | hjk
        · have h0 := ht j; exact Or.inl (by linarith [ht3_le_c j hjk, h0.2.2.1, h0.2.2.2.1])
        · exact Or.inr (by linarith [hlink k j.1 hk' j.isLt hjk, htk.2.2.1, htk.2.2.2.1])
    have hw₁_d := sum_eq_single_on_Ioo hmid_nn htk.2.2.2.2 ⟨k, hk'⟩ (fun t ht' ↦
      hw₁_sum t ⟨lt_of_le_of_lt hmid_nn ht'.1, ht'.2⟩) hw₁_supp fun j hj ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hjk | hjk
        · exact Or.inl (by linarith [hlink j.1 k j.isLt hk' hjk, htk.2.1])
        · have h0 := ht j; exact Or.inr (by linarith [hlink k j.1 hk' j.isLt hjk, h0.2.1, h0.2.2.1])
    have hI0 : ∫ s in c..mid, (if isAB then α s else β s) = ∫ s in 0..T, w₀ᵢ ⟨k, hk'⟩ s := by
      rw [integral_congr_Ioo hcm.le hw₀_mid]; exact integral_Icc_sub_eq_full hc_nn hct0 htk.2.1.le
        le_rfl (by linarith [htk.2.2.2.2]) (hw₀_c ⟨k, hk'⟩) (hw₀_supp ⟨k, hk'⟩)
    have hI1 : ∫ s in mid..d, (if isAB then β s else α s) = ∫ s in 0..T, w₁ᵢ ⟨k, hk'⟩ s := by
      rw [integral_congr_Ioo hmd.le hw₁_d]; exact integral_Icc_sub_eq_full hmid_nn htk.2.2.1
        htk.2.2.2.1.le le_rfl htk.2.2.2.2 (hw₁_c ⟨k, hk'⟩) (hw₁_supp ⟨k, hk'⟩)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rw [Fin.foldl_succ_last, ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg
      hw.beta_nonneg 0 c d p, ih_c,
      volterraFlow_phase_step isAB hlam hw hcm hmd h1 h2 (ih_c ▸ volterraFlow_pos lam α β 0 c p)]
    have hlast : Fin.castLE hk (Fin.last k) = ⟨k, hk'⟩ := rfl
    have hcast (i : Fin k) : Fin.castLE hk i.castSucc = Fin.castLE (by omega) i := rfl
    cases isAB <;> simp only [altStep, Bool.false_eq_true, ↓reduceIte, hlast, hcast] at hI0 hI1 ⊢
    · rw [hI1, hI0]
    · rw [hI0, hI1]

private lemma volterraPoincareMap_of_prefix_tail (isAB : Bool) {T lam b tailW : ℝ} (hlam : 0 ≤ lam)
    (hb : b ≤ T) {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) {p Q : ℝ × ℝ}
    (hpre : volterraFlow lam α β 0 b p = Q)
    (h1 : ∀ s ∈ Ioo b T, (if isAB then β s else α s) = 0)
    (h2 : ∫ s in b..T, (if isAB then α s else β s) = tailW) :
    volterraPoincareMap T lam α β p = (if isAB then alphaShear else betaShear) lam tailW Q := by
  have hQ : 0 < Q.1 ∧ 0 < Q.2 := hpre ▸ volterraFlow_pos lam α β 0 b p
  rw [volterraPoincareMap_apply,
    ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg 0 b T p, hpre]
  rcases eq_or_lt_of_le hb with rfl | hlt
  · rw [volterraFlow_init lam α β b hQ]; rw [intervalIntegral.integral_same] at h2; subst h2
    cases isAB <;> ext <;> simp [alphaShear_apply, betaShear_apply]
  · cases isAB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · rw [volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 (zero_uIcc_of_Ioo hlt hw.2.1 h1) hQ, h2]
    · rw [volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 (zero_uIcc_of_Ioo hlt hw.2.2.1 h1) hQ, h2]

private lemma volterraPoincareMap_eq_humpChain (isAB : Bool) {T lam : ℝ} (hlam : 0 ≤ lam)
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) {m : ℕ} (t0 t1 t2 t3 : Fin m → ℝ)
    (w₀ᵢ w₁ᵢ : Fin m → ℝ → ℝ)
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (hw₀_c : ∀ i, ContinuousOn (w₀ᵢ i) (Icc 0 T)) (hw₁_c : ∀ i, ContinuousOn (w₁ᵢ i) (Icc 0 T))
    (hw₀_sum : ∀ t ∈ Icc 0 T, (if isAB then α t else β t) = ∑ i, w₀ᵢ i t)
    (hw₁_sum : ∀ t ∈ Icc 0 T, (if isAB then β t else α t) = ∑ i, w₁ᵢ i t)
    (hw₀_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → w₀ᵢ i t = 0)
    (hw₁_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → w₁ᵢ i t = 0)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p =
      Fin.foldl m (fun q i ↦ altStep isAB lam T (w₀ᵢ i) (w₁ᵢ i) q) p := by
  set b : ℝ := if _ : m = 0 then 0 else t3 ⟨m - 1, by omega⟩
  obtain ⟨hb_nn, hb_le, ht3_le_b⟩ := prefix_end_bounds hw.1.le ht ht_link
  have hpre : volterraFlow lam α β 0 b p =
      Fin.foldl m (fun q i ↦ altStep isAB lam T (w₀ᵢ i) (w₁ᵢ i) q) p := by
    simpa only [Fin.castLE_refl, id] using volterraFlow_alt_prefix isAB hlam hw t0 t1 t2 t3 w₀ᵢ w₁ᵢ
      ht ht_link hw₀_c hw₁_c hw₀_supp hw₁_supp m le_rfl
      (fun t ht' ↦ hw₀_sum t ⟨ht'.1.le, ht'.2.le.trans hb_le⟩)
      (fun t ht' ↦ hw₁_sum t ⟨ht'.1.le, ht'.2.le.trans hb_le⟩) hp
  have hw₀_tail := sum_eq_zero_on_Ioo hb_nn le_rfl (fun t ht' ↦ hw₀_sum t
    ⟨hb_nn.trans ht'.1.le, ht'.2.le⟩) hw₀_supp fun j ↦
      Or.inl (by have h0 := ht j; linarith [ht3_le_b j, h0.2.2.1, h0.2.2.2.1])
  have hw₁_tail := sum_eq_zero_on_Ioo hb_nn le_rfl (fun t ht' ↦ hw₁_sum t
    ⟨hb_nn.trans ht'.1.le, ht'.2.le⟩) hw₁_supp fun j ↦ Or.inl (ht3_le_b j)
  rw [volterraPoincareMap_of_prefix_tail isAB hlam hb_le hw hpre hw₁_tail (tailW := 0)
    (by rw [integral_congr_Ioo hb_le hw₀_tail]; simp)]
  cases isAB <;> simp [alphaShear_apply, betaShear_apply]

/-- General `m`-hump `AB` flow factorization on `posQuadrant`. -/
theorem volterraPoincareMap_eq_humpChainAB {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {m : ℕ} (t0 t1 t2 t3 : Fin m → ℝ) (αᵢ βᵢ : Fin m → ℝ → ℝ)
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T))
    (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p = humpChainAB lam m
      (fun i ↦ ∫ s in 0..T, αᵢ i s) (fun j ↦ ∫ s in 0..T, βᵢ j s) p := by
  simpa only [altStep, ↓reduceIte, ← humpChainAB_apply] using volterraPoincareMap_eq_humpChain true
    hlam hw t0 t1 t2 t3 αᵢ βᵢ ht ht_link hα_c hβ_c hα_sum hβ_sum hα_supp hβ_supp hp

/-- General `m`-hump `BA` flow factorization on `posQuadrant`. -/
theorem volterraPoincareMap_eq_humpChainBA {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {m : ℕ} (t0 t1 t2 t3 : Fin m → ℝ) (βᵢ αᵢ : Fin m → ℝ → ℝ)
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T))
    (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p = humpChainBA lam m
      (fun i ↦ ∫ s in 0..T, αᵢ i s) (fun j ↦ ∫ s in 0..T, βᵢ j s) p := by
  simpa only [altStep, Bool.false_eq_true, ↓reduceIte, ← humpChainBA_apply] using
    volterraPoincareMap_eq_humpChain false hlam hw t0 t1 t2 t3 βᵢ αᵢ ht ht_link hβ_c hα_c hβ_sum
      hα_sum hβ_supp hα_supp hp

private lemma asymm_t0_nonneg {m : ℕ} {t0 t1 : Fin (m + 1) → ℝ} {t2 t3 : Fin m → ℝ}
    (ht_first : 0 ≤ t0 0) (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧
      t1 i.castSucc ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ t0 i.succ) (i : Fin (m + 1)) : 0 ≤ t0 i := by
  obtain ⟨k, hk⟩ := i; induction k with | zero => exact ht_first | succ j ih =>
    have hj := ht_pair ⟨j, by omega⟩; have h0 := ih (by omega)
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hj
    linarith [h0, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

private lemma asymm_t1_le_T {T : ℝ} {m : ℕ} {t0 t1 : Fin (m + 1) → ℝ} {t2 t3 : Fin m → ℝ}
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (i : Fin (m + 1)) : t1 i ≤ T := by
  have ht01 (j : Fin (m + 1)) : t0 j < t1 j := by
    by_cases hj : j.1 < m; · exact (ht_pair ⟨j.1, hj⟩).1
    · rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega)]; exact ht_last.1
  have hstep : ∀ d : ℕ, ∀ j : Fin (m + 1), m - j.1 = d → t1 j ≤ T := fun d ↦ by
    induction d with
    | zero => intro j _; rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega)]
              exact ht_last.2
    | succ d ih =>
      intro j _
      have hjm : j.1 < m := by have := j.isLt; omega
      have hj := ht_pair ⟨j.1, hjm⟩
      have hsucc := ih (⟨j.1, hjm⟩ : Fin m).succ (by simp; omega)
      have hlt := ht01 (⟨j.1, hjm⟩ : Fin m).succ
      change t1 (⟨j.1, hjm⟩ : Fin m).castSucc ≤ T; linarith [hj.2.1, hj.2.2.1, hj.2.2.2, hsucc, hlt]
  exact hstep (m - i.1) i rfl

private lemma volterraPoincareMap_eq_asymm (isAB : Bool) {T lam : ℝ} (hlam : 0 ≤ lam)
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) {m : ℕ} (t0 t1 : Fin (m + 1) → ℝ)
    (t2 t3 : Fin m → ℝ) (w₀ᵢ : Fin (m + 1) → ℝ → ℝ) (w₁ᵢ : Fin m → ℝ → ℝ)
    (ht_first : 0 ≤ t0 0) (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧
      t1 i.castSucc ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hw₀_c : ∀ i, ContinuousOn (w₀ᵢ i) (Icc 0 T)) (hw₁_c : ∀ j, ContinuousOn (w₁ᵢ j) (Icc 0 T))
    (hw₀_sum : ∀ t ∈ Icc 0 T, (if isAB then α t else β t) = ∑ i, w₀ᵢ i t)
    (hw₁_sum : ∀ t ∈ Icc 0 T, (if isAB then β t else α t) = ∑ j, w₁ᵢ j t)
    (hw₀_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → w₀ᵢ i t = 0)
    (hw₁_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → w₁ᵢ j t = 0)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p =
      (if isAB then alphaShear else betaShear) lam (∫ s in 0..T, w₀ᵢ (Fin.last m) s)
        (Fin.foldl m (fun q i ↦ altStep isAB lam T (w₀ᵢ i.castSucc) (w₁ᵢ i) q) p) := by
  have ht0_nn := asymm_t0_nonneg ht_first ht_pair; have ht1_le := asymm_t1_le_T ht_pair ht_last
  have ht01 (j : Fin (m + 1)) : t0 j < t1 j := by
    by_cases hj : j.1 < m; · exact (ht_pair ⟨j.1, hj⟩).1
    · rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega)]; exact ht_last.1
  have ht_pre : ∀ i : Fin m, 0 ≤ t0 i.castSucc ∧ t0 i.castSucc < t1 i.castSucc ∧
      t1 i.castSucc ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T := fun i ↦
    ⟨ht0_nn i.castSucc, (ht_pair i).1, (ht_pair i).2.1, (ht_pair i).2.2.1,
      (ht_pair i).2.2.2.trans ((ht01 i.succ).le.trans (ht1_le i.succ))⟩
  have hlink_pre : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤
      t0 (⟨i + 1, hi⟩ : Fin m).castSucc := fun i _ ↦ (ht_pair ⟨i, by omega⟩).2.2.2
  set b : ℝ := if _ : m = 0 then 0 else t3 ⟨m - 1, by omega⟩
  obtain ⟨hb_nn, _, ht3_le_b⟩ := prefix_end_bounds hw.1.le ht_pre hlink_pre
  have hb_t0last : b ≤ t0 (Fin.last m) := by
    by_cases hm0 : m = 0; · subst hm0; simpa [b] using ht_first
    simp only [b, hm0, ↓reduceDIte]
    simpa [show (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m from Fin.ext (by simp; omega)] using
      (ht_pair ⟨m - 1, by omega⟩).2.2.2
  have hb_lt_T : b < T := lt_of_le_of_lt hb_t0last (lt_of_lt_of_le ht_last.1 ht_last.2)
  have hpre : volterraFlow lam α β 0 b p =
      Fin.foldl m (fun q i ↦ altStep isAB lam T (w₀ᵢ i.castSucc) (w₁ᵢ i) q) p := by
    simpa only [Fin.castLE_refl, id] using volterraFlow_alt_prefix isAB hlam hw
      (fun i ↦ t0 i.castSucc) (fun i ↦ t1 i.castSucc) t2 t3 (fun i ↦ w₀ᵢ i.castSucc) w₁ᵢ ht_pre
      hlink_pre (fun i ↦ hw₀_c i.castSucc) hw₁_c (fun i ↦ hw₀_supp i.castSucc) hw₁_supp m le_rfl
      (fun t ht' ↦ by
        rw [hw₀_sum t ⟨ht'.1.le, ht'.2.le.trans hb_lt_T.le⟩, Fin.sum_univ_castSucc,
          hw₀_supp (Fin.last m) t ⟨ht'.1.le, ht'.2.le.trans hb_lt_T.le⟩
            fun hm ↦ by linarith [hm.1, hb_t0last, ht'.2], add_zero])
      (fun t ht' ↦ hw₁_sum t ⟨ht'.1.le, ht'.2.le.trans hb_lt_T.le⟩) hp
  have hw₁_tail := sum_eq_zero_on_Ioo hb_nn le_rfl (fun t ht' ↦ hw₁_sum t
    ⟨hb_nn.trans ht'.1.le, ht'.2.le⟩) hw₁_supp fun j ↦ Or.inl (ht3_le_b j)
  have hw₀_tail := sum_eq_single_on_Ioo hb_nn le_rfl (Fin.last m) (fun t ht' ↦ hw₀_sum t
    ⟨hb_nn.trans ht'.1.le, ht'.2.le⟩) hw₀_supp fun j hj ↦ by
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hj; subst hi
      have h0 := ht_pre i; exact Or.inl (by linarith [ht3_le_b i, h0.2.2.1, h0.2.2.2.1])
  exact volterraPoincareMap_of_prefix_tail isAB hlam hb_lt_T.le hw hpre hw₁_tail (by
    rw [integral_congr_Ioo hb_lt_T.le hw₀_tail]
    exact integral_Icc_sub_eq_full hb_nn hb_t0last ht_last.1.le ht_last.2 le_rfl
      (hw₀_c (Fin.last m)) (hw₀_supp (Fin.last m)))

/-- Asymmetric `(m + 1, m)` `AB` flow factorization. -/
theorem volterraPoincareMap_eq_asymmAB {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {m : ℕ} (t0 t1 : Fin (m + 1) → ℝ) (t2 t3 : Fin m → ℝ)
    (αᵢ : Fin (m + 1) → ℝ → ℝ) (βᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T))
    (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p =
      alphaShear lam (∫ s in 0..T, αᵢ (Fin.last m) s) (humpChainAB lam m
        (fun i ↦ ∫ s in 0..T, αᵢ i.castSucc s) (fun j ↦ ∫ s in 0..T, βᵢ j s) p) := by
  simpa only [altStep, ↓reduceIte, ← humpChainAB_apply] using volterraPoincareMap_eq_asymm true hlam
    hw t0 t1 t2 t3 αᵢ βᵢ ht_first ht_pair ht_last hα_c hβ_c hα_sum hβ_sum hα_supp hβ_supp hp

/-- Conjugated `(m + 1, m)` `AB` factorization (`1 ≤ m`) folding `A_merge 0 = ∫ α₀ + ∫ α_m`. -/
theorem volterraPoincareMap_eq_asymmAB_conj {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {m : ℕ} (hm : 1 ≤ m) (t0 t1 : Fin (m + 1) → ℝ)
    (t2 t3 : Fin m → ℝ) (αᵢ : Fin (m + 1) → ℝ → ℝ) (βᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T))
    (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p =
      alphaShear lam (∫ s in 0..T, αᵢ (Fin.last m) s) (humpChainAB lam m
        (fun i ↦ if i.1 = 0 then (∫ s in 0..T, αᵢ 0 s) + ∫ s in 0..T, αᵢ (Fin.last m) s
          else ∫ s in 0..T, αᵢ i.castSucc s) (fun j ↦ ∫ s in 0..T, βᵢ j s)
        (alphaShear (-lam) (∫ s in 0..T, αᵢ (Fin.last m) s) p)) := by
  rw [volterraPoincareMap_eq_asymmAB hlam hw t0 t1 t2 t3 αᵢ βᵢ ht_first ht_pair ht_last
    hα_c hβ_c hα_sum hβ_sum hα_supp hβ_supp hp]
  exact congrArg (alphaShear lam _)
    (humpChainAB_alphaShear_merge hm lam (fun i ↦ ∫ s in 0..T, αᵢ i s) _ p)

/-- Asymmetric `(m, m + 1)` `BA` flow factorization. -/
theorem volterraPoincareMap_eq_asymmBA {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {m : ℕ} (t0 t1 : Fin (m + 1) → ℝ) (t2 t3 : Fin m → ℝ)
    (βᵢ : Fin (m + 1) → ℝ → ℝ) (αᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T))
    (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p =
      betaShear lam (∫ s in 0..T, βᵢ (Fin.last m) s) (humpChainBA lam m
        (fun i ↦ ∫ s in 0..T, αᵢ i s) (fun j ↦ ∫ s in 0..T, βᵢ j.castSucc s) p) := by
  simpa only [altStep, Bool.false_eq_true, ↓reduceIte, ← humpChainBA_apply] using
    volterraPoincareMap_eq_asymm false hlam hw t0 t1 t2 t3 βᵢ αᵢ ht_first ht_pair ht_last hβ_c
      hα_c hβ_sum hα_sum hβ_supp hα_supp hp

/-- Conjugated `(m, m + 1)` `BA` factorization (`1 ≤ m`) folding `B_merge 0 = ∫ β₀ + ∫ β_m`. -/
theorem volterraPoincareMap_eq_asymmBA_conj {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {m : ℕ} (hm : 1 ≤ m) (t0 t1 : Fin (m + 1) → ℝ)
    (t2 t3 : Fin m → ℝ) (βᵢ : Fin (m + 1) → ℝ → ℝ) (αᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T))
    (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) : volterraPoincareMap T lam α β p =
      betaShear lam (∫ s in 0..T, βᵢ (Fin.last m) s) (humpChainBA lam m
        (fun i ↦ ∫ s in 0..T, αᵢ i s) (fun j ↦ if j.1 = 0 then (∫ s in 0..T, βᵢ 0 s) +
          ∫ s in 0..T, βᵢ (Fin.last m) s else ∫ s in 0..T, βᵢ j.castSucc s)
        (betaShear (-lam) (∫ s in 0..T, βᵢ (Fin.last m) s) p)) := by
  rw [volterraPoincareMap_eq_asymmBA hlam hw t0 t1 t2 t3 βᵢ αᵢ ht_first ht_pair ht_last
    hβ_c hα_c hβ_sum hα_sum hβ_supp hα_supp hp]
  exact congrArg (betaShear lam _)
    (humpChainBA_betaShear_merge hm lam _ (fun j ↦ ∫ s in 0..T, βᵢ j s) p)

/-! ### 3. Theorem 2.5 (`\label{th2.5}`, `(ii.39)` and `(ii.40)`) -/
private lemma iterate_conj_inv {S Sinv G : ℝ × ℝ → ℝ × ℝ} (hinv : ∀ q, Sinv (S q) = q)
    (n : ℕ) (p : ℝ × ℝ) : (fun q ↦ S (G (Sinv q)))^[n] (S p) = S (G^[n] p) := by
  induction n with | zero => simp | succ _ ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, hinv]

private lemma exists_diag_fixed_singleHumpMap (isAB : Bool) (N : ℕ) {r : ℝ} (hr : 2 < r) :
    ∃ P : Finset (ℝ × ℝ), P.card = (if isAB then nuCount N else muCount N) ∧
      ∀ q ∈ P, (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧ q.1 = q.2 ∧
        (if isAB then (singleHumpMapAB 1 r r)^[N] q else (singleHumpMapBA 1 r r)^[N] q) = q := by
  classical
  have mk_pair (M : ℕ) (ang : ℝ → ℝ) (Xp Xn : Fin M → ℝ)
      (hXp : ∀ k, 0 < Xp k ∧ ang (Xp k) = ((k.1 + 1 : ℕ) : ℝ) * π)
      (hXn : ∀ k, Xn k < 0 ∧ ang (Xn k) = ((k.1 + 1 : ℕ) : ℝ) * π) (F : ℝ × ℝ → ℝ × ℝ)
      (hF : ∀ X ≠ 0, (∃ k : ℕ, ang X = k * π) → F (exp X, exp X) = (exp X, exp X)) :
      ∃ P : Finset (ℝ × ℝ), P.card = 2 * M ∧
        ∀ q ∈ P, (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧ q.1 = q.2 ∧ F q = q := by
    let Xof : Fin M ⊕ Fin M → ℝ := Sum.elim Xp Xn
    have hX_ne (u : Fin M ⊕ Fin M) : Xof u ≠ 0 := by
      cases u with | inl k => exact (hXp k).1.ne' | inr k => exact (hXn k).1.ne
    have ang_inj {X Y : ℝ} {k j : Fin M} (hk : ang X = ((k.1 + 1 : ℕ) : ℝ) * π)
        (hj : ang Y = ((j.1 + 1 : ℕ) : ℝ) * π) (heq : X = Y) : k = j := by
      have h1 : ((k.1 + 1 : ℕ) : ℝ) * π = ((j.1 + 1 : ℕ) : ℝ) * π := by rw [← hk, ← hj, heq]
      have h2 : k.1 + 1 = j.1 + 1 := by exact_mod_cast mul_right_cancel₀ pi_ne_zero h1
      exact Fin.ext (by omega)
    have hX_inj : Injective Xof := fun u v heq ↦ by
      cases u with
      | inl k => cases v with
        | inl j => exact congrArg Sum.inl (ang_inj (hXp k).2 (hXp j).2 heq)
        | inr j => change Xp k = Xn j at heq; linarith [(hXp k).1, (hXn j).1]
      | inr k => cases v with
        | inl j => change Xn k = Xp j at heq; linarith [(hXn k).1, (hXp j).1]
        | inr j => exact congrArg Sum.inr (ang_inj (hXn k).2 (hXn j).2 heq)
    refine ⟨Finset.univ.image (fun u ↦ (exp (Xof u), exp (Xof u))), ?_, fun q hq ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ fun u v h ↦ hX_inj (exp_injective (congrArg Prod.fst h)),
        Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨⟨exp_pos _, exp_pos _⟩,
        fun h1 ↦ hX_ne u ((exp_eq_one_iff _).mp (congrArg Prod.fst h1)), rfl, hF (Xof u)
          (hX_ne u) (by cases u with
            | inl k => exact ⟨_, (hXp k).2⟩ | inr k => exact ⟨_, (hXn k).2⟩)⟩
  cases isAB
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hN : N < 3
    · refine ⟨∅, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2) with rfl | rfl | rfl <;> simp [muCount_def]
    set M := (N - 1) / 2
    choose Xp hXp1 hXp2 using fun k : Fin M ↦
      (exists_pos_and_neg_halfStepAngleBA_eq_mul_pi (by omega) hr (by omega) k.isLt).1
    choose Xn hXn1 hXn2 using fun k : Fin M ↦
      (exists_pos_and_neg_halfStepAngleBA_eq_mul_pi (by omega) hr (by omega) k.isLt).2
    simpa only [M, ← muCount_eq] using mk_pair M (halfStepAngleBA r N) Xp Xn
      (fun k ↦ ⟨hXp1 k, hXp2 k⟩) (fun k ↦ ⟨hXn1 k, hXn2 k⟩) (singleHumpMapBA 1 r r)^[N]
      fun X hX ↦ (singleHumpMapBA_iterate_expCoord_diag_iff_angle N (by linarith) hX).mpr
  · simp only [↓reduceIte]
    by_cases hN : N < 2
    · refine ⟨∅, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> simp [nuCount_def]
    set M := N / 2
    choose Xp hXp1 hXp2 using fun k : Fin M ↦
      (exists_pos_and_neg_halfStepAngleAB_eq_mul_pi (by omega) hr (by omega) k.isLt).1
    choose Xn hXn1 hXn2 using fun k : Fin M ↦
      (exists_pos_and_neg_halfStepAngleAB_eq_mul_pi (by omega) hr (by omega) k.isLt).2
    simpa only [M, ← nuCount_eq] using mk_pair M (halfStepAngleAB r N) Xp Xn
      (fun k ↦ ⟨hXp1 k, hXp2 k⟩) (fun k ↦ ⟨hXn1 k, hXn2 k⟩) (singleHumpMapAB 1 r r)^[N]
      fun X hX ↦ (singleHumpMapAB_iterate_expCoord_diag_iff_angle N (by linarith) hX).mpr

private lemma conjugate_coexistence_states {n m : ℕ} (hn : 1 ≤ n) {T lam : ℝ} (hlam : 0 ≤ lam)
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (S Sinv G : ℝ × ℝ → ℝ × ℝ)
    (hS_inj : Injective S) (hS_pos : ∀ {q}, 0 < q.1 ∧ 0 < q.2 → 0 < (S q).1 ∧ 0 < (S q).2)
    (hSinv_pos : ∀ {p}, 0 < p.1 ∧ 0 < p.2 → 0 < (Sinv p).1 ∧ 0 < (Sinv p).2)
    (hS_inv : ∀ q, Sinv (S q) = q) (hS_one : ∀ {q}, S q = (1, 1) → q = (1, 1))
    (hG_pos : ∀ {q}, 0 < q.1 ∧ 0 < q.2 → 0 < (G q).1 ∧ 0 < (G q).2)
    (hP_eq : ∀ {p}, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = S (G^[m] (Sinv p)))
    {P : Finset (ℝ × ℝ)} (hP : ∀ q ∈ P, (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧ G^[n * m] q = q) :
    ∃ Q : Finset (ℝ → ℝ × ℝ), Q.card = P.card ∧
      ∀ z ∈ Q, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z := by
  classical
  have hGm_pos (k : ℕ) {q : ℝ × ℝ} (hq : 0 < q.1 ∧ 0 < q.2) :
      0 < (G^[k] q).1 ∧ 0 < (G^[k] q).2 := by
    induction k with | zero => exact hq | succ _ ih => rw [iterate_succ_apply']; exact hG_pos ih
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ S (G^[m] (Sinv p))
  have hPF_it (k : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
      (volterraPoincareMap T lam α β)^[k] p = F^[k] p := by
    induction k generalizing p with | zero => simp | succ _ ih =>
      rw [iterate_succ_apply, iterate_succ_apply, hP_eq hp]
      exact ih (hS_pos (hGm_pos m (hSinv_pos hp)))
  let Φ : ℝ × ℝ → (ℝ → ℝ × ℝ) := fun q t ↦ volterraFlow lam α β 0 t (S q)
  have hΦ_inj : InjOn Φ ↑P := fun q₁ h₁ q₂ h₂ heq ↦ hS_inj <| by
    have h0 := congrFun heq 0; dsimp only [Φ] at h0
    rwa [volterraFlow_init lam α β 0 (p := S q₁) (hS_pos (hP q₁ h₁).1),
      volterraFlow_init lam α β 0 (p := S q₂) (hS_pos (hP q₂ h₂).1)] at h0
  refine ⟨P.image Φ, Finset.card_image_of_injOn hΦ_inj, fun z hz ↦ ?_⟩
  obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨hq_pos, hq_ne, hq_fix⟩ := hP q hqP
  have hp_pos := hS_pos hq_pos
  have hp_fix : (volterraPoincareMap T lam α β)^[n] (S q) = S q := by
    rw [hPF_it n hp_pos]; dsimp only [F]
    rw [iterate_conj_inv hS_inv, ← iterate_mul, mul_comm m n, hq_fix]
  refine ⟨(isCoexistenceState_volterraFlow_iff_iterate_eq hlam hw hn hp_pos).mpr hp_fix, ?_⟩
  dsimp only [Φ]; rw [volterraFlow_init lam α β 0 hp_pos]; exact mt hS_one hq_ne

/-- Theorem 2.5 (`\label{th2.5}`, `(ii.37)` + `(ii.39)`): for asymmetric `(m + 1, m)` `AB` weights
with `A₁ := ∫ (α₀ + α_m) = ∫ α₁ = ... = ∫ β_{m-1} > 0` and `λ > 2 / A₁`, there exist at least
`nuCount (n * m)` distinct nontrivial `nT`-periodic coexistence states. -/
theorem theorem2_5_AB {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {T lam : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (t0 t1 : Fin (m + 1) → ℝ) (t2 t3 : Fin m → ℝ)
    (αᵢ : Fin (m + 1) → ℝ → ℝ) (βᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T))
    (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0)
    (hA₁ : 0 < ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s))
    (hα_eq : ∀ i : Fin m, i.1 ≠ 0 →
      ∫ s in 0..T, αᵢ i.castSucc s = ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s))
    (hβ_eq : ∀ j : Fin m, ∫ s in 0..T, βᵢ j s = ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s))
    (hlam : 2 / (∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s)) < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = nuCount (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z := by
  set A₁ := ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s); set A_last := ∫ s in 0..T, αᵢ (Fin.last m) s
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA₁) hlam
  have hr : 2 < lam * A₁ := by linarith [(div_lt_iff₀ hA₁).mp hlam]
  have hsum_add : (∫ s in 0..T, αᵢ 0 s) + A_last = A₁ :=
    (intervalIntegral.integral_add ((hα_c 0).intervalIntegrable_of_Icc hw.1.le)
      ((hα_c (Fin.last m)).intervalIntegrable_of_Icc hw.1.le)).symm
  obtain ⟨P, hP_card, hP_mem⟩ := exists_diag_fixed_singleHumpMap true (n * m) hr
  simp only [↓reduceIte] at hP_card hP_mem
  obtain ⟨S, hS_card, hS_mem⟩ := conjugate_coexistence_states hn hlam_pos.le hw
    (alphaShear lam A_last) (alphaShear (-lam) A_last) (singleHumpMapAB 1 (lam * A₁) (lam * A₁))
    (alphaShear_injective lam A_last) (fun {q} h ↦ ⟨mul_pos h.1 (exp_pos _), h.2⟩)
    (fun {p} h ↦ ⟨mul_pos h.1 (exp_pos _), h.2⟩) (alphaShear_inv lam A_last)
    (alphaShear_eq_one_iff lam A_last).mp
    (fun hq ↦ (bijOn_singleHumpMapAB_posQuadrant 1 (lam * A₁) (lam * A₁)).mapsTo hq)
    (fun {p} hp ↦ by
      rw [volterraPoincareMap_eq_asymmAB_conj hlam_pos.le hw hm t0 t1 t2 t3 αᵢ βᵢ ht_first ht_pair
        ht_last hα_c hβ_c hα_sum hβ_sum hα_supp hβ_supp hp]
      have hA : (fun i : Fin m ↦ if i.1 = 0 then (∫ s in 0..T, αᵢ 0 s) + A_last else
          ∫ s in 0..T, αᵢ i.castSucc s) = fun _ ↦ A₁ := by
        funext i; split_ifs with hi; exacts [hsum_add, hα_eq i hi]
      rw [hA, funext hβ_eq, humpChainAB_const_eq_iterate, singleHumpMapAB_eq_one_mul])
    (P := P) fun q hq ↦ ⟨(hP_mem q hq).1, (hP_mem q hq).2.1, (hP_mem q hq).2.2.2⟩
  exact ⟨S, hS_card.trans hP_card, hS_mem⟩

/-- Theorem 2.5 (`\label{th2.5}`, `(ii.38)` + `(ii.40)`): for asymmetric `(m, m + 1)` `BA` weights
with `B₁ := ∫ (β₀ + β_m) = ∫ β₁ = ... = ∫ α_{m-1} > 0` and `λ > 2 / B₁`, there exist at least
`muCount (n * m)` distinct nontrivial `nT`-periodic coexistence states, and at least
`nuCount (n * m)` when `Even (n * m)`. -/
theorem theorem2_5_BA {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {T lam : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (t0 t1 : Fin (m + 1) → ℝ) (t2 t3 : Fin m → ℝ)
    (βᵢ : Fin (m + 1) → ℝ → ℝ) (αᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T))
    (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0)
    (hB₁ : 0 < ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s))
    (hβ_eq : ∀ j : Fin m, j.1 ≠ 0 →
      ∫ s in 0..T, βᵢ j.castSucc s = ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s))
    (hα_eq : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s))
    (hlam : 2 / (∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s)) < lam) :
    (∃ S : Finset (ℝ → ℝ × ℝ), S.card = muCount (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z) ∧
    (Even (n * m) → ∃ S_tot : Finset (ℝ → ℝ × ℝ), S_tot.card = nuCount (n * m) ∧
      ∀ z ∈ S_tot, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z) := by
  classical
  set B₁ := ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s); set B_last := ∫ s in 0..T, βᵢ (Fin.last m) s
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hB₁) hlam
  have hr : 2 < lam * B₁ := by linarith [(div_lt_iff₀ hB₁).mp hlam]
  have hsum_add : (∫ s in 0..T, βᵢ 0 s) + B_last = B₁ :=
    (intervalIntegral.integral_add ((hβ_c 0).intervalIntegrable_of_Icc hw.1.le)
      ((hβ_c (Fin.last m)).intervalIntegrable_of_Icc hw.1.le)).symm
  have hP_eq : ∀ {p : ℝ × ℝ}, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p =
      betaShear lam B_last ((singleHumpMapBA 1 (lam * B₁) (lam * B₁))^[m]
        (betaShear (-lam) B_last p)) := fun {p} hp ↦ by
    rw [volterraPoincareMap_eq_asymmBA_conj hlam_pos.le hw hm t0 t1 t2 t3 βᵢ αᵢ ht_first ht_pair
      ht_last hβ_c hα_c hβ_sum hα_sum hβ_supp hα_supp hp]
    have hB : (fun j : Fin m ↦ if j.1 = 0 then (∫ s in 0..T, βᵢ 0 s) + B_last else
        ∫ s in 0..T, βᵢ j.castSucc s) = fun _ ↦ B₁ := by
      funext j; split_ifs with hj; exacts [hsum_add, hβ_eq j hj]
    rw [hB, funext hα_eq, humpChainBA_const_eq_iterate, singleHumpMapBA_eq_one_mul]
  obtain ⟨P, hP_card, hP_mem⟩ := exists_diag_fixed_singleHumpMap false (n * m) hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hP_card hP_mem
  have run_conj := fun {Q : Finset (ℝ × ℝ)} hQ ↦ conjugate_coexistence_states hn hlam_pos.le hw
    (betaShear lam B_last) (betaShear (-lam) B_last) (singleHumpMapBA 1 (lam * B₁) (lam * B₁))
    (betaShear_injective lam B_last) (fun {q} h ↦ ⟨h.1, mul_pos h.2 (exp_pos _)⟩)
    (fun {p} h ↦ ⟨h.1, mul_pos h.2 (exp_pos _)⟩) (betaShear_inv lam B_last)
    (betaShear_eq_one_iff lam B_last).mp
    (fun hq ↦ (bijOn_singleHumpMapBA_posQuadrant 1 (lam * B₁) (lam * B₁)).mapsTo hq)
    hP_eq (P := Q) hQ
  refine ⟨?_, fun heven ↦ ?_⟩
  · obtain ⟨S, hSc, hSm⟩ :=
      run_conj fun q hq ↦ ⟨(hP_mem q hq).1, (hP_mem q hq).2.1, (hP_mem q hq).2.2.2⟩
    exact ⟨S, hSc.trans hP_card, hSm⟩
  · have hlam' : 2 / √(B₁ * B₁) < lam := by rwa [sqrt_mul_self hB₁.le]
    obtain ⟨q₁, q₂, hqne, hpair⟩ :=
      Set.ncard_eq_two.mp (ncard_singleHumpMapBA_sq_fixed hB₁ hB₁ hlam')
    have hm1 : q₁ ∈ {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧
        (singleHumpMapBA lam B₁ B₁)^[2] q = q} := hpair ▸ Or.inl rfl
    have hm2 : q₂ ∈ {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧
        (singleHumpMapBA lam B₁ B₁)^[2] q = q} := hpair ▸ Or.inr rfl
    have hanti {q : ℝ × ℝ} (hq : (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧
        (singleHumpMapBA lam B₁ B₁)^[2] q = q) :
        q ∉ P ∧ (singleHumpMapBA 1 (lam * B₁) (lam * B₁))^[n * m] q = q := by
      have had := singleHumpMapBA_sq_fixed_antidiag hlam_pos hB₁ hq.1 hq.2.2
      refine ⟨fun hm ↦ hq.2.1 (Prod.ext (by linarith [(hP_mem q hm).2.2.1])
        (by linarith [(hP_mem q hm).2.2.1])), ?_⟩
      obtain ⟨k, hkm⟩ := heven; rw [show n * m = 2 * k by omega, iterate_mul]
      have hsq : (singleHumpMapBA 1 (lam * B₁) (lam * B₁))^[2] q = q := by
        simpa only [← singleHumpMapBA_eq_one_mul] using hq.2.2
      exact (IsFixedPt.iterate hsq k).eq
    set Ptot := insert q₁ (insert q₂ P)
    have hPtot_card : Ptot.card = nuCount (n * m) := by
      rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim hqne (hanti hm1).1),
        Finset.card_insert_of_notMem (hanti hm2).1, hP_card]
      have hnm : 2 ≤ n * m := by have := Nat.mul_pos hn hm; rcases heven with ⟨k, hk⟩; omega
      rcases heven with ⟨k, hk⟩; simp only [nuCount_def, muCount_def,
        show Even (n * m) from ⟨k, hk⟩, ↓reduceIte]; omega
    obtain ⟨S_tot, hSc, hSm⟩ := run_conj (Q := Ptot) fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'; · exact ⟨hm1.1, hm1.2.1, (hanti hm1).2⟩
      · rcases Finset.mem_insert.mp hq' with rfl | hq''; · exact ⟨hm2.1, hm2.2.1, (hanti hm2).2⟩
        · exact ⟨(hP_mem q hq'').1, (hP_mem q hq'').2.1, (hP_mem q hq'').2.2.2⟩
    exact ⟨S_tot, hSc.trans hPtot_card, hSm⟩

private lemma two_mul_card_coprime_half_totient {N : ℕ} (hN : 2 < N) :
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
    obtain ⟨j, ⟨_, _⟩, rfl⟩ := ha'; omega
  have hinj : InjOn (fun j ↦ N - j) ↑J := fun a ha b hb h ↦ by
    simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    dsimp only at h; omega
  rw [Nat.totient_eq_card_coprime, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj, two_mul]

private lemma exists_diag_minPeriod_singleHumpMap (isAB : Bool) {N : ℕ} (hN : 2 < N)
    {r : ℝ} (hr : 2 < r) : ∃ P : Finset (ℝ × ℝ), P.card = Nat.totient N ∧
      ∀ q ∈ P, (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧
        (if isAB then (singleHumpMapAB 1 r r)^[N] q else (singleHumpMapBA 1 r r)^[N] q) = q ∧
        ∀ d, 1 ≤ d → d < N →
          (if isAB then (singleHumpMapAB 1 r r)^[d] q else (singleHumpMapBA 1 r r)^[d] q) ≠ q := by
  classical
  let J := (Finset.Icc 1 ((N - 1) / 2)).filter (Nat.Coprime · N)
  have build (ang : ℝ → ℝ) (F : ℝ × ℝ → ℝ × ℝ) (Xp Xn : J → ℝ)
      (hXp : ∀ j : J, 0 < Xp j ∧ ang (Xp j) = (j.1 : ℝ) * π)
      (hXn : ∀ j : J, Xn j < 0 ∧ ang (Xn j) = (j.1 : ℝ) * π)
      (hF : ∀ X ≠ 0, ∀ j : J, ang X = (j.1 : ℝ) * π →
        F^[N] (exp X, exp X) = (exp X, exp X) ∧
        ∀ d, 1 ≤ d → d < N → F^[d] (exp X, exp X) ≠ (exp X, exp X)) :
      ∃ P : Finset (ℝ × ℝ), P.card = Nat.totient N ∧
        ∀ q ∈ P, (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧ F^[N] q = q ∧
          ∀ d, 1 ≤ d → d < N → F^[d] q ≠ q := by
    let Xof : J ⊕ J → ℝ := Sum.elim Xp Xn
    have hX_ne (u : J ⊕ J) : Xof u ≠ 0 := by
      cases u with | inl j => exact (hXp j).1.ne' | inr j => exact (hXn j).1.ne
    have ang_inj {X Y : ℝ} {j k : J} (hj : ang X = (j.1 : ℝ) * π) (hk : ang Y = (k.1 : ℝ) * π)
        (heq : X = Y) : j = k := by
      have h1 : (j.1 : ℝ) * π = (k.1 : ℝ) * π := by rw [← hj, ← hk, heq]
      exact Subtype.ext (by exact_mod_cast mul_right_cancel₀ pi_ne_zero h1)
    have hX_inj : Injective Xof := fun u v heq ↦ by
      cases u with
      | inl j => cases v with
        | inl k => exact congrArg Sum.inl (ang_inj (hXp j).2 (hXp k).2 heq)
        | inr k => change Xp j = Xn k at heq; linarith [(hXp j).1, (hXn k).1]
      | inr j => cases v with
        | inl k => change Xn j = Xp k at heq; linarith [(hXn j).1, (hXp k).1]
        | inr k => exact congrArg Sum.inr (ang_inj (hXn j).2 (hXn k).2 heq)
    refine ⟨Finset.univ.image (fun u ↦ (exp (Xof u), exp (Xof u))), ?_, fun q hq ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ fun _ _ h ↦ hX_inj (exp_injective (congrArg Prod.fst h)),
        Finset.card_univ, Fintype.card_sum, Fintype.card_coe, ← two_mul,
        two_mul_card_coprime_half_totient hN]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq
      have hFu : F^[N] (exp (Xof u), exp (Xof u)) = (exp (Xof u), exp (Xof u)) ∧
          ∀ d, 1 ≤ d → d < N → F^[d] (exp (Xof u), exp (Xof u)) ≠ (exp (Xof u), exp (Xof u)) := by
        cases u with
        | inl j => exact hF (Xp j) (hXp j).1.ne' j (hXp j).2
        | inr j => exact hF (Xn j) (hXn j).1.ne j (hXn j).2
      exact ⟨⟨exp_pos _, exp_pos _⟩,
        fun h1 ↦ hX_ne u ((exp_eq_one_iff _).mp (congrArg Prod.fst h1)), hFu.1, hFu.2⟩
  have hj_mem (j : J) : 1 ≤ j.1 ∧ j.1 ≤ (N - 1) / 2 ∧ Nat.Coprime j.1 N :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1).1,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1).2, (Finset.mem_filter.mp j.2).2⟩
  cases isAB
  · simp only [Bool.false_eq_true, ↓reduceIte]
    choose Xp hXp1 hXp2 using fun j : J ↦ (exists_pos_and_neg_halfStepAngleBA_eq_mul_pi
      (by omega) hr (hj_mem j).1 (hj_mem j).2.1).1
    choose Xn hXn1 hXn2 using fun j : J ↦ (exists_pos_and_neg_halfStepAngleBA_eq_mul_pi
      (by omega) hr (hj_mem j).1 (hj_mem j).2.1).2
    exact build (halfStepAngleBA r N) (singleHumpMapBA 1 r r) Xp Xn
      (fun j ↦ ⟨hXp1 j, hXp2 j⟩) (fun j ↦ ⟨hXn1 j, hXn2 j⟩) fun X hX j hang ↦
        ⟨(singleHumpMapBA_iterate_expCoord_diag_iff_angle N (by linarith) hX).mpr ⟨j.1, hang⟩,
          halfStepAngleBA_minimalPeriod_of_coprime (by linarith) hX hang (hj_mem j).2.2⟩
  · simp only [↓reduceIte]
    have hdiv_le : (N - 1) / 2 ≤ N / 2 := Nat.div_le_div_right (Nat.sub_le N 1)
    choose Xp hXp1 hXp2 using fun j : J ↦ (exists_pos_and_neg_halfStepAngleAB_eq_mul_pi
      (by omega) hr (hj_mem j).1 ((hj_mem j).2.1.trans hdiv_le)).1
    choose Xn hXn1 hXn2 using fun j : J ↦ (exists_pos_and_neg_halfStepAngleAB_eq_mul_pi
      (by omega) hr (hj_mem j).1 ((hj_mem j).2.1.trans hdiv_le)).2
    exact build (halfStepAngleAB r N) (singleHumpMapAB 1 r r) Xp Xn
      (fun j ↦ ⟨hXp1 j, hXp2 j⟩) (fun j ↦ ⟨hXn1 j, hXn2 j⟩) fun X hX j hang ↦
        ⟨(singleHumpMapAB_iterate_expCoord_diag_iff_angle N (by linarith) hX).mpr ⟨j.1, hang⟩,
          halfStepAngleAB_minimalPeriod_of_coprime (by linarith) hX hang (hj_mem j).2.2⟩

private lemma conjugate_minimalPeriod_states {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {T lam : ℝ}
    (hlam : 0 < lam) {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    (hα_pos : 0 < ∫ s in 0..T, α s) (hβ_pos : 0 < ∫ s in 0..T, β s)
    (S Sinv G : ℝ × ℝ → ℝ × ℝ) (hS_inj : Injective S)
    (hS_pos : ∀ {q}, 0 < q.1 ∧ 0 < q.2 → 0 < (S q).1 ∧ 0 < (S q).2)
    (hSinv_pos : ∀ {p}, 0 < p.1 ∧ 0 < p.2 → 0 < (Sinv p).1 ∧ 0 < (Sinv p).2)
    (hS_inv : ∀ q, Sinv (S q) = q) (hS_one : ∀ {q}, S q = (1, 1) → q = (1, 1))
    (hG_pos : ∀ {q}, 0 < q.1 ∧ 0 < q.2 → 0 < (G q).1 ∧ 0 < (G q).2)
    (hP_eq : ∀ {p}, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = S (G^[m] (Sinv p)))
    {P : Finset (ℝ × ℝ)}
    (hP : ∀ q ∈ P, (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧ G^[n * m] q = q ∧
      ∀ d, 1 ≤ d → d < n * m → G^[d] q ≠ q) :
    ∃ Q : Finset (ℝ → ℝ × ℝ), Q.card = P.card ∧
      ∀ z ∈ Q, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z := by
  classical
  have hGm_pos (k : ℕ) {q : ℝ × ℝ} (hq : 0 < q.1 ∧ 0 < q.2) :
      0 < (G^[k] q).1 ∧ 0 < (G^[k] q).2 := by
    induction k with | zero => exact hq | succ _ ih => rw [iterate_succ_apply']; exact hG_pos ih
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ S (G^[m] (Sinv p))
  have hPF_it (k : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
      (volterraPoincareMap T lam α β)^[k] p = F^[k] p := by
    induction k generalizing p with | zero => simp | succ _ ih =>
      rw [iterate_succ_apply, iterate_succ_apply, hP_eq hp]
      exact ih (hS_pos (hGm_pos m (hSinv_pos hp)))
  let Φ : ℝ × ℝ → (ℝ → ℝ × ℝ) := fun q t ↦ volterraFlow lam α β 0 t (S q)
  have hΦ_inj : InjOn Φ ↑P := fun q₁ h₁ q₂ h₂ heq ↦ hS_inj <| by
    have h0 := congrFun heq 0; dsimp only [Φ] at h0
    rwa [volterraFlow_init lam α β 0 (hS_pos (hP q₁ h₁).1),
      volterraFlow_init lam α β 0 (hS_pos (hP q₂ h₂).1)] at h0
  refine ⟨P.image Φ, Finset.card_image_of_injOn hΦ_inj, fun z hz ↦ ?_⟩
  obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hq_pos, hq_ne, hq_fix, hq_min⟩ := hP q hqP
  have hp_pos := hS_pos hq_pos
  have hp_fix : (volterraPoincareMap T lam α β)^[n] (S q) = S q := by
    rw [hPF_it n hp_pos]; dsimp only [F]
    rw [iterate_conj_inv hS_inv, ← iterate_mul, mul_comm m n, hq_fix]
  have hcoex : IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β (Φ q) := by
    refine ⟨(isCoexistenceState_volterraFlow_iff_iterate_eq hlam.le hw hn hp_pos).mpr hp_fix, ?_⟩
    dsimp only [Φ]; rw [volterraFlow_init lam α β 0 hp_pos]; exact mt hS_one hq_ne
  have hnonconst : IsNonconstantSol (Φ q) := by
    by_contra hnc; rw [isNonconstantSol_iff] at hnc; push Not at hnc
    have hvf (t : ℝ) : volterraField lam α β t (Φ q 0) = 0 := by
      have hd1 := (hasDerivAt_const t (Φ q 0)).congr_of_eventuallyEq (.of_forall hnc)
      have hd2 := hcoex.1.1.2 t; rw [hnc t] at hd2
      exact hd2.unique hd1
    rcases ne_or_eq (Φ q 0).2 1 with hv | hv
    · have hα0 : ∀ s ∈ uIcc 0 T, α s = 0 := fun s _ ↦ by
        have h1 := congrArg Prod.fst (hvf s); rw [volterraField_apply] at h1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
          (sub_ne_zero.mpr hv.symm))).resolve_right (hcoex.1.2 0).1.ne')).resolve_left hlam.ne'
      have hint : ∫ s in 0..T, α s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) hα0]; simp
      linarith
    · have hu : (Φ q 0).1 ≠ 1 := fun hu1 ↦ hcoex.2 (Prod.ext hu1 hv)
      have hβ0 : ∀ s ∈ uIcc 0 T, β s = 0 := fun s _ ↦ by
        have h2 := congrArg Prod.snd (hvf s); rw [volterraField_apply] at h2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right
          (fun h ↦ hu (by linarith)))).resolve_right (hcoex.1.2 0).2.ne')).resolve_left hlam.ne'
      have hint : ∫ s in 0..T, β s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) hβ0]; simp
      linarith
  refine ⟨hcoex, hn, hnonconst, hcoex.1.1.1, fun d hd1 hdn hper ↦ ?_⟩
  have hzd : (volterraPoincareMap T lam α β)^[d] (S q) = S q := by
    rw [volterraPoincareMap_iterate hlam.le hw d hp_pos]
    simpa [Φ, zero_add, volterraFlow_init lam α β 0 hp_pos] using hper 0
  rw [hPF_it d hp_pos] at hzd; dsimp only [F] at hzd
  rw [iterate_conj_inv hS_inv, ← iterate_mul, mul_comm m d] at hzd
  exact hq_min (d * m) (Nat.mul_pos hd1 hm) (Nat.mul_lt_mul_of_pos_right hdn hm) (hS_inj hzd)

private lemma asymm_integrals_pos {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) {w₀ w₁ : ℝ → ℝ}
    (w₀ᵢ : Fin (m + 1) → ℝ → ℝ) (w₁ᵢ : Fin m → ℝ → ℝ)
    (hw₀_c : ∀ i, ContinuousOn (w₀ᵢ i) (Icc 0 T)) (hw₁_c : ∀ j, ContinuousOn (w₁ᵢ j) (Icc 0 T))
    (hw₀_sum : ∀ t ∈ Icc 0 T, w₀ t = ∑ i, w₀ᵢ i t)
    (hw₁_sum : ∀ t ∈ Icc 0 T, w₁ t = ∑ j, w₁ᵢ j t)
    (hA₁ : 0 < ∫ s in 0..T, (w₀ᵢ 0 s + w₀ᵢ (Fin.last m) s))
    (hw₀_eq : ∀ i : Fin m, i.1 ≠ 0 →
      ∫ s in 0..T, w₀ᵢ i.castSucc s = ∫ s in 0..T, (w₀ᵢ 0 s + w₀ᵢ (Fin.last m) s))
    (hw₁_eq : ∀ j : Fin m,
      ∫ s in 0..T, w₁ᵢ j s = ∫ s in 0..T, (w₀ᵢ 0 s + w₀ᵢ (Fin.last m) s)) :
    (0 < ∫ s in 0..T, w₀ s) ∧ (0 < ∫ s in 0..T, w₁ s) := by
  set A₁ := ∫ s in 0..T, (w₀ᵢ 0 s + w₀ᵢ (Fin.last m) s)
  have hi0 (i : Fin (m + 1)) : IntervalIntegrable (w₀ᵢ i) MeasureTheory.volume 0 T :=
    (hw₀_c i).intervalIntegrable_of_Icc hT
  have hi1 (j : Fin m) : IntervalIntegrable (w₁ᵢ j) MeasureTheory.volume 0 T :=
    (hw₁_c j).intervalIntegrable_of_Icc hT
  have h0 : ∫ s in 0..T, w₀ s = (m : ℝ) * A₁ := by
    rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hw₀_sum),
      intervalIntegral.integral_finsetSum fun i _ ↦ hi0 i, Fin.sum_univ_castSucc]
    have h0mem : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    have h0c : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
    rw [← Finset.add_sum_erase _ _ h0mem, h0c]
    have hpair : (∫ s in 0..T, w₀ᵢ 0 s) + ∫ s in 0..T, w₀ᵢ (Fin.last m) s = A₁ :=
      (intervalIntegral.integral_add (hi0 0) (hi0 (Fin.last m))).symm
    have hrest : ∑ x ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), ∫ s in 0..T, w₀ᵢ x.castSucc s =
        ∑ _ ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), A₁ := Finset.sum_congr rfl fun x hx ↦
      hw₀_eq x fun hx0 ↦ (Finset.mem_erase.mp hx).1 (Fin.ext hx0)
    rw [add_assoc, add_comm (∑ x ∈ _, _), ← add_assoc, hpair, hrest, Finset.sum_const,
      Finset.card_erase_of_mem h0mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hm
    calc A₁ + ((m - 1 : ℕ) : ℝ) * A₁ = (1 + ((m - 1 : ℕ) : ℝ)) * A₁ := by ring
      _ = (m : ℝ) * A₁ := by rw [hm1]
  have h1 : ∫ s in 0..T, w₁ s = (m : ℝ) * A₁ := by
    rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hw₁_sum),
      intervalIntegral.integral_finsetSum fun j _ ↦ hi1 j]
    simp only [hw₁_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  exact ⟨h0 ▸ mul_pos hm_pos hA₁, h1 ▸ mul_pos hm_pos hA₁⟩

/-- Minimal-period subharmonics for asymmetric `(m + 1, m)` `AB` weights (Theorem 2.5 + 2.4):
for `n * m > 2` and `λ > 2 / A₁`, there exist at least `Nat.totient (n * m)` distinct nontrivial
`nT`-periodic coexistence states of minimal period `nT`. -/
theorem theorem2_5_minimalPeriod_AB {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : 2 < n * m)
    {T lam : ℝ} {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (t0 t1 : Fin (m + 1) → ℝ)
    (t2 t3 : Fin m → ℝ) (αᵢ : Fin (m + 1) → ℝ → ℝ) (βᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T))
    (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0)
    (hA₁ : 0 < ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s))
    (hα_eq : ∀ i : Fin m, i.1 ≠ 0 →
      ∫ s in 0..T, αᵢ i.castSucc s = ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s))
    (hβ_eq : ∀ j : Fin m, ∫ s in 0..T, βᵢ j s = ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s))
    (hlam : 2 / (∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s)) < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z := by
  set A₁ := ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last m) s); set A_last := ∫ s in 0..T, αᵢ (Fin.last m) s
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA₁) hlam
  have hr : 2 < lam * A₁ := by linarith [(div_lt_iff₀ hA₁).mp hlam]
  have hsum_add : (∫ s in 0..T, αᵢ 0 s) + A_last = A₁ :=
    (intervalIntegral.integral_add ((hα_c 0).intervalIntegrable_of_Icc hw.1.le)
      ((hα_c (Fin.last m)).intervalIntegrable_of_Icc hw.1.le)).symm
  obtain ⟨hα_pos, hβ_pos⟩ :=
    asymm_integrals_pos hw.1.le hm αᵢ βᵢ hα_c hβ_c hα_sum hβ_sum hA₁ hα_eq hβ_eq
  obtain ⟨P, hP_card, hP_mem⟩ := exists_diag_minPeriod_singleHumpMap true hnm hr
  simp only [↓reduceIte] at hP_mem
  obtain ⟨S, hS_card, hS_mem⟩ := conjugate_minimalPeriod_states hn hm hlam_pos hw hα_pos hβ_pos
    (alphaShear lam A_last) (alphaShear (-lam) A_last) (singleHumpMapAB 1 (lam * A₁) (lam * A₁))
    (alphaShear_injective lam A_last) (fun {q} h ↦ ⟨mul_pos h.1 (exp_pos _), h.2⟩)
    (fun {p} h ↦ ⟨mul_pos h.1 (exp_pos _), h.2⟩) (alphaShear_inv lam A_last)
    (alphaShear_eq_one_iff lam A_last).mp
    (fun hq ↦ (bijOn_singleHumpMapAB_posQuadrant 1 (lam * A₁) (lam * A₁)).mapsTo hq)
    (fun {p} hp ↦ by
      rw [volterraPoincareMap_eq_asymmAB_conj hlam_pos.le hw hm t0 t1 t2 t3 αᵢ βᵢ ht_first ht_pair
        ht_last hα_c hβ_c hα_sum hβ_sum hα_supp hβ_supp hp]
      have hA : (fun i : Fin m ↦ if i.1 = 0 then (∫ s in 0..T, αᵢ 0 s) + A_last else
          ∫ s in 0..T, αᵢ i.castSucc s) = fun _ ↦ A₁ := by
        funext i; split_ifs with hi; exacts [hsum_add, hα_eq i hi]
      rw [hA, funext hβ_eq, humpChainAB_const_eq_iterate, singleHumpMapAB_eq_one_mul])
    (P := P) hP_mem
  exact ⟨S, hS_card.trans hP_card, hS_mem⟩

/-- Minimal-period subharmonics for asymmetric `(m, m + 1)` `BA` weights (Theorem 2.5 + 2.4):
for `n * m > 2` and `λ > 2 / B₁`, there exist at least `Nat.totient (n * m)` distinct nontrivial
`nT`-periodic coexistence states of minimal period `nT`. -/
theorem theorem2_5_minimalPeriod_BA {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : 2 < n * m)
    {T lam : ℝ} {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (t0 t1 : Fin (m + 1) → ℝ)
    (t2 t3 : Fin m → ℝ) (βᵢ : Fin (m + 1) → ℝ → ℝ) (αᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T))
    (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0)
    (hB₁ : 0 < ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s))
    (hβ_eq : ∀ j : Fin m, j.1 ≠ 0 →
      ∫ s in 0..T, βᵢ j.castSucc s = ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s))
    (hα_eq : ∀ i : Fin m, ∫ s in 0..T, αᵢ i s = ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s))
    (hlam : 2 / (∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s)) < lam) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = Nat.totient (n * m) ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧
        HasMinimalPeriodMultiple n T z := by
  set B₁ := ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last m) s); set B_last := ∫ s in 0..T, βᵢ (Fin.last m) s
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hB₁) hlam
  have hr : 2 < lam * B₁ := by linarith [(div_lt_iff₀ hB₁).mp hlam]
  have hsum_add : (∫ s in 0..T, βᵢ 0 s) + B_last = B₁ :=
    (intervalIntegral.integral_add ((hβ_c 0).intervalIntegrable_of_Icc hw.1.le)
      ((hβ_c (Fin.last m)).intervalIntegrable_of_Icc hw.1.le)).symm
  obtain ⟨hβ_pos, hα_pos⟩ :=
    asymm_integrals_pos hw.1.le hm βᵢ αᵢ hβ_c hα_c hβ_sum hα_sum hB₁ hβ_eq hα_eq
  obtain ⟨P, hP_card, hP_mem⟩ := exists_diag_minPeriod_singleHumpMap false hnm hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hP_mem
  obtain ⟨S, hS_card, hS_mem⟩ := conjugate_minimalPeriod_states hn hm hlam_pos hw hα_pos hβ_pos
    (betaShear lam B_last) (betaShear (-lam) B_last) (singleHumpMapBA 1 (lam * B₁) (lam * B₁))
    (betaShear_injective lam B_last) (fun {q} h ↦ ⟨h.1, mul_pos h.2 (exp_pos _)⟩)
    (fun {p} h ↦ ⟨h.1, mul_pos h.2 (exp_pos _)⟩) (betaShear_inv lam B_last)
    (betaShear_eq_one_iff lam B_last).mp
    (fun hq ↦ (bijOn_singleHumpMapBA_posQuadrant 1 (lam * B₁) (lam * B₁)).mapsTo hq)
    (fun {p} hp ↦ by
      rw [volterraPoincareMap_eq_asymmBA_conj hlam_pos.le hw hm t0 t1 t2 t3 βᵢ αᵢ ht_first ht_pair
        ht_last hβ_c hα_c hβ_sum hα_sum hβ_supp hα_supp hp]
      have hB : (fun j : Fin m ↦ if j.1 = 0 then (∫ s in 0..T, βᵢ 0 s) + B_last else
          ∫ s in 0..T, βᵢ j.castSucc s) = fun _ ↦ B₁ := by
        funext j; split_ifs with hj; exacts [hsum_add, hβ_eq j hj]
      rw [hB, funext hα_eq, humpChainBA_const_eq_iterate, singleHumpMapBA_eq_one_mul])
    (P := P) hP_mem
  exact ⟨S, hS_card.trans hP_card, hS_mem⟩

/-! ### 4. Nonexistence and Constant Counterexample (Lemma 2.2) -/
private lemma eq_zero_of_periodic_Icc {T : ℝ} (hT : 0 < T) {φ : ℝ → ℝ} (hper : Periodic φ T)
    (h0 : ∀ t ∈ Icc 0 T, φ t = 0) (t : ℝ) : φ t = 0 := by
  let k : ℤ := ⌊t / T⌋
  have hmem : t - (k : ℝ) * T ∈ Icc 0 T :=
    ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))],
     by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]⟩
  rw [show φ t = φ (t - (k : ℝ) * T) by simpa [sub_add_cancel] using hper.int_mul k (t - k * T),
    h0 _ hmem]

private lemma eq_zero_of_integral_zero {T : ℝ} (hT : 0 < T) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hper : Periodic φ T) (hnn : ∀ t, 0 ≤ φ t) (hI : ∫ s in 0..T, φ s = 0) (t : ℝ) : φ t = 0 :=
  eq_zero_of_periodic_Icc hT hper (fun s hs ↦ by_contra fun hne ↦ by
    linarith [intervalIntegral.integral_pos hT hc.continuousOn (fun x _ ↦ hnn x)
      ⟨s, hs, lt_of_le_of_ne (hnn s) (Ne.symm hne)⟩]) t

private lemma integral_nat_mul_of_periodic {T : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hper : Periodic φ T) : ∀ n : ℕ, ∫ s in 0..(n : ℝ) * T, φ s = (n : ℝ) * ∫ s in 0..T, φ s
  | 0 => by simp
  | k + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 ((k : ℝ) * T)) (hφ.intervalIntegrable _ ((k : ℝ) * T + T)),
      integral_nat_mul_of_periodic hφ hper k,
      hper.intervalIntegral_add_eq ((k : ℝ) * T) 0, zero_add]
    ring

/-- Erratum #3 counterexample to Lemma 2.2(i): for `k = 1, ℓ = 0` (`β ≡ 0` and
`0 < ∫ α`), any constant `(2, 1)` is a nontrivial `nT`-periodic coexistence state. -/
theorem lemma2_2_i_constant_counterexample (n : ℕ) :
    ∃ (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ), AdmissibleWeights 1 α β ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (1 / 4 : ℝ) (3 / 4) → α t = 0) ∧
      (0 < ∫ s in (0 : ℝ)..1, α s) ∧ (∀ t, β t = 0) ∧ (∀ t, z t = (2, 1)) ∧
      IsNontrivialCoexistenceState ((n : ℝ) * 1) 1 α β z := by
  let α : ℝ → ℝ := fun t ↦ max 0 (-cos (2 * π * t))
  let β : ℝ → ℝ := fun _ ↦ 0; let z : ℝ → ℝ × ℝ := fun _ ↦ (2, 1)
  have hα_c : Continuous α :=
    continuous_const.max (continuous_cos.comp (continuous_const.mul continuous_id)).neg
  have hα_per : Periodic α 1 := fun t ↦ by dsimp [α]; rw [mul_add, mul_one, cos_add_two_pi]
  have hw : AdmissibleWeights 1 α β :=
    ⟨zero_lt_one, hα_c, continuous_const, hα_per, fun _ ↦ rfl, fun _ ↦ ⟨le_max_left _ _, le_rfl⟩⟩
  have hsupp : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (1 / 4 : ℝ) (3 / 4) → α t = 0 := fun t ht hnot ↦ by
    have hcos : 0 ≤ cos (2 * π * t) := by
      rcases not_and_or.mp hnot with hlo | hhi
      · have h1 := not_le.mp hlo
        exact cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, pi_pos], by nlinarith [pi_pos]⟩
      · have h1 := not_le.mp hhi; rw [← cos_two_pi_sub]
        exact cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.2, pi_pos], by nlinarith [pi_pos]⟩
    exact max_eq_left (by linarith)
  have hA : 0 < ∫ s in (0 : ℝ)..1, α s := by
    refine intervalIntegral.integral_pos zero_lt_one hα_c.continuousOn
      (fun x _ ↦ le_max_left _ _) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [α]; rw [show 2 * π * (1 / 2 : ℝ) = π by ring, cos_pi]; norm_num
  refine ⟨α, β, z, hw, hsupp, hA, fun _ ↦ rfl, fun _ ↦ rfl, ⟨⟨⟨fun _ ↦ rfl, fun t ↦ ?_⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, by simp [z]⟩⟩
  have hvf : volterraField 1 α β t (z t) = 0 := by ext <;> simp [volterraField_apply, β, z]
  simpa only [hvf] using hasDerivAt_const t ((2 : ℝ), (1 : ℝ))

/-- True intended form of Lemma 2.2(i): if `k + ℓ = 1` (either `β ≡ 0` or `α ≡ 0`
on `[0, T]`), then every `nT`-periodic coexistence state (`n ≥ 1`) is constant. -/
theorem lemma2_2_i_nonconstant {T lam : ℝ} {n : ℕ} (hn : 1 ≤ n) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β)
    (h1 : (∀ t ∈ Icc 0 T, β t = 0) ∨ (∀ t ∈ Icc 0 T, α t = 0))
    {z : ℝ → ℝ × ℝ} (hz : IsCoexistenceState ((n : ℝ) * T) lam α β z) :
    ¬ IsNonconstantSol z := by
  rw [isNonconstantSol_iff]; push Not
  have hflow (t : ℝ) : z t = volterraFlow lam α β 0 t (z 0) :=
    eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz.2 hz.1.2 0 t
  have hper0 : volterraFlow lam α β 0 ((n : ℝ) * T) (z 0) = z 0 := by
    simpa [← hflow ((n : ℝ) * T), zero_add] using hz.1.1 0
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases h1 with hβ0 | hα0
  · have hβ_all := eq_zero_of_periodic_Icc hw.1 hw.2.2.2.2.1 hβ0
    have hfl (t : ℝ) : z t = alphaShear lam (∫ s in 0..t, α s) (z 0) := by
      rw [hflow t]; exact volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 (fun s _ ↦ hβ_all s) (hz.2 0)
    have hper1 : (1 - (z 0).2) * lam * ((n : ℝ) * ∫ s in 0..T, α s) = 0 := by
      have hx := congrArg Prod.fst ((hfl ((n : ℝ) * T)).symm.trans ((hflow _).trans hper0))
      rw [alphaShear_apply, integral_nat_mul_of_periodic hw.2.1 hw.2.2.2.1 n] at hx
      exact (exp_eq_one_iff _).mp (mul_left_cancel₀ (hz.2 0).1.ne' (by simpa using hx))
    rcases mul_eq_zero.mp hper1 with h12 | hint
    · intro t; rw [hfl t, alphaShear_apply, h12, zero_mul, exp_zero, mul_one]
    · rcases mul_eq_zero.mp hint with hn0 | hA0; · exact (hn_pos hn0).elim
      have hα_all := eq_zero_of_integral_zero hw.1 hw.2.1 hw.2.2.2.1 hw.alpha_nonneg hA0
      intro t; rw [hfl t, integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ hα_all s]
      simp [alphaShear_apply]
  · have hα_all := eq_zero_of_periodic_Icc hw.1 hw.2.2.2.1 hα0
    have hfl (t : ℝ) : z t = betaShear lam (∫ s in 0..t, β s) (z 0) := by
      rw [hflow t]; exact volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 (fun s _ ↦ hα_all s) (hz.2 0)
    have hper1 : ((z 0).1 - 1) * lam * ((n : ℝ) * ∫ s in 0..T, β s) = 0 := by
      have hy := congrArg Prod.snd ((hfl ((n : ℝ) * T)).symm.trans ((hflow _).trans hper0))
      rw [betaShear_apply, integral_nat_mul_of_periodic hw.2.2.1 hw.2.2.2.2.1 n] at hy
      exact (exp_eq_one_iff _).mp (mul_left_cancel₀ (hz.2 0).2.ne' (by simpa using hy))
    rcases mul_eq_zero.mp hper1 with h12 | hint
    · intro t; rw [hfl t, betaShear_apply, h12, zero_mul, exp_zero, mul_one]
    · rcases mul_eq_zero.mp hint with hn0 | hB0; · exact (hn_pos hn0).elim
      have hβ_all := eq_zero_of_integral_zero hw.1 hw.2.2.1 hw.2.2.2.2.1 hw.beta_nonneg hB0
      intro t; rw [hfl t, integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ hβ_all s]
      simp [betaShear_apply]

private lemma alpha_beta_alpha_fixed_eq_one {lam A₁ B₁ A₂ : ℝ} (hlam : lam ≠ 0) (hB : B₁ ≠ 0)
    (hA : A₁ + A₂ ≠ 0) {u v : ℝ} (hv : 0 < v)
    (hfix : alphaShear lam A₂ (betaShear lam B₁ (alphaShear lam A₁ (u, v))) = (u, v)) :
    (u, v) = (1, 1) := by
  set u₁ := u * exp ((1 - v) * lam * A₁)
  have h2 : v = v * exp ((u₁ - 1) * lam * B₁) := by
    simpa [alphaShear_apply, betaShear_apply, u₁] using (congrArg Prod.snd hfix).symm
  have hu1 : u₁ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
    ((exp_eq_one_iff _).mp (mul_left_cancel₀ hv.ne' (by simpa using h2.symm)))
    ).resolve_right hB)).resolve_right hlam)
  have hu0 : u = exp ((1 - v) * lam * A₂) := by
    simpa [alphaShear_apply, betaShear_apply, u₁, hu1] using (congrArg Prod.fst hfix).symm
  have hv0 : v = 1 := by
    have h' := hu1; dsimp [u₁] at h'; rw [hu0, ← exp_add] at h'
    have he := (exp_eq_one_iff _).mp (by
      rwa [show (1 - v) * lam * A₂ + (1 - v) * lam * A₁ = (1 - v) * lam * (A₁ + A₂) by ring] at h')
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hA)).resolve_right hlam]
  rw [hv0, sub_self, zero_mul, zero_mul, exp_zero] at hu0; exact Prod.ext hu0 hv0

/-- Lemma 2.2(ii): for `λ > 0`, if `k + ℓ = 3` (either two `α`-humps separated by
one `β`-hump or two `β`-humps separated by one `α`-hump, all with positive integrals), there is no
nontrivial `T`-periodic coexistence state. -/
theorem lemma2_2_ii {T lam : ℝ} (hlam : 0 < lam) {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    (h3 :
      (∃ (t0 t1 : Fin 2 → ℝ) (t2 t3 : Fin 1 → ℝ) (αᵢ : Fin 2 → ℝ → ℝ) (βᵢ : Fin 1 → ℝ → ℝ),
        0 ≤ t0 0 ∧ (t0 0 < t1 0 ∧ t1 0 ≤ t2 0 ∧ t2 0 < t3 0 ∧ t3 0 ≤ t0 1) ∧
        (t0 1 < t1 1 ∧ t1 1 ≤ T) ∧
        (∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) ∧ (∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) ∧ (∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) ∧
        (∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0) ∧
        (∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0) ∧
        (∀ i, 0 < ∫ s in 0..T, αᵢ i s) ∧ (∀ j, 0 < ∫ s in 0..T, βᵢ j s)) ∨
      (∃ (t0 t1 : Fin 2 → ℝ) (t2 t3 : Fin 1 → ℝ) (βᵢ : Fin 2 → ℝ → ℝ) (αᵢ : Fin 1 → ℝ → ℝ),
        0 ≤ t0 0 ∧ (t0 0 < t1 0 ∧ t1 0 ≤ t2 0 ∧ t2 0 < t3 0 ∧ t3 0 ≤ t0 1) ∧
        (t0 1 < t1 1 ∧ t1 1 ≤ T) ∧
        (∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) ∧ (∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) ∧ (∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) ∧
        (∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0) ∧
        (∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0) ∧
        (∀ j, 0 < ∫ s in 0..T, βᵢ j s) ∧ (∀ i, 0 < ∫ s in 0..T, αᵢ i s))) :
    ¬ ∃ z : ℝ → ℝ × ℝ, IsNontrivialCoexistenceState T lam α β z := by
  rintro ⟨z, hz, hne⟩
  have hz' : IsCoexistenceState (((1 : ℕ) : ℝ) * T) lam α β z := by simpa using hz
  have hfix : volterraPoincareMap T lam α β (z 0) = z 0 := by
    have hfl := (isCoexistenceState_volterraFlow_iff_iterate_eq hlam.le hw le_rfl (hz.2 0)).mp
      ((funext fun t ↦ (eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz.2 hz.1.2 0 t
        ).symm : (fun t ↦ volterraFlow lam α β 0 t (z 0)) = z).symm ▸ hz')
    simpa only [iterate_one] using hfl
  rcases h3 with ⟨t0, t1, t2, t3, αᵢ, βᵢ, ht0, htp, htl, hαc, hβc, hαs, hβs, hα_s, hβ_s, hA, hB⟩ |
    ⟨t0, t1, t2, t3, βᵢ, αᵢ, ht0, htp, htl, hβc, hαc, hβs, hαs, hβ_s, hα_s, hB, hA⟩
  · have hP := volterraPoincareMap_eq_asymmAB hlam.le hw t0 t1 t2 t3 αᵢ βᵢ ht0
      (fun i ↦ by fin_cases i; exact htp) htl hαc hβc hαs hβs hα_s hβ_s (hz.2 0)
    rw [hfix, humpChainAB_one, singleHumpMapAB_apply,
      show (Fin.last 1 : Fin 2) = 1 from rfl, Fin.castSucc_zero] at hP
    exact hne (alpha_beta_alpha_fixed_eq_one hlam.ne' (hB 0).ne' (add_pos (hA 0) (hA 1)).ne'
      (hz.2 0).2 hP.symm)
  · have hP := volterraPoincareMap_eq_asymmBA hlam.le hw t0 t1 t2 t3 βᵢ αᵢ ht0
      (fun i ↦ by fin_cases i; exact htp) htl hβc hαc hβs hαs hβ_s hα_s (hz.2 0)
    rw [hfix, humpChainBA_one, singleHumpMapBA_apply,
      show (Fin.last 1 : Fin 2) = 1 from rfl, Fin.castSucc_zero] at hP
    have h1 (k : ℝ) (p : ℝ × ℝ) : (betaShear lam k p).swap = alphaShear (-lam) k p.swap := by
      ext
      · simp only [betaShear_apply, alphaShear_apply, Prod.fst_swap, Prod.snd_swap]
        congr 2; ring
      · simp only [betaShear_apply, alphaShear_apply, Prod.fst_swap, Prod.snd_swap]
    have h2 (k : ℝ) (p : ℝ × ℝ) : (alphaShear lam k p).swap = betaShear (-lam) k p.swap := by
      ext
      · simp only [betaShear_apply, alphaShear_apply, Prod.fst_swap, Prod.snd_swap]
      · simp only [betaShear_apply, alphaShear_apply, Prod.fst_swap, Prod.snd_swap]
        congr 2; ring
    have hsw := congrArg Prod.swap hP.symm; rw [h1, h2, h1] at hsw
    have h11 := alpha_beta_alpha_fixed_eq_one (neg_ne_zero.mpr hlam.ne') (hA 0).ne'
      (add_pos (hB 0) (hB 1)).ne' (hz.2 0).1 hsw
    exact hne (Prod.ext (congrArg Prod.snd h11) (congrArg Prod.fst h11))

end Papers.arxiv_2212_11280
