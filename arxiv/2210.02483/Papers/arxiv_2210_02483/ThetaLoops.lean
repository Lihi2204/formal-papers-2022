module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v1), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02483.BinorCalculus

import Mathlib.Data.Matrix.Mul

/-!
# Generalized Spin Coupling Paths, Loop-State Operators, and Theta Networks

This module extends `Papers.arxiv_2210_02483.BinorCalculus` from spin-`1/2` initial legs
(`d₀ = 1`) to arbitrary initial spins `j₁, k₁ ∈ ℕ / 2` (`d₀ = 2 j₁`), formalizing Lemma B.2
(`Chapters/thetaNet.tex`, lines 42–51, , eq. (B.7)), Corollary B.3
(`Chapters/thetaNet.tex`, lines 53–62, , eq. (B.8)), and Definition 4.3
(`Chapters/sufficient_cond.tex`, lines 31–39, ) of Mansuroglu and Sahlmann
(`arXiv:2210.02483v1`) under standard Lean axioms.

## Main declarations

* `SpinPathFrom`, `PackedSpinPathFrom`, `spinSeqFrom`, `IsValidSpinSeqFrom`, `spinSeqFromEquiv`:
  inductive spin-coupling paths starting at arbitrary doubled spin `d₀ = 2 j₁` with `m` steps.
* `stepMapFrom`, `rightPartialTraceMat`, `iterRightPartialTrace`: stepwise Clebsch–Gordan
  binor maps and iterated right partial traces over the `m` internal spin-`1/2` edges.
* `thetaProdFrom`, `thetaLoopOp`, `thetaLoopOp_same`, `thetaLoopOp_eq_zero_of_ne_init`,
  `thetaLoopOp_eq_zero_of_ne_end`: generalized loop-state contraction.
* `thetaValFrom`, `thetaNetworkFrom`, `thetaValFrom_eq_prod_mul`, `thetaNetworkFrom_eq_ite`,
  `spinPathEquivSpinPathFrom`: generalized theta-network evaluation, specialization bridge to
  `d₀ = 1`, and `d₀ = 2` witnesses.

## Source correspondence

* `Chapters/thetaNet.tex`:
  - Lemma B.2 (, eq. (B.7)): `thetaLoopOp`, `thetaProdFrom_eq_prod`,
    `thetaLoopOp_same`, `thetaLoopOp_eq_zero_of_ne_init`, `thetaLoopOp_eq_zero_of_ne_end`.
  - Corollary B.3 (, eq. (B.8)): `thetaValFrom`, `thetaValFrom_eq_prod_mul`,
    `thetaNetworkFrom`, `thetaNetworkFrom_eq_ite`.
* `Chapters/sufficient_cond.tex`:
  - Definition 4.3: `SpinPathFrom`, `IsValidSpinSeqFrom`,
    `thetaNetworkFrom`, `thetaValFrom`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix

namespace Papers.arxiv_2210_02483

/-! ### 1. Spin coupling paths with arbitrary initial spin `d₀` -/

section GeneralizedSpinPaths

/-- Inductive spin-coupling paths starting at doubled spin `d₀ = 2 j₁`, appending `m` spin-`1/2`
edges, and ending at doubled spin `d = 2 j_{m + 1}`. -/
inductive SpinPathFrom (d₀ : ℕ) : ℕ → ℕ → Type
  | base : SpinPathFrom d₀ 0 d₀
  | up {m d : ℕ} (p : SpinPathFrom d₀ m d) : SpinPathFrom d₀ (m + 1) (d + 1)
  | down {m d : ℕ} (p : SpinPathFrom d₀ m (d + 1)) : SpinPathFrom d₀ (m + 1) d

/-- Sigma bundle of `m`-step spin-coupling paths with initial and final doubled spins `(d₀, d)`. -/
abbrev PackedSpinPathFrom (m : ℕ) : Type := Σ d₀ : ℕ, Σ d : ℕ, SpinPathFrom d₀ m d

/-- Sequence of intermediate doubled spins `2 j_1, …, 2 j_{m + 1}` along `SpinPathFrom d₀ m d`. -/
def spinSeqFrom {d₀ m d : ℕ} : SpinPathFrom d₀ m d → Fin (m + 1) → ℕ
  | .base => fun _ ↦ d₀
  | .up (d := d') p => Fin.snoc (spinSeqFrom p) (d' + 1)
  | .down (d := d') p => Fin.snoc (spinSeqFrom p) d'

theorem spinSeqFrom_base (d₀ : ℕ) :
    spinSeqFrom (SpinPathFrom.base (d₀ := d₀)) = fun _ ↦ d₀ := by rfl

@[simp] theorem spinSeqFrom_up {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    spinSeqFrom (SpinPathFrom.up p) = Fin.snoc (spinSeqFrom p) (d + 1) := by rfl

@[simp] theorem spinSeqFrom_down {d₀ m d : ℕ} (p : SpinPathFrom d₀ m (d + 1)) :
    spinSeqFrom (SpinPathFrom.down p) = Fin.snoc (spinSeqFrom p) d := by rfl

@[simp] theorem spinSeqFrom_zero {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    spinSeqFrom p 0 = d₀ := by
  induction p with
  | base => rfl
  | @up m' _ _ ih =>
    rw [spinSeqFrom_up, show (0 : Fin (m' + 2)) = Fin.castSucc (0 : Fin (m' + 1)) from rfl,
      Fin.snoc_castSucc, ih]
  | @down m' _ _ ih =>
    rw [spinSeqFrom_down, show (0 : Fin (m' + 2)) = Fin.castSucc (0 : Fin (m' + 1)) from rfl,
      Fin.snoc_castSucc, ih]

@[simp] theorem spinSeqFrom_last {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    spinSeqFrom p (Fin.last m) = d := by cases p <;> simp

/-- Consecutive doubled spins along `spinSeqFrom p` differ by `1`. -/
theorem spinSeqFrom_step {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    ∀ a : Fin m, spinSeqFrom p a.succ = spinSeqFrom p a.castSucc + 1 ∨
      spinSeqFrom p a.castSucc = spinSeqFrom p a.succ + 1 := by
  induction p with
  | base => intro a; exact Fin.elim0 a
  | @up _ _ _ ih =>
    intro a; induction a using Fin.lastCases with
    | last =>
      left; rw [spinSeqFrom_up, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, spinSeqFrom_last]
    | cast i =>
      rw [spinSeqFrom_up, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ih i
  | @down _ _ _ ih =>
    intro a; induction a using Fin.lastCases with
    | last =>
      right
      rw [spinSeqFrom_down, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, spinSeqFrom_last]
    | cast i =>
      rw [spinSeqFrom_down, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ih i

/-- Injectivity of `spinSeqFrom` on `PackedSpinPathFrom m`. -/
theorem packed_spinSeqFrom_injective (m : ℕ) :
    Function.Injective (fun s : PackedSpinPathFrom m ↦ spinSeqFrom s.2.2) := by
  induction m with
  | zero =>
    rintro ⟨d₀₁, _, p₁⟩ ⟨d₀₂, _, p₂⟩ h
    have hd₀ : d₀₁ = d₀₂ := by simpa only [spinSeqFrom_zero] using congr_fun h 0
    subst hd₀; cases p₁; cases p₂; rfl
  | succ m ih =>
    rintro ⟨d₀₁, d₁, p₁⟩ ⟨d₀₂, d₂, p₂⟩ h
    have hlast : d₁ = d₂ := by
      simpa only [spinSeqFrom_last] using congr_fun h (Fin.last (m + 1))
    cases p₁ <;> cases p₂
    · have hq := @ih ⟨d₀₁, _, _⟩ ⟨d₀₂, _, _⟩
        (by simpa only [spinSeqFrom_up, Fin.init_snoc] using congrArg Fin.init h)
      cases hq; rfl
    · have hq := @ih ⟨d₀₁, _, _⟩ ⟨d₀₂, _, _⟩
        (by simpa only [spinSeqFrom_up, spinSeqFrom_down, Fin.init_snoc] using congrArg Fin.init h)
      cases hq; omega
    · have hq := @ih ⟨d₀₁, _, _⟩ ⟨d₀₂, _, _⟩
        (by simpa only [spinSeqFrom_down, spinSeqFrom_up, Fin.init_snoc] using congrArg Fin.init h)
      cases hq; omega
    · have hq := @ih ⟨d₀₁, _, _⟩ ⟨d₀₂, _, _⟩
        (by simpa only [spinSeqFrom_down, Fin.init_snoc] using congrArg Fin.init h)
      cases hq; rfl

/-- Injectivity of `spinSeqFrom` on `SpinPathFrom d₀ m d`. -/
theorem spinSeqFrom_injective (d₀ m d : ℕ) :
    Function.Injective (spinSeqFrom (d₀ := d₀) (m := m) (d := d)) := by
  intro p q h
  have hpack := packed_spinSeqFrom_injective m (a₁ := ⟨d₀, d, p⟩) (a₂ := ⟨d₀, d, q⟩) h
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hpack).2
  exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2

instance instDecidableEqPackedSpinPathFrom (m : ℕ) : DecidableEq (PackedSpinPathFrom m) :=
  (packed_spinSeqFrom_injective m).decidableEq
instance instDecidableEqSpinPathFrom (d₀ m d : ℕ) : DecidableEq (SpinPathFrom d₀ m d) :=
  (spinSeqFrom_injective d₀ m d).decidableEq

/-- Admissibility condition for doubled-spin coupling sequences from `d₀` to `d` in `m` steps. -/
def IsValidSpinSeqFrom (d₀ m d : ℕ) (j : Fin (m + 1) → ℕ) : Prop :=
  j 0 = d₀ ∧ j (Fin.last m) = d ∧
    ∀ a : Fin m, j a.succ = j a.castSucc + 1 ∨ j a.castSucc = j a.succ + 1

theorem isValidSpinSeqFrom_def (d₀ m d : ℕ) (j : Fin (m + 1) → ℕ) :
    IsValidSpinSeqFrom d₀ m d j = (j 0 = d₀ ∧ j (Fin.last m) = d ∧
      ∀ a : Fin m, j a.succ = j a.castSucc + 1 ∨ j a.castSucc = j a.succ + 1) := by rfl
@[simp, grind =] theorem isValidSpinSeqFrom_iff {d₀ m d : ℕ} {j : Fin (m + 1) → ℕ} :
    IsValidSpinSeqFrom d₀ m d j ↔ j 0 = d₀ ∧ j (Fin.last m) = d ∧
      ∀ a : Fin m, j a.succ = j a.castSucc + 1 ∨ j a.castSucc = j a.succ + 1 := Iff.rfl
theorem isValidSpinSeqFrom_spinSeqFrom {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    IsValidSpinSeqFrom d₀ m d (spinSeqFrom p) :=
  ⟨spinSeqFrom_zero p, spinSeqFrom_last p, spinSeqFrom_step p⟩

private def spinPathFromOfValidSeq (d₀ : ℕ) :
    ∀ (m d : ℕ) (j : Fin (m + 1) → ℕ), IsValidSpinSeqFrom d₀ m d j → SpinPathFrom d₀ m d
  | 0, _, _, hj => (hj.2.1.symm.trans hj.1) ▸ SpinPathFrom.base
  | m + 1, d, j, hj =>
    let hj' : IsValidSpinSeqFrom d₀ m (j (Fin.castSucc (Fin.last m))) (Fin.init j) :=
      ⟨hj.1, rfl, fun a ↦ by simpa only [Fin.init_def, Fin.succ_castSucc] using hj.2.2 a.castSucc⟩
    let p' := spinPathFromOfValidSeq d₀ m (j (Fin.castSucc (Fin.last m))) (Fin.init j) hj'
    if hup : d = j (Fin.castSucc (Fin.last m)) + 1 then hup ▸ SpinPathFrom.up p'
    else
      have hdown : j (Fin.castSucc (Fin.last m)) = d + 1 := by
        rcases hj.2.2 (Fin.last m) with h1 | h2
        · exfalso; rw [Fin.succ_last, hj.2.1] at h1; exact hup h1
        · rwa [Fin.succ_last, hj.2.1] at h2
      SpinPathFrom.down (hdown ▸ p')

private lemma spinSeqFrom_spinPathFromOfValidSeq (d₀ m : ℕ) :
    ∀ (d : ℕ) (j : Fin (m + 1) → ℕ) (hj : IsValidSpinSeqFrom d₀ m d j),
      spinSeqFrom (spinPathFromOfValidSeq d₀ m d j hj) = j := by
  induction m with
  | zero =>
    intro d j hj; have hd : d = d₀ := hj.2.1.symm.trans hj.1; subst hd
    change spinSeqFrom SpinPathFrom.base = j
    funext i; rw [Fin.eq_zero i]; exact hj.1.symm
  | succ m ih =>
    intro d j hj; dsimp only [spinPathFromOfValidSeq]
    let hj' : IsValidSpinSeqFrom d₀ m (j (Fin.castSucc (Fin.last m))) (Fin.init j) :=
      ⟨hj.1, rfl, fun a ↦ by simpa only [Fin.init_def, Fin.succ_castSucc] using hj.2.2 a.castSucc⟩
    split_ifs with hup
    · have hcast : ∀ {d' d₁ : ℕ} (q : SpinPathFrom d₀ m d') (heq : d₁ = d' + 1),
          spinSeqFrom (heq ▸ SpinPathFrom.up q) = Fin.snoc (spinSeqFrom q) d₁ := by
        rintro _ _ _ rfl; rfl
      rw [hcast _ hup, ih _ (Fin.init j) hj', ← hj.2.1]; exact Fin.snoc_init_self j
    · have hdown : j (Fin.castSucc (Fin.last m)) = d + 1 := by
        rcases hj.2.2 (Fin.last m) with h1 | h2
        · exfalso; rw [Fin.succ_last, hj.2.1] at h1; exact hup h1
        · rwa [Fin.succ_last, hj.2.1] at h2
      have hcast : ∀ {d' : ℕ} (q : SpinPathFrom d₀ m d') (heq : d' = d + 1),
          spinSeqFrom (SpinPathFrom.down (heq ▸ q)) = Fin.snoc (spinSeqFrom q) d := by
        rintro _ _ rfl; rfl
      rw [hcast _ hdown, ih _ (Fin.init j) hj', ← hj.2.1]; exact Fin.snoc_init_self j

/-- Bijection between `SpinPathFrom d₀ m d` and valid doubled-spin sequences on `Fin (m + 1)`. -/
def spinSeqFromEquiv (d₀ m d : ℕ) :
    SpinPathFrom d₀ m d ≃ {j : Fin (m + 1) → ℕ // IsValidSpinSeqFrom d₀ m d j} where
  toFun p := ⟨spinSeqFrom p, isValidSpinSeqFrom_spinSeqFrom p⟩
  invFun j := spinPathFromOfValidSeq d₀ m d j.1 j.2
  left_inv p :=
    spinSeqFrom_injective d₀ m d (spinSeqFrom_spinPathFromOfValidSeq d₀ m d (spinSeqFrom p) _)
  right_inv j := Subtype.ext (spinSeqFrom_spinPathFromOfValidSeq d₀ m d j.1 j.2)

@[simp] theorem coe_spinSeqFromEquiv_apply {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    (spinSeqFromEquiv d₀ m d p : Fin (m + 1) → ℕ) = spinSeqFrom p := by rfl

end GeneralizedSpinPaths

/-! ### 2. Step maps and right partial trace calculus -/

section StepMapAndPartialTrace

private def snocEquiv (d : ℕ) : (Fin d → Fin 2) × Fin 2 ≃ (Fin (d + 1) → Fin 2) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last d))
  left_inv p := by ext <;> simp
  right_inv z := Fin.snoc_init_self z

private lemma sum_fin_succ_pi {d : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (d + 1) → Fin 2) → M) :
    (∑ z : Fin (d + 1) → Fin 2, f z) =
      ∑ x : Fin d → Fin 2, ∑ u : Fin 2, f (Fin.snoc x u) := by
  rw [← Equiv.sum_comp (snocEquiv d), Fintype.sum_prod_type]; rfl

/-- Stepwise Clebsch–Gordan binor coupling matrix associated with a `SpinPathFrom d₀ m d`. -/
def stepMapFrom {d₀ m d : ℕ} :
    SpinPathFrom d₀ m d → Matrix (Fin d → Fin 2) (Fin (d₀ + m) → Fin 2) ℂ
  | .base => symProj d₀
  | .up (d := d') p => symProj (d' + 1) * appendId (stepMapFrom p)
  | .down (d := d') p => contractStep d' * appendId (stepMapFrom p)

@[simp] theorem stepMapFrom_base {d₀ : ℕ} :
    stepMapFrom (SpinPathFrom.base (d₀ := d₀)) = symProj d₀ := by rfl
@[simp] theorem stepMapFrom_up {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    stepMapFrom (SpinPathFrom.up p) = symProj (d + 1) * appendId (stepMapFrom p) := by rfl
@[simp] theorem stepMapFrom_down {d₀ m d : ℕ} (p : SpinPathFrom d₀ m (d + 1)) :
    stepMapFrom (SpinPathFrom.down p) = contractStep d * appendId (stepMapFrom p) := by rfl

/-- Output-side projection invariance `symProj d * stepMapFrom p = stepMapFrom p`. -/
@[simp] theorem symProj_mul_stepMapFrom {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    symProj d * stepMapFrom p = stepMapFrom p := by
  cases p with
  | base => exact symProj_mul_self d₀
  | up _ => rw [stepMapFrom_up, ← Matrix.mul_assoc, symProj_mul_self]
  | down _ => rw [stepMapFrom_down, ← Matrix.mul_assoc, symProj_mul_contractStep]

@[simp] theorem stepMapFrom_conjTranspose_mul_symProj {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    (stepMapFrom p)ᴴ * symProj d = (stepMapFrom p)ᴴ := by
  have h := congrArg Matrix.conjTranspose (symProj_mul_stepMapFrom p)
  rwa [Matrix.conjTranspose_mul, symProj_conjTranspose] at h

/-- Partial trace over the rightmost spin-`1/2` wire of a matrix on `(a + 1)` vs `(b + 1)`
qubits. -/
def rightPartialTraceMat {a b : ℕ}
    (M : Matrix (Fin (a + 1) → Fin 2) (Fin (b + 1) → Fin 2) ℂ) :
    Matrix (Fin a → Fin 2) (Fin b → Fin 2) ℂ :=
  Matrix.of fun x y ↦ ∑ u : Fin 2, M (Fin.snoc x u) (Fin.snoc y u)

theorem rightPartialTraceMat_def {a b : ℕ}
    (M : Matrix (Fin (a + 1) → Fin 2) (Fin (b + 1) → Fin 2) ℂ) :
    rightPartialTraceMat M =
      Matrix.of fun x y ↦ ∑ u : Fin 2, M (Fin.snoc x u) (Fin.snoc y u) := by rfl
@[simp, grind =] theorem rightPartialTraceMat_apply {a b : ℕ}
    (M : Matrix (Fin (a + 1) → Fin 2) (Fin (b + 1) → Fin 2) ℂ)
    (x : Fin a → Fin 2) (y : Fin b → Fin 2) :
    rightPartialTraceMat M x y = ∑ u : Fin 2, M (Fin.snoc x u) (Fin.snoc y u) := by rfl
@[simp] theorem rightPartialTraceMat_zero {a b : ℕ} :
    rightPartialTraceMat (0 : Matrix (Fin (a + 1) → Fin 2) (Fin (b + 1) → Fin 2) ℂ) = 0 := by
  ext x y; simp
theorem rightPartialTraceMat_add {a b : ℕ}
    (M N : Matrix (Fin (a + 1) → Fin 2) (Fin (b + 1) → Fin 2) ℂ) :
    rightPartialTraceMat (M + N) = rightPartialTraceMat M + rightPartialTraceMat N := by
  ext x y; simp [Finset.sum_add_distrib]
theorem rightPartialTraceMat_smul {a b : ℕ} (c : ℂ)
    (M : Matrix (Fin (a + 1) → Fin 2) (Fin (b + 1) → Fin 2) ℂ) :
    rightPartialTraceMat (c • M) = c • rightPartialTraceMat M := by
  ext x y; simp only [rightPartialTraceMat_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
theorem rightPartialTraceMat_conjTranspose {a b : ℕ}
    (M : Matrix (Fin (a + 1) → Fin 2) (Fin (b + 1) → Fin 2) ℂ) :
    rightPartialTraceMat Mᴴ = (rightPartialTraceMat M)ᴴ := by
  ext x y; simp [Matrix.conjTranspose_apply]

/-- Iterated partial trace over the rightmost `m` spin-`1/2` wires. -/
def iterRightPartialTrace {a b : ℕ} :
    ∀ m : ℕ, Matrix (Fin (a + m) → Fin 2) (Fin (b + m) → Fin 2) ℂ →
      Matrix (Fin a → Fin 2) (Fin b → Fin 2) ℂ
  | 0, M => M
  | m + 1, M => iterRightPartialTrace m (rightPartialTraceMat M)

@[simp] theorem iterRightPartialTrace_zero {a b : ℕ}
    (M : Matrix (Fin (a + 0) → Fin 2) (Fin (b + 0) → Fin 2) ℂ) :
    iterRightPartialTrace 0 M = M := by rfl
@[simp] theorem iterRightPartialTrace_succ {a b m : ℕ}
    (M : Matrix (Fin (a + (m + 1)) → Fin 2) (Fin (b + (m + 1)) → Fin 2) ℂ) :
    iterRightPartialTrace (m + 1) M = iterRightPartialTrace m (rightPartialTraceMat M) := by rfl

@[simp] theorem iterRightPartialTrace_zero_mat {a b : ℕ} (m : ℕ) :
    iterRightPartialTrace m (0 : Matrix (Fin (a + m) → Fin 2) (Fin (b + m) → Fin 2) ℂ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterRightPartialTrace_succ, rightPartialTraceMat_zero, ih]

theorem iterRightPartialTrace_smul {a b : ℕ} (m : ℕ) (c : ℂ)
    (M : Matrix (Fin (a + m) → Fin 2) (Fin (b + m) → Fin 2) ℂ) :
    iterRightPartialTrace m (c • M) = c • iterRightPartialTrace m M := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterRightPartialTrace_succ, rightPartialTraceMat_smul, ih, iterRightPartialTrace_succ]

theorem rightPartialTraceMat_appendId_mul_appendId {a b c d : ℕ}
    (A : Matrix (Fin a → Fin 2) (Fin c → Fin 2) ℂ)
    (X : Matrix (Fin (c + 1) → Fin 2) (Fin (d + 1) → Fin 2) ℂ)
    (B : Matrix (Fin d → Fin 2) (Fin b → Fin 2) ℂ) :
    rightPartialTraceMat (appendId A * X * appendId B) = A * rightPartialTraceMat X * B := by
  ext x y; simp only [rightPartialTraceMat_apply, Matrix.mul_apply]
  have hterm (u : Fin 2) :
      (∑ z : Fin (d + 1) → Fin 2,
        (∑ w : Fin (c + 1) → Fin 2, appendId A (Fin.snoc x u) w * X w z) *
          appendId B z (Fin.snoc y u)) =
      ∑ z₀ : Fin d → Fin 2,
        (∑ w₀ : Fin c → Fin 2, A x w₀ * X (Fin.snoc w₀ u) (Fin.snoc z₀ u)) * B z₀ y := by
    rw [sum_fin_succ_pi]
    simp only [appendId_snoc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_; congr 1; rw [sum_fin_succ_pi]
    exact Finset.sum_congr rfl fun w₀ _ ↦ by simp
  simp_rw [hterm]
  calc (∑ u : Fin 2, ∑ z₀ : Fin d → Fin 2,
          (∑ w₀ : Fin c → Fin 2, A x w₀ * X (Fin.snoc w₀ u) (Fin.snoc z₀ u)) * B z₀ y)
      = ∑ z₀ : Fin d → Fin 2,
          (∑ u : Fin 2, ∑ w₀ : Fin c → Fin 2,
            A x w₀ * X (Fin.snoc w₀ u) (Fin.snoc z₀ u)) * B z₀ y := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z₀ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ z₀ : Fin d → Fin 2,
          (∑ w₀ : Fin c → Fin 2, A x w₀ * ∑ u : Fin 2, X (Fin.snoc w₀ u) (Fin.snoc z₀ u)) *
            B z₀ y := by
        refine Finset.sum_congr rfl fun z₀ _ ↦ ?_; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w₀ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Pulling `appendId` factors out of `rightPartialTraceMat`. -/
theorem rightPartialTraceMat_conjTranspose_appendId_mul_appendId {a b c d : ℕ}
    (A : Matrix (Fin c → Fin 2) (Fin a → Fin 2) ℂ)
    (X : Matrix (Fin (c + 1) → Fin 2) (Fin (d + 1) → Fin 2) ℂ)
    (B : Matrix (Fin d → Fin 2) (Fin b → Fin 2) ℂ) :
    rightPartialTraceMat ((appendId A)ᴴ * X * appendId B) =
      Aᴴ * rightPartialTraceMat X * B := by
  rw [appendId_conjTranspose, rightPartialTraceMat_appendId_mul_appendId]

theorem rightPartialTraceMat_appendId {a b : ℕ} (M : Matrix (Fin a → Fin 2) (Fin b → Fin 2) ℂ) :
    rightPartialTraceMat (appendId M) = (2 : ℂ) • M := by
  ext x y; simp [two_mul]

/-- Right partial trace of `symProj (d + 1)` equals `((d + 2) / (d + 1)) • symProj d`. -/
theorem rightPartialTraceMat_symProj (d : ℕ) :
    rightPartialTraceMat (symProj (d + 1)) = ((d + 2 : ℂ) / (d + 1)) • symProj d :=
  rightPartialTrace_symProj d

/-- Right partial trace of `(contractStep d)ᴴ * contractStep d` recovers `symProj (d + 1)`. -/
theorem rightPartialTraceMat_contractStep_conjTranspose_mul_contractStep (d : ℕ) :
    rightPartialTraceMat ((contractStep d)ᴴ * contractStep d) = symProj (d + 1) := by
  have h := congrArg rightPartialTraceMat (appendId_symProj_eq_add d)
  rw [rightPartialTraceMat_appendId, rightPartialTraceMat_add, rightPartialTraceMat_smul,
    rightPartialTraceMat_symProj] at h
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
  have hden : (d : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
  have hdiff : (((d : ℂ) + 1) / ((d : ℂ) + 2)) •
        rightPartialTraceMat ((contractStep d)ᴴ * contractStep d) =
      (((d : ℂ) + 1) / ((d : ℂ) + 2)) • symProj (d + 1) := by
    have h1 : (((d : ℂ) + 1) / ((d : ℂ) + 2)) •
          rightPartialTraceMat ((contractStep d)ᴴ * contractStep d) =
        (2 : ℂ) • symProj (d + 1) -
          ((((d + 1 : ℕ) : ℂ) + 2) / (((d + 1 : ℕ) : ℂ) + 1)) • symProj (d + 1) := by
      rw [h]; abel
    have hsc : (2 : ℂ) - (((d + 1 : ℕ) : ℂ) + 2) / (((d + 1 : ℕ) : ℂ) + 1) =
        ((d : ℂ) + 1) / ((d : ℂ) + 2) := by
      push_cast; field_simp [hd2, hden]; ring
    rw [h1, ← sub_smul, hsc]
  have hc : (((d : ℂ) + 2) / ((d : ℂ) + 1)) * (((d : ℂ) + 1) / ((d : ℂ) + 2)) = 1 := by
    field_simp [hd1, hd2]
  have hmul := congrArg (fun M ↦ (((d : ℂ) + 2) / ((d : ℂ) + 1)) • M) hdiff
  simpa only [smul_smul, hc, one_smul] using hmul

/-- Right partial trace of `contractStep (d + 1)` vanishes by antisymmetry of `leviCivita` against
symmetry of `symProj (d + 2)`. -/
theorem rightPartialTraceMat_contractStep (d : ℕ) :
    rightPartialTraceMat (contractStep (d + 1)) = 0 := by
  ext x y
  simp only [rightPartialTraceMat_apply, contractStep_apply, Fin.init_snoc, Fin.snoc_last,
    Matrix.zero_apply]
  set τ : Equiv.Perm (Fin (d + 2)) := Equiv.swap (Fin.castSucc (Fin.last d)) (Fin.last (d + 1))
  have hswap (u v : Fin 2) :
      symProj (d + 2) (Fin.snoc (Fin.snoc x v) u) y =
        symProj (d + 2) (Fin.snoc (Fin.snoc x u) v) y := by
    have hmat := congr_fun₂ (wirePerm_mul_symProj τ) (Fin.snoc (Fin.snoc x v) u) y
    rw [Matrix.mul_apply] at hmat
    have heq (w : Fin (d + 2) → Fin 2) :
        (Fin.snoc (Fin.snoc x v) u ∘ ⇑τ = w) ↔ w = Fin.snoc (Fin.snoc x v) u ∘ ⇑τ := eq_comm
    simp only [wirePerm_apply, heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hmat
    have hcomp : Fin.snoc (Fin.snoc x v) u ∘ ⇑τ = Fin.snoc (Fin.snoc x u) v := by
      funext k; induction k using Fin.lastCases with
      | last =>
        simp [τ, Function.comp_apply, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [τ, Function.comp_apply, Equiv.swap_apply_left, Fin.snoc_last]
        | cast i =>
          have hne1 : Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.last d) :=
            (Fin.castSucc_injective (d + 1)).ne (Fin.castSucc_ne_last i)
          have hne2 : Fin.castSucc (Fin.castSucc i) ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
          simp [τ, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.snoc_castSucc]
    rw [← hcomp]; exact hmat.symm
  have hsum : (∑ v : Fin 2, ∑ u : Fin 2,
        symProj (d + 2) (Fin.snoc (Fin.snoc x v) u) y * leviCivita u v) =
      -(∑ v : Fin 2, ∑ u : Fin 2,
        symProj (d + 2) (Fin.snoc (Fin.snoc x v) u) y * leviCivita u v) := by
    calc (∑ v : Fin 2, ∑ u : Fin 2,
            symProj (d + 2) (Fin.snoc (Fin.snoc x v) u) y * leviCivita u v)
        = ∑ u : Fin 2, ∑ v : Fin 2,
            symProj (d + 2) (Fin.snoc (Fin.snoc x u) v) y * (-leviCivita v u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          have hanti : leviCivita u v = -leviCivita v u := by
            simpa [Matrix.transpose_apply] using congr_fun₂ leviCivita_transpose v u
          rw [hswap u v, hanti]
      _ = -(∑ v : Fin 2, ∑ u : Fin 2,
            symProj (d + 2) (Fin.snoc (Fin.snoc x v) u) y * leviCivita u v) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hzero : ∀ z : ℂ, z = -z → z = 0 := fun z hz ↦ by linear_combination (1 / 2 : ℂ) * hz
  exact hzero _ hsum

/-- Right partial trace of `(contractStep (d + 1))ᴴ` vanishes. -/
theorem rightPartialTraceMat_contractStep_conjTranspose (d : ℕ) :
    rightPartialTraceMat ((contractStep (d + 1))ᴴ) = 0 := by
  rw [rightPartialTraceMat_conjTranspose, rightPartialTraceMat_contractStep,
    Matrix.conjTranspose_zero]

end StepMapAndPartialTrace

/-! ### 3. Loop-state operators and generalized theta networks -/

section LoopStateAndTheta

/-- Product of upward Clebsch–Gordan loop factors along a `SpinPathFrom d₀ m d`. -/
def thetaProdFrom {d₀ m d : ℕ} : SpinPathFrom d₀ m d → ℝ
  | .base => 1
  | .up (d := d') p => thetaProdFrom p * (((d' : ℝ) + 2) / ((d' : ℝ) + 1))
  | .down p => thetaProdFrom p

@[simp] theorem thetaProdFrom_base {d₀ : ℕ} :
    thetaProdFrom (SpinPathFrom.base (d₀ := d₀)) = 1 := by rfl
@[simp] theorem thetaProdFrom_up {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    thetaProdFrom (SpinPathFrom.up p) = thetaProdFrom p * (((d : ℝ) + 2) / ((d : ℝ) + 1)) := by rfl
@[simp] theorem thetaProdFrom_down {d₀ m d : ℕ} (p : SpinPathFrom d₀ m (d + 1)) :
    thetaProdFrom (SpinPathFrom.down p) = thetaProdFrom p := by rfl

theorem thetaProdFrom_pos {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) : 0 < thetaProdFrom p := by
  induction p with
  | base => norm_num | up _ ih => exact mul_pos ih (by positivity) | down _ ih => exact ih

theorem thetaProdFrom_ne_zero {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) : (thetaProdFrom p : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (thetaProdFrom_pos p).ne'

/-- Explicit step-by-step product formula for `thetaProdFrom p` in terms of `spinSeqFrom p`. -/
theorem thetaProdFrom_eq_prod {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    thetaProdFrom p = ∏ a : Fin m,
      ((if spinSeqFrom p a.succ = spinSeqFrom p a.castSucc + 1 then
          ((spinSeqFrom p a.castSucc : ℝ) + 2) / ((spinSeqFrom p a.castSucc : ℝ) + 1)
        else 0) +
       (if spinSeqFrom p a.castSucc = spinSeqFrom p a.succ + 1 then (1 : ℝ) else 0)) := by
  let stepF {k : ℕ} (j : Fin (k + 1) → ℕ) (a : Fin k) : ℝ :=
    (if j a.succ = j a.castSucc + 1 then ((j a.castSucc : ℝ) + 2) / ((j a.castSucc : ℝ) + 1)
      else 0) + (if j a.castSucc = j a.succ + 1 then (1 : ℝ) else 0)
  have hsnoc {k : ℕ} (j : Fin (k + 1) → ℕ) (x : ℕ) (i : Fin k) :
      stepF (Fin.snoc j x) i.castSucc = stepF j i := by
    dsimp only [stepF]; rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  change thetaProdFrom p = ∏ a : Fin m, stepF (spinSeqFrom p) a
  induction p with
  | base => simp
  | @up _ d' q ih =>
    rw [thetaProdFrom_up, spinSeqFrom_up, Fin.prod_univ_castSucc]; simp_rw [hsnoc]; rw [← ih]
    congr 1; have hno : ¬ d' = d' + 1 + 1 := by omega
    simp [stepF, Fin.succ_last, spinSeqFrom_last, hno]
  | @down _ d' q ih =>
    rw [thetaProdFrom_down, spinSeqFrom_down, Fin.prod_univ_castSucc]; simp_rw [hsnoc]; rw [← ih]
    have hno : ¬ d' = d' + 1 + 1 := by omega
    simp [stepF, Fin.succ_last, spinSeqFrom_last, hno]

/-- Open-ended loop-state contraction operator between generalized spin paths. -/
def thetaLoopOp {d₀₁ d₀₂ m d₁ d₂ : ℕ} (p : SpinPathFrom d₀₁ m d₁) (q : SpinPathFrom d₀₂ m d₂) :
    Matrix (Fin d₀₁ → Fin 2) (Fin d₀₂ → Fin 2) ℂ :=
  if h : d₁ = d₂ then iterRightPartialTrace m ((stepMapFrom p)ᴴ * (h ▸ stepMapFrom q)) else 0

theorem thetaLoopOp_def {d₀₁ d₀₂ m d₁ d₂ : ℕ} (p : SpinPathFrom d₀₁ m d₁)
    (q : SpinPathFrom d₀₂ m d₂) :
    thetaLoopOp p q =
      if h : d₁ = d₂ then iterRightPartialTrace m ((stepMapFrom p)ᴴ * (h ▸ stepMapFrom q))
      else 0 := by rfl

@[simp] theorem thetaLoopOp_same_end {d₀₁ d₀₂ m d : ℕ}
    (p : SpinPathFrom d₀₁ m d) (q : SpinPathFrom d₀₂ m d) :
    thetaLoopOp p q = iterRightPartialTrace m ((stepMapFrom p)ᴴ * stepMapFrom q) := by
  simp [thetaLoopOp_def]

private lemma thetaLoopOp_up_up {d₀₁ d₀₂ m d' : ℕ}
    (p' : SpinPathFrom d₀₁ m d') (q' : SpinPathFrom d₀₂ m d') :
    thetaLoopOp p'.up q'.up = (((d' : ℂ) + 2) / ((d' : ℂ) + 1)) • thetaLoopOp p' q' := by
  rw [thetaLoopOp_same_end, iterRightPartialTrace_succ, stepMapFrom_up, stepMapFrom_up,
    Matrix.conjTranspose_mul, symProj_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (symProj (d' + 1)), symProj_mul_self, ← Matrix.mul_assoc,
    rightPartialTraceMat_conjTranspose_appendId_mul_appendId, rightPartialTraceMat_symProj,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (stepMapFrom p')ᴴ,
    symProj_mul_stepMapFrom, iterRightPartialTrace_smul, ← thetaLoopOp_same_end]

private lemma thetaLoopOp_down_down {d₀₁ d₀₂ m d : ℕ}
    (p' : SpinPathFrom d₀₁ m (d + 1)) (q' : SpinPathFrom d₀₂ m (d + 1)) :
    thetaLoopOp p'.down q'.down = thetaLoopOp p' q' := by
  rw [thetaLoopOp_same_end, iterRightPartialTrace_succ, stepMapFrom_down, stepMapFrom_down,
    Matrix.conjTranspose_mul, Matrix.mul_assoc (appendId (stepMapFrom p'))ᴴ,
    ← Matrix.mul_assoc (contractStep d)ᴴ, ← Matrix.mul_assoc (appendId (stepMapFrom p'))ᴴ,
    rightPartialTraceMat_conjTranspose_appendId_mul_appendId,
    rightPartialTraceMat_contractStep_conjTranspose_mul_contractStep, Matrix.mul_assoc,
    symProj_mul_stepMapFrom, ← thetaLoopOp_same_end]

private lemma thetaLoopOp_self {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    thetaLoopOp p p = (thetaProdFrom p : ℂ) • symProj d₀ := by
  induction p with
  | base =>
    rw [thetaLoopOp_same_end, iterRightPartialTrace_zero, stepMapFrom_base,
      symProj_conjTranspose, symProj_mul_self, thetaProdFrom_base, Complex.ofReal_one, one_smul]
  | @up _ d' p' ih =>
    rw [thetaLoopOp_up_up, ih, smul_smul, thetaProdFrom_up, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_add]
    simp [mul_comm]
  | down p' ih => rw [thetaLoopOp_down_down, ih, thetaProdFrom_down]

private lemma thetaLoopOp_eq_zero_of_ne_packed {d₀₁ d₀₂ m d₁ d₂ : ℕ}
    (p : SpinPathFrom d₀₁ m d₁) (q : SpinPathFrom d₀₂ m d₂)
    (hne : (⟨d₀₁, d₁, p⟩ : PackedSpinPathFrom m) ≠ ⟨d₀₂, d₂, q⟩) :
    thetaLoopOp p q = 0 := by
  induction m generalizing d₀₁ d₀₂ d₁ d₂ with
  | zero =>
    cases p; cases q; by_cases hd : d₀₁ = d₀₂
    · subst hd; exact absurd rfl hne
    · simp [thetaLoopOp_def, hd]
  | succ m ih =>
    by_cases hd : d₁ = d₂
    · subst hd; cases p with
      | @up _ d' p' => cases q with
        | up q' =>
          have hpq : (⟨d₀₁, d', p'⟩ : PackedSpinPathFrom m) ≠ ⟨d₀₂, d', q'⟩ :=
            fun h ↦ by cases h; exact hne rfl
          rw [thetaLoopOp_up_up, ih p' q' hpq, smul_zero]
        | down q' =>
          rw [thetaLoopOp_same_end, iterRightPartialTrace_succ, stepMapFrom_up, stepMapFrom_down,
            Matrix.conjTranspose_mul, symProj_conjTranspose, Matrix.mul_assoc,
            ← Matrix.mul_assoc (symProj (d' + 1)), symProj_mul_contractStep, ← Matrix.mul_assoc,
            rightPartialTraceMat_conjTranspose_appendId_mul_appendId,
            rightPartialTraceMat_contractStep, Matrix.mul_zero, Matrix.zero_mul,
            iterRightPartialTrace_zero_mat]
      | down p' => cases q with
        | @up _ d'' q' =>
          have hadj : (contractStep (d'' + 1))ᴴ * symProj (d'' + 1) =
              (contractStep (d'' + 1))ᴴ := by
            have h := congrArg Matrix.conjTranspose (symProj_mul_contractStep (d'' + 1))
            rwa [Matrix.conjTranspose_mul, symProj_conjTranspose] at h
          rw [thetaLoopOp_same_end, iterRightPartialTrace_succ, stepMapFrom_down, stepMapFrom_up,
            Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (contractStep (d'' + 1))ᴴ, hadj, ← Matrix.mul_assoc,
            rightPartialTraceMat_conjTranspose_appendId_mul_appendId,
            rightPartialTraceMat_contractStep_conjTranspose, Matrix.mul_zero, Matrix.zero_mul,
            iterRightPartialTrace_zero_mat]
        | down q' =>
          have hpq : (⟨d₀₁, d₁ + 1, p'⟩ : PackedSpinPathFrom m) ≠ ⟨d₀₂, d₁ + 1, q'⟩ :=
            fun h ↦ by cases h; exact hne rfl
          rw [thetaLoopOp_down_down, ih p' q' hpq]
    · simp [thetaLoopOp_def, hd]

/-- Loop-state evaluation and orthogonality when both paths share initial spin `d₀` and final
spin `d`. -/
theorem thetaLoopOp_same {d₀ m d : ℕ} (p q : SpinPathFrom d₀ m d) :
    thetaLoopOp p q = if p = q then (thetaProdFrom p : ℂ) • symProj d₀ else 0 := by
  by_cases hpq : p = q
  · subst hpq; rw [thetaLoopOp_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hpack : (⟨d₀, d, p⟩ : PackedSpinPathFrom m) ≠ ⟨d₀, d, q⟩ := fun h ↦ by
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact hpq (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
    rw [thetaLoopOp_eq_zero_of_ne_packed p q hpack, ite_eq_right_iff.mpr fun h ↦ absurd h hpq]

/-- Vanishing of `thetaLoopOp p q` whenever the initial spins differ (`d₀₁ ≠ d₀₂`). -/
theorem thetaLoopOp_eq_zero_of_ne_init {d₀₁ d₀₂ m d₁ d₂ : ℕ} (hd₀ : d₀₁ ≠ d₀₂)
    (p : SpinPathFrom d₀₁ m d₁) (q : SpinPathFrom d₀₂ m d₂) :
    thetaLoopOp p q = 0 :=
  thetaLoopOp_eq_zero_of_ne_packed p q fun h ↦ hd₀ (congrArg Sigma.fst h)

/-- Vanishing of `thetaLoopOp p q` whenever the final spins differ (`d₁ ≠ d₂`). -/
theorem thetaLoopOp_eq_zero_of_ne_end {d₀₁ d₀₂ m d₁ d₂ : ℕ} (hd : d₁ ≠ d₂)
    (p : SpinPathFrom d₀₁ m d₁) (q : SpinPathFrom d₀₂ m d₂) :
    thetaLoopOp p q = 0 := by simp [thetaLoopOp_def, hd]

/-- Positive real evaluation of the diagonal generalized theta network for `SpinPathFrom d₀ m d`.
-/
def thetaValFrom {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) : ℝ :=
  thetaProdFrom p * ((d₀ : ℝ) + 1)

theorem thetaValFrom_def {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    thetaValFrom p = thetaProdFrom p * ((d₀ : ℝ) + 1) := by rfl
@[simp] theorem thetaValFrom_base {d₀ : ℕ} :
    thetaValFrom (SpinPathFrom.base (d₀ := d₀)) = (d₀ : ℝ) + 1 := by simp [thetaValFrom_def]
@[simp] theorem thetaValFrom_up {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    thetaValFrom (SpinPathFrom.up p) = thetaValFrom p * (((d : ℝ) + 2) / ((d : ℝ) + 1)) := by
  simp only [thetaValFrom_def, thetaProdFrom_up]; ring
@[simp] theorem thetaValFrom_down {d₀ m d : ℕ} (p : SpinPathFrom d₀ m (d + 1)) :
    thetaValFrom (SpinPathFrom.down p) = thetaValFrom p := by simp [thetaValFrom_def]

theorem thetaValFrom_pos {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) : 0 < thetaValFrom p :=
  mul_pos (thetaProdFrom_pos p) (by positivity)
theorem thetaValFrom_ne_zero {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) : (thetaValFrom p : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (thetaValFrom_pos p).ne'

/-- Explicit product formula for the generalized theta-network value `thetaValFrom p`. -/
theorem thetaValFrom_eq_prod_mul {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    thetaValFrom p = (∏ a : Fin m,
      ((if spinSeqFrom p a.succ = spinSeqFrom p a.castSucc + 1 then
          ((spinSeqFrom p a.castSucc : ℝ) + 2) / ((spinSeqFrom p a.castSucc : ℝ) + 1)
        else 0) +
       (if spinSeqFrom p a.castSucc = spinSeqFrom p a.succ + 1 then (1 : ℝ) else 0))) *
      ((d₀ : ℝ) + 1) := by
  rw [thetaValFrom_def, thetaProdFrom_eq_prod]

/-- Closed theta-network scalar pairing two generalized coupling paths `p` and `q`. -/
def thetaNetworkFrom {d₀₁ d₀₂ m d₁ d₂ : ℕ} (p : SpinPathFrom d₀₁ m d₁)
    (q : SpinPathFrom d₀₂ m d₂) : ℂ :=
  if h₀ : d₀₁ = d₀₂ then (thetaLoopOp p (h₀ ▸ q)).trace else 0

theorem thetaNetworkFrom_def {d₀₁ d₀₂ m d₁ d₂ : ℕ} (p : SpinPathFrom d₀₁ m d₁)
    (q : SpinPathFrom d₀₂ m d₂) :
    thetaNetworkFrom p q =
      if h₀ : d₀₁ = d₀₂ then (thetaLoopOp p (h₀ ▸ q)).trace else 0 := by rfl

@[simp] theorem thetaNetworkFrom_same {d₀ m d₁ d₂ : ℕ} (p : SpinPathFrom d₀ m d₁)
    (q : SpinPathFrom d₀ m d₂) :
    thetaNetworkFrom p q = (thetaLoopOp p q).trace := by simp [thetaNetworkFrom_def]

theorem thetaNetworkFrom_self {d₀ m d : ℕ} (p : SpinPathFrom d₀ m d) :
    thetaNetworkFrom p p = (thetaValFrom p : ℂ) := by
  rw [thetaNetworkFrom_same, thetaLoopOp_self, Matrix.trace_smul, trace_symProj, smul_eq_mul,
    thetaValFrom_def, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one]

/-- Orthogonality and evaluation formula for generalized two-path theta networks. -/
theorem thetaNetworkFrom_eq_ite {d₀₁ d₀₂ m d₁ d₂ : ℕ} (p : SpinPathFrom d₀₁ m d₁)
    (q : SpinPathFrom d₀₂ m d₂) :
    thetaNetworkFrom p q =
      if (⟨d₀₁, d₁, p⟩ : PackedSpinPathFrom m) = ⟨d₀₂, d₂, q⟩ then (thetaValFrom p : ℂ) else 0 := by
  by_cases hd₀ : d₀₁ = d₀₂
  · subst hd₀
    by_cases hd : d₁ = d₂
    · subst hd
      by_cases hpq : p = q
      · subst hpq; rw [thetaNetworkFrom_self]; simp
      · have hpack : (⟨d₀₁, d₁, p⟩ : PackedSpinPathFrom m) ≠ ⟨d₀₁, d₁, q⟩ := fun h ↦ by
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact hpq (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
        rw [thetaNetworkFrom_same, thetaLoopOp_eq_zero_of_ne_packed p q hpack, Matrix.trace_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpack]
    · have hpack : (⟨d₀₁, d₁, p⟩ : PackedSpinPathFrom m) ≠ ⟨d₀₁, d₂, q⟩ :=
        fun h ↦ hd (congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      rw [thetaNetworkFrom_same, thetaLoopOp_eq_zero_of_ne_end hd, Matrix.trace_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpack]
  · have hpack : (⟨d₀₁, d₁, p⟩ : PackedSpinPathFrom m) ≠ ⟨d₀₂, d₂, q⟩ :=
      fun h ↦ hd₀ (congrArg Sigma.fst h)
    simp [thetaNetworkFrom_def, hd₀, hpack]

end LoopStateAndTheta

/-! ### 4. Specialization bridge to `d₀ = 1` and higher-spin witness -/

section BridgeAndWitnesses

/-- Embed a spin-`1/2`-started `SpinPath m d` into `SpinPathFrom 1 m d`. -/
def toSpinPathFrom {m d : ℕ} : SpinPath m d → SpinPathFrom 1 m d
  | .base => .base | .up p => .up (toSpinPathFrom p) | .down p => .down (toSpinPathFrom p)

/-- Project a `SpinPathFrom 1 m d` back to `SpinPath m d`. -/
def ofSpinPathFrom {m d : ℕ} : SpinPathFrom 1 m d → SpinPath m d
  | .base => .base | .up p => .up (ofSpinPathFrom p) | .down p => .down (ofSpinPathFrom p)

private lemma ofSpinPathFrom_toSpinPathFrom {m d : ℕ} (p : SpinPath m d) :
    ofSpinPathFrom (toSpinPathFrom p) = p := by
  induction p <;> simp [toSpinPathFrom, ofSpinPathFrom, *]

private lemma toSpinPathFrom_ofSpinPathFrom {m d : ℕ} (p : SpinPathFrom 1 m d) :
    toSpinPathFrom (ofSpinPathFrom p) = p := by
  induction p <;> simp [toSpinPathFrom, ofSpinPathFrom, *]

/-- Canonical equivalence identifying `SpinPath m d` with `SpinPathFrom 1 m d`. -/
def spinPathEquivSpinPathFrom (m d : ℕ) : SpinPath m d ≃ SpinPathFrom 1 m d where
  toFun := toSpinPathFrom; invFun := ofSpinPathFrom
  left_inv := ofSpinPathFrom_toSpinPathFrom; right_inv := toSpinPathFrom_ofSpinPathFrom

@[simp] theorem spinPathEquivSpinPathFrom_base :
    spinPathEquivSpinPathFrom 0 1 SpinPath.base = SpinPathFrom.base := by rfl
@[simp] theorem spinPathEquivSpinPathFrom_up {m d : ℕ} (p : SpinPath m d) :
    spinPathEquivSpinPathFrom (m + 1) (d + 1) (SpinPath.up p) =
      SpinPathFrom.up (spinPathEquivSpinPathFrom m d p) := by rfl
@[simp] theorem spinPathEquivSpinPathFrom_down {m d : ℕ} (p : SpinPath m (d + 1)) :
    spinPathEquivSpinPathFrom (m + 1) d (SpinPath.down p) =
      SpinPathFrom.down (spinPathEquivSpinPathFrom m (d + 1) p) := by rfl

@[simp] theorem spinSeqFrom_spinPathEquivSpinPathFrom {m d : ℕ} (p : SpinPath m d) :
    spinSeqFrom (spinPathEquivSpinPathFrom m d p) = spinSeq p := by
  induction p with
  | base => rw [spinPathEquivSpinPathFrom_base, spinSeqFrom_base, spinSeq_base]
  | up _ ih => rw [spinPathEquivSpinPathFrom_up, spinSeqFrom_up, spinSeq_up, ih]
  | down _ ih => rw [spinPathEquivSpinPathFrom_down, spinSeqFrom_down, spinSeq_down, ih]

/-- `thetaVal p` equals `thetaValFrom` evaluated on the `d₀ = 1` generalized path. -/
theorem thetaVal_eq_thetaValFrom {m d : ℕ} (p : SpinPath m d) :
    thetaVal p = thetaValFrom (spinPathEquivSpinPathFrom m d p) := by
  induction p with
  | base => norm_num [thetaVal_base]
  | up _ ih => simp [ih]
  | down _ ih => simp [ih]

/-- `thetaNetwork p q` equals `thetaNetworkFrom` evaluated on the `d₀ = 1` generalized paths. -/
theorem thetaNetwork_eq_thetaNetworkFrom {m d₁ d₂ : ℕ} (p : SpinPath m d₁) (q : SpinPath m d₂) :
    thetaNetwork p q =
      thetaNetworkFrom (spinPathEquivSpinPathFrom m d₁ p) (spinPathEquivSpinPathFrom m d₂ q) := by
  rw [thetaNetwork_eq_ite, thetaNetworkFrom_eq_ite]
  have hiff : (⟨d₁, p⟩ : PackedSpinPath m) = ⟨d₂, q⟩ ↔
      (⟨1, d₁, spinPathEquivSpinPathFrom m d₁ p⟩ : PackedSpinPathFrom m) =
        ⟨1, d₂, spinPathEquivSpinPathFrom m d₂ q⟩ := by
    by_cases hd : d₁ = d₂
    · subst hd; constructor <;> intro h
      · have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2; rw [h']
      · have h' := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
        rw [(spinPathEquivSpinPathFrom m d₁).injective h']
    · constructor <;> intro h
      · exact absurd (congrArg Sigma.fst h) hd
      · exact absurd (congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)) hd
  by_cases h1 : (⟨d₁, p⟩ : PackedSpinPath m) = ⟨d₂, q⟩
  · have h2 := hiff.mp h1; simp [h1, h2, thetaVal_eq_thetaValFrom]
  · have h2 : (⟨1, d₁, spinPathEquivSpinPathFrom m d₁ p⟩ : PackedSpinPathFrom m) ≠
        ⟨1, d₂, spinPathEquivSpinPathFrom m d₂ q⟩ := fun h ↦ h1 (hiff.mpr h)
    simp [h1, h2]

/-- Non-vacuity witness for initial spin `j₁ = 1` (`d₀ = 2`) with one upward step to `j₂ = 3/2`. -/
theorem thetaValFrom_spinOne_up :
    thetaValFrom (SpinPathFrom.up (SpinPathFrom.base (d₀ := 2))) = 4 := by norm_num

/-- Loop-state evaluation witness for initial spin `j₁ = 1` (`d₀ = 2`) and `j₂ = 3/2`. -/
theorem thetaLoopOp_spinOne_up :
    thetaLoopOp (SpinPathFrom.up (SpinPathFrom.base (d₀ := 2)))
      (SpinPathFrom.up (SpinPathFrom.base (d₀ := 2))) = ((4 : ℂ) / 3) • symProj 2 := by
  rw [thetaLoopOp_same, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num

/-- Off-diagonal orthogonality witness between distinct starting spins `j₁ = 0` (`d₀₁ = 0`) and
`k₁ = 1` (`d₀₂ = 2`) meeting at `j₂ = k₂ = 1/2` (`d = 1`). -/
theorem thetaNetworkFrom_spinZero_spinOne_eq_zero :
    thetaNetworkFrom (SpinPathFrom.up (SpinPathFrom.base (d₀ := 0)))
      (SpinPathFrom.down (SpinPathFrom.base (d₀ := 2))) = 0 := by
  rw [thetaNetworkFrom_eq_ite, ite_eq_right_iff.mpr]
  intro h; exact absurd (congrArg Sigma.fst h) (by decide)

end BridgeAndWitnesses

end Papers.arxiv_2210_02483
