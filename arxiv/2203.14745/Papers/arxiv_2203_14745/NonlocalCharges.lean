module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.LinearSystem
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Section 3.1: Infinite Towers of Non-Local Conservation Laws and Reductions

Formalization of Subsection 3.1 (`sec:nonlocal`) of `arXiv:2203.14745v2`:

* Brézin inductive non-local conservation towers `IsBrezinTower` and `IsBrezinStepTower`
  (`nlcl`, `j2`–`j3`, `nonl1`–`nonl31`), exact conservation laws for both linear sectors
  `(linAx, linAt)` and `(linTildeAx, linTildeAt)`, and explicit polynomial non-vacuity witnesses
  on constant flat connections.
* Six modified AKNS reductions (`mnls44`, `tmnls`, `xmnls`, `xtmnls`, `xtcmnls`, `xtrmnls`),
  reduction equivalences with nonlocal MNLS/MKdV equations, and joint non-vacuity on smooth
  non-constant plane waves.

## Main declarations

* `Papers.arxiv_2203_14745.IsBrezinTower`, `Papers.arxiv_2203_14745.brezinCurrentX`,
  `Papers.arxiv_2203_14745.brezinCurrentT`, `Papers.arxiv_2203_14745.brezinTower_conservation`:
  recursive Brézin current hierarchy and exact conservation laws.
* `Papers.arxiv_2203_14745.IsBrezinStepTower`,
  `Papers.arxiv_2203_14745.lin_sectors_brezin_conservation`,
  `Papers.arxiv_2203_14745.exists_brezinTowers_of_const_connection`: affine Brézin towers for
  both linear sectors and polynomial witnesses.
* `Papers.arxiv_2203_14745.IsMnlsReduction`,
  `Papers.arxiv_2203_14745.IsReverseTimeReduction`,
  `Papers.arxiv_2203_14745.IsReverseSpaceReduction`,
  `Papers.arxiv_2203_14745.IsPtComplexReduction`,
  `Papers.arxiv_2203_14745.IsPtConjReduction`,
  `Papers.arxiv_2203_14745.IsPtRealReduction`: the six modified AKNS reductions and their PDE
  characterizations.
* `Papers.arxiv_2203_14745.exists_nontrivial_linear_makns_system`: joint intended-domain
  plane-wave non-vacuity witness for Section 3.

## Source correspondence

* Subsection 3.1 (`sec:nonlocal`): equations `nlcl`, `j2`, `j3`, `nonl1`–`nonl3`,
  `nonl11`–`nonl31`, and reductions `mnls44`, `tmnls`, `xmnls`, `xtmnls`, `xtcmnls`, `xtrmnls`.

## Formalization Notes

* `nlcl` indexes the exact curl conservation law as `∂ₜ Jₓ^(n) - ∂ₓ Jₜ^(n) = 0` rather than
  `∂ₜ Jₜ^(n) - ∂ₓ Jₓ^(n) = 0`, matching `∂ₜ Aₓ - ∂ₓ Aₜ = 0` at `n = 1` and `j2`–`j3` at `n = 2, 3`.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Private Spacetime Calculus Helpers -/

private lemma dx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p

private lemma dt {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := differentiableAt_t_of_contDiff hf p

private lemma partialX_star {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ star (f z)) p = star (partialX f p) := by
  simpa [partialX_apply, Function.comp_def, Complex.conjCLE_apply] using
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.1 hf.hasDerivAt).deriv

private lemma partialT_star {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2) :
    partialT (fun z ↦ star (f z)) p = star (partialT f p) := by
  simpa [partialT_apply, Function.comp_def, Complex.conjCLE_apply] using
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.2 hf.hasDerivAt).deriv

private lemma partialX_scale {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (sx st : ℝ)
    (p : ℝ × ℝ) :
    partialX (fun z ↦ f (sx * z.1, st * z.2)) p = (sx : ℂ) * partialX f (sx * p.1, st * p.2) := by
  have hd := hf.differentiable (by simp) (sx * p.1, st * p.2)
  have h1 : HasDerivAt (fun y : ℝ ↦ sx * y) sx p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul sx
  have hl : HasDerivAt (fun y : ℝ ↦ (sx * y, st * p.2)) (sx, 0) p.1 :=
    h1.prodMk (hasDerivAt_const p.1 (st * p.2))
  have hc := hd.hasFDerivAt.comp_hasDerivAt p.1 hl
  have hv : ((sx : ℝ), (0 : ℝ)) = sx • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [partialX_apply]; change deriv (f ∘ fun y : ℝ ↦ (sx * y, st * p.2)) p.1 = _
  rw [hc.deriv, hv, map_smul, ← partialX_eq_fderiv hd, Complex.real_smul]

private lemma partialT_scale {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (sx st : ℝ)
    (p : ℝ × ℝ) :
    partialT (fun z ↦ f (sx * z.1, st * z.2)) p = (st : ℂ) * partialT f (sx * p.1, st * p.2) := by
  have hd := hf.differentiable (by simp) (sx * p.1, st * p.2)
  have h1 : HasDerivAt (fun s : ℝ ↦ st * s) st p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul st
  have hl : HasDerivAt (fun s : ℝ ↦ (sx * p.1, st * s)) (0, st) p.2 :=
    (hasDerivAt_const p.2 (sx * p.1)).prodMk h1
  have hc := hd.hasFDerivAt.comp_hasDerivAt p.2 hl
  have hv : ((0 : ℝ), (st : ℝ)) = st • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [partialT_apply]; change deriv (f ∘ fun s : ℝ ↦ (sx * p.1, st * s)) p.2 = _
  rw [hc.deriv, hv, map_smul, ← partialT_eq_fderiv hd, Complex.real_smul]

private lemma partialX_scale_id {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (sx : ℝ) (p : ℝ × ℝ) :
    partialX (fun z ↦ f (sx * z.1, z.2)) p = (sx : ℂ) * partialX f (sx * p.1, p.2) := by
  simpa [one_mul] using partialX_scale hf sx 1 p

private lemma partialT_scale_id {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (sx : ℝ) (p : ℝ × ℝ) :
    partialT (fun z ↦ f (sx * z.1, z.2)) p = partialT f (sx * p.1, p.2) := by
  have h := partialT_scale hf sx 1 p
  simp only [one_mul, Complex.ofReal_one] at h
  exact h

private lemma partialX_scale_neg {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (sx : ℝ) (p : ℝ × ℝ) :
    partialX (fun z ↦ f (sx * z.1, -z.2)) p = (sx : ℂ) * partialX f (sx * p.1, -p.2) := by
  simpa [neg_one_mul] using partialX_scale hf sx (-1) p

private lemma partialT_scale_neg {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (sx : ℝ) (p : ℝ × ℝ) :
    partialT (fun z ↦ f (sx * z.1, -z.2)) p = -partialT f (sx * p.1, -p.2) := by
  simpa [neg_one_mul] using partialT_scale hf sx (-1) p

/-! ### Brézin Inductive Non-Local Conservation Laws -/

/-- Recursive Brézin non-local current tower for a flat connection `(A_x, A_t)`. -/
def IsBrezinTower (Ax At : ℝ × ℝ → ℂ) (χ : ℕ → ℝ × ℝ → ℂ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) ∧ χ 0 = (fun _ ↦ 1) ∧
    (∀ p : ℝ × ℝ, partialX (χ 1) p = Ax p ∧ partialT (χ 1) p = At p) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℝ × ℝ,
      partialX (χ (n + 1)) p = partialX (χ n) p - Ax p * χ n p ∧
        partialT (χ (n + 1)) p = partialT (χ n) p - At p * χ n p)

/-- Definition unfolding lemma for `IsBrezinTower`. -/
theorem isBrezinTower_def (Ax At : ℝ × ℝ → ℂ) (χ : ℕ → ℝ × ℝ → ℂ) :
    IsBrezinTower Ax At χ = ((∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) ∧
      χ 0 = (fun _ ↦ 1) ∧ (∀ p : ℝ × ℝ, partialX (χ 1) p = Ax p ∧ partialT (χ 1) p = At p) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ p : ℝ × ℝ,
        partialX (χ (n + 1)) p = partialX (χ n) p - Ax p * χ n p ∧
          partialT (χ (n + 1)) p = partialT (χ n) p - At p * χ n p)) := (rfl)

/-- Unfolding lemma for `IsBrezinTower`. -/
@[simp] theorem isBrezinTower_iff (Ax At : ℝ × ℝ → ℂ) (χ : ℕ → ℝ × ℝ → ℂ) :
    IsBrezinTower Ax At χ ↔ (∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) ∧
      χ 0 = (fun _ ↦ 1) ∧ (∀ p : ℝ × ℝ, partialX (χ 1) p = Ax p ∧ partialT (χ 1) p = At p) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ p : ℝ × ℝ,
        partialX (χ (n + 1)) p = partialX (χ n) p - Ax p * χ n p ∧
          partialT (χ (n + 1)) p = partialT (χ n) p - At p * χ n p) := (Iff.rfl)

/-- Spatial Brézin non-local current component `J_x^(n) = ∂ₓ χ^(n)`. -/
noncomputable def brezinCurrentX (χ : ℕ → ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℂ := partialX (χ n) p

/-- Unfolding lemma for `brezinCurrentX`. -/
theorem brezinCurrentX_def (χ : ℕ → ℝ × ℝ → ℂ) (n : ℕ) :
    brezinCurrentX χ n = fun p ↦ partialX (χ n) p := (rfl)

/-- Pointwise evaluation lemma for `brezinCurrentX`. -/
@[simp] theorem brezinCurrentX_apply (χ : ℕ → ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    brezinCurrentX χ n p = partialX (χ n) p := (rfl)

/-- Temporal Brézin non-local current component `J_t^(n) = ∂ₜ χ^(n)`. -/
noncomputable def brezinCurrentT (χ : ℕ → ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℂ := partialT (χ n) p

/-- Unfolding lemma for `brezinCurrentT`. -/
theorem brezinCurrentT_def (χ : ℕ → ℝ × ℝ → ℂ) (n : ℕ) :
    brezinCurrentT χ n = fun p ↦ partialT (χ n) p := (rfl)

/-- Pointwise evaluation lemma for `brezinCurrentT`. -/
@[simp] theorem brezinCurrentT_apply (χ : ℕ → ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    brezinCurrentT χ n p = partialT (χ n) p := (rfl)

/-- In any `IsBrezinTower`, `∂_μ χ^(n) = A_μ (1 - ∑_{k=1}^{n-1} χ^(k))` for all `n ≥ 1`. -/
theorem brezinTower_partial_eq_mul_sum {Ax At : ℝ × ℝ → ℂ} {χ : ℕ → ℝ × ℝ → ℂ}
    (htower : IsBrezinTower Ax At χ) :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ × ℝ,
      partialX (χ n) p = Ax p * (1 - ∑ k ∈ Finset.Ico 1 n, χ k p) ∧
        partialT (χ n) p = At p * (1 - ∑ k ∈ Finset.Ico 1 n, χ k p) := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => intro p; simpa using htower.2.2.1 p
  | succ k hk ih =>
    intro p; obtain ⟨ihx, iht⟩ := ih p; obtain ⟨hx, ht⟩ := htower.2.2.2 k hk p
    rw [Finset.sum_Ico_succ_top hk]; exact ⟨by rw [hx, ihx]; ring, by rw [ht, iht]; ring⟩

/-- Exact Brézin non-local conservation laws for all `n ≥ 1`. -/
theorem brezinTower_conservation {Ax At : ℝ × ℝ → ℂ} {χ : ℕ → ℝ × ℝ → ℂ}
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hAt : ContDiff ℝ (⊤ : ℕ∞) At)
    (heqm : ∀ p : ℝ × ℝ, partialT Ax p - partialX At p = 0)
    (htower : IsBrezinTower Ax At χ) (n : ℕ) (hn : 1 ≤ n) (p : ℝ × ℝ) :
    (partialT (brezinCurrentX χ n) p - partialX (brezinCurrentT χ n) p = 0) ∧
      (partialT (fun z ↦ Ax z * χ n z) p - partialX (fun z ↦ At z * χ n z) p = 0) := by
  have hχ := htower.1 n
  refine ⟨?_, ?_⟩
  · change partialT (partialX (χ n)) p - partialX (partialT (χ n)) p = 0
    rw [partialT_partialX_eq (hχ.of_le (by simp)) p, sub_self]
  · rw [partialT_mul (dt hAx p) (dt hχ p), partialX_mul (dx hAt p) (dx hχ p)]
    obtain ⟨hx, ht⟩ := brezinTower_partial_eq_mul_sum htower n hn p
    rw [hx, ht, sub_eq_zero.mp (heqm p)]; ring

/-- Affine Brézin recurrence: `χ^(0) = 0` and `∂_μ χ^(n+1) = A_μ - A_μ χ^(n)`. -/
def IsBrezinStepTower (Ax At : ℝ × ℝ → ℂ) (χ : ℕ → ℝ × ℝ → ℂ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) ∧ χ 0 = (fun _ ↦ 0) ∧
    (∀ n : ℕ, ∀ p : ℝ × ℝ,
      partialX (χ (n + 1)) p = Ax p - Ax p * χ n p ∧ partialT (χ (n + 1)) p = At p - At p * χ n p)

/-- Definition unfolding lemma for `IsBrezinStepTower`. -/
theorem isBrezinStepTower_def (Ax At : ℝ × ℝ → ℂ) (χ : ℕ → ℝ × ℝ → ℂ) :
    IsBrezinStepTower Ax At χ = ((∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) ∧
      χ 0 = (fun _ ↦ 0) ∧ (∀ n : ℕ, ∀ p : ℝ × ℝ,
        partialX (χ (n + 1)) p = Ax p - Ax p * χ n p ∧
          partialT (χ (n + 1)) p = At p - At p * χ n p)) := (rfl)

/-- Unfolding lemma for `IsBrezinStepTower`. -/
@[simp] theorem isBrezinStepTower_iff (Ax At : ℝ × ℝ → ℂ) (χ : ℕ → ℝ × ℝ → ℂ) :
    IsBrezinStepTower Ax At χ ↔ (∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) ∧
      χ 0 = (fun _ ↦ 0) ∧ (∀ n : ℕ, ∀ p : ℝ × ℝ,
        partialX (χ (n + 1)) p = Ax p - Ax p * χ n p ∧
          partialT (χ (n + 1)) p = At p - At p * χ n p) := (Iff.rfl)

/-- Infinite tower of non-local conservation laws `∂ₜ(A_x χ^(n)) - ∂ₓ(A_t χ^(n)) = 0`. -/
theorem brezinStepTower_conservation {Ax At : ℝ × ℝ → ℂ} {χ : ℕ → ℝ × ℝ → ℂ}
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hAt : ContDiff ℝ (⊤ : ℕ∞) At)
    (heqm : ∀ p : ℝ × ℝ, partialT Ax p - partialX At p = 0)
    (htower : IsBrezinStepTower Ax At χ) (n : ℕ) (hn : 1 ≤ n) (p : ℝ × ℝ) :
    partialT (fun z ↦ Ax z * χ n z) p - partialX (fun z ↦ At z * χ n z) p = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [partialT_mul (dt hAx p) (dt (htower.1 (m + 1)) p),
    partialX_mul (dx hAt p) (dx (htower.1 (m + 1)) p),
    (htower.2.2 m p).1, (htower.2.2 m p).2, sub_eq_zero.mp (heqm p)]; ring

/-- Both linear sectors `(A_x, A_t)` and `(Ã_x, Ã_t)` yield infinite conservation towers. -/
theorem lin_sectors_brezin_conservation {V' : ℂ → ℂ}
    {q qb a0 a1 ta0 ta1 : ℝ × ℝ → ℂ} {χ χt : ℕ → ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0) (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1)
    (hta0 : ContDiff ℝ (⊤ : ℕ∞) ta0) (hta1 : ContDiff ℝ (⊤ : ℕ∞) ta1)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (hmakns : IsMaknsSolution V' q qb)
    (hAx : ContDiff ℝ (⊤ : ℕ∞) (linAx qb a0 a1 ζ))
    (hAt : ContDiff ℝ (⊤ : ℕ∞) (linAt V' q qb a0 a1 ζ))
    (htAx : ContDiff ℝ (⊤ : ℕ∞) (linTildeAx q ta0 ta1 ζ))
    (htAt : ContDiff ℝ (⊤ : ℕ∞) (linTildeAt V' q qb ta0 ta1 ζ))
    (hdenom1 : ∀ p : ℝ × ℝ, ∀ y ∈ Set.uIcc 0 p.1,
      2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2) ≠ 0)
    (hdenom2 : ∀ p : ℝ × ℝ, ∀ y ∈ Set.uIcc 0 p.1,
      2 * ζ * q (y, p.2) - I * partialX q (y, p.2) ≠ 0)
    (ht1 : IsBrezinStepTower (linAx qb a0 a1 ζ) (linAt V' q qb a0 a1 ζ) χ)
    (ht2 : IsBrezinStepTower (linTildeAx q ta0 ta1 ζ) (linTildeAt V' q qb ta0 ta1 ζ) χt)
    (n : ℕ) (hn : 1 ≤ n) (p : ℝ × ℝ) :
    (partialT (fun z ↦ linAx qb a0 a1 ζ z * χ n z) p -
        partialX (fun z ↦ linAt V' q qb a0 a1 ζ z * χ n z) p = 0) ∧
      (partialT (fun z ↦ linTildeAx q ta0 ta1 ζ z * χt n z) p -
        partialX (fun z ↦ linTildeAt V' q qb ta0 ta1 ζ z * χt n z) p = 0) :=
  ⟨brezinStepTower_conservation hAx hAt
      (fun z ↦ linAt_zeroCurvature_of_makns hqb ha0 ha1 hV' hmakns z (hdenom1 z)) ht1 n hn p,
    brezinStepTower_conservation htAx htAt
      (fun z ↦ linTildeAt_zeroCurvature_of_makns hq hta0 hta1 hV' hmakns z (hdenom2 z)) ht2 n hn p⟩

/-- Non-vacuity witness for Brézin towers on any constant flat connection `(c₁, c₂)`. -/
theorem exists_brezinTowers_of_const_connection (c1 c2 : ℂ) :
    (∃ χ : ℕ → ℝ × ℝ → ℂ, IsBrezinTower (fun _ ↦ c1) (fun _ ↦ c2) χ) ∧
      (∃ χs : ℕ → ℝ × ℝ → ℂ, IsBrezinStepTower (fun _ ↦ c1) (fun _ ↦ c2) χs) := by
  let u : ℝ × ℝ → ℂ := fun p ↦ c1 * p.1 + c2 * p.2
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  let polyRec : ℕ → ℂ → ℂ
    | 0, _ => 1
    | n + 1, z => ∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ j * (Nat.choose n j : ℂ) * z ^ (j + 1) / ((j + 1).factorial : ℂ)
  let polyStep : ℕ → ℂ → ℂ
    | 0, _ => 0
    | n + 1, z =>
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * z ^ (k + 1) / ((k + 1).factorial : ℂ)
  have hfac : ∀ j : ℕ, ((j + 1).factorial : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) :=
    fun j ↦ by rw [Nat.factorial_succ]; push_cast; ring
  have hterm_d : ∀ (c : ℂ) (k : ℕ) (z : ℂ),
      HasDerivAt (fun w : ℂ ↦ c * w ^ (k + 1) / ((k + 1).factorial : ℂ))
        (c * z ^ k / (k.factorial : ℂ)) z := fun c k z ↦ by
    have h1 := ((hasDerivAt_pow (k + 1) z).const_mul c).div_const ((k + 1).factorial : ℂ)
    convert h1 using 1
    have hA : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hB : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.add_sub_cancel, hfac k]; field_simp
  have hchain : ∀ (P dP : ℂ → ℂ), (∀ z, HasDerivAt P (dP z) z) →
      ∀ p : ℝ × ℝ, partialX (fun q ↦ P (u q)) p = c1 * dP (u p) ∧
        partialT (fun q ↦ P (u q)) p = c2 * dP (u p) := fun P dP hP p ↦ by
    have hux : deriv (fun y ↦ u (y, p.2)) p.1 = c1 := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_id p.1)
      simpa [u] using ((h1.const_mul c1).add_const (c2 * (p.2 : ℂ))).deriv
    have hut : deriv (fun s ↦ u (p.1, s)) p.2 = c2 := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
      simpa [u] using ((h1.const_mul c2).const_add (c1 * (p.1 : ℂ))).deriv
    rw [partialX_apply, partialT_apply]
    refine ⟨?_, ?_⟩
    · change deriv (P ∘ fun y ↦ u (y, p.2)) p.1 = _
      rw [((hP (u p)).scomp p.1 (dx hu p).hasDerivAt).deriv, hux, smul_eq_mul, mul_comm]
    · change deriv (P ∘ fun s ↦ u (p.1, s)) p.2 = _
      rw [((hP (u p)).scomp p.2 (dt hu p).hasDerivAt).deriv, hut, smul_eq_mul, mul_comm]
  refine ⟨⟨fun n p ↦ polyRec n (u p), ?_⟩, ⟨fun n p ↦ polyStep n (u p), ?_⟩⟩
  · have hcd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ polyRec n (u p)) := fun n ↦ by
      cases n with
      | zero => exact contDiff_const
      | succ n => exact ContDiff.sum fun j _ ↦ (contDiff_const.mul (hu.pow (j + 1))).div_const _
    have hdx_rec : ∀ m z, HasDerivAt (polyRec (m + 1)) (∑ j ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) * z ^ j / (j.factorial : ℂ)) z := fun m z ↦ by
      simpa only [polyRec] using HasDerivAt.fun_sum (u := Finset.range (m + 1))
        fun j _ ↦ hterm_d ((-1 : ℂ) ^ j * (Nat.choose m j : ℂ)) j z
    have hpas : ∀ m z, (∑ j ∈ Finset.range (m + 2),
        (-1 : ℂ) ^ j * (Nat.choose (m + 1) j : ℂ) * z ^ j / (j.factorial : ℂ)) =
        (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) * z ^ j /
          (j.factorial : ℂ)) - polyRec (m + 1) z := fun m z ↦ by
      rw [Finset.sum_range_succ']
      have h1 : (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℂ) *
          z ^ (j + 1) / ((j + 1).factorial : ℂ)) = -polyRec (m + 1) z +
          ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (Nat.choose m (j + 1) : ℂ) *
            z ^ (j + 1) / ((j + 1).factorial : ℂ) := by
        simp only [polyRec, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, pow_succ]; push_cast; ring
      have htail : (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (Nat.choose m (j + 1) : ℂ) *
          z ^ (j + 1) / ((j + 1).factorial : ℂ)) = ∑ j ∈ Finset.range m,
          (-1 : ℂ) ^ (j + 1) * (Nat.choose m (j + 1) : ℂ) * z ^ (j + 1) /
            ((j + 1).factorial : ℂ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]; simp
      rw [h1, htail, Finset.sum_range_succ' (fun j ↦ (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) * z ^ j /
        (j.factorial : ℂ)) m]; simp; ring
    refine ⟨hcd, rfl, fun p ↦ ?_, fun n hn p ↦ ?_⟩
    · simpa [Finset.range_one] using hchain (polyRec 1) _ (hdx_rec 0) p
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      have h1 := hchain (polyRec (m + 1)) _ (hdx_rec m) p
      have h2 := hchain (polyRec (m + 2)) _ (hdx_rec (m + 1)) p
      exact ⟨by rw [h2.1, h1.1, hpas m (u p)]; ring, by rw [h2.2, h1.2, hpas m (u p)]; ring⟩
  · have hcd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ polyStep n (u p)) := fun n ↦ by
      cases n with
      | zero => exact contDiff_const
      | succ n => exact ContDiff.sum fun k _ ↦ (contDiff_const.mul (hu.pow (k + 1))).div_const _
    have hd_step : ∀ n z, HasDerivAt (polyStep (n + 1)) (1 - polyStep n z) z := fun n z ↦ by
      have h1 : HasDerivAt (polyStep (n + 1)) (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * z ^ k / (k.factorial : ℂ)) z := by
        simpa only [polyStep] using HasDerivAt.fun_sum (u := Finset.range (n + 1))
          fun k _ ↦ hterm_d ((-1 : ℂ) ^ k) k z
      convert h1 using 1
      cases n with
      | zero => simp [polyStep]
      | succ m =>
        rw [Finset.sum_range_succ']
        have hneg : (∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (k + 1) * z ^ (k + 1) / ((k + 1).factorial : ℂ)) =
            -polyStep (m + 1) z := by
          simp only [polyStep, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ]; ring
        rw [hneg]; simp; ring
    exact ⟨hcd, rfl, fun n p ↦ by
      have h := hchain (polyStep (n + 1)) _ (hd_step n) p
      exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩⟩

/-! ### Six Modified AKNS Reductions and Joint Non-Vacuity -/

/-- Standard MNLS reduction `q̄(x, t) = σ q*(x, t)`. -/
def IsMnlsReduction (σ : ℂ) (q qb : ℝ × ℝ → ℂ) : Prop := ∀ p : ℝ × ℝ, qb p = σ * star (q p)

/-- Definition unfolding lemma for `IsMnlsReduction`. -/
theorem isMnlsReduction_def (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsMnlsReduction σ q qb = (∀ p : ℝ × ℝ, qb p = σ * star (q p)) := (rfl)

/-- Unfolding lemma for `IsMnlsReduction`. -/
@[simp] theorem isMnlsReduction_iff (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsMnlsReduction σ q qb ↔ ∀ p : ℝ × ℝ, qb p = σ * star (q p) := (Iff.rfl)

/-- Reverse-time nonlocal MNLS reduction `q̄(x, t) = σ q(x, -t)`. -/
def IsReverseTimeReduction (σ : ℂ) (q qb : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, qb p = σ * q (p.1, -p.2)

/-- Definition unfolding lemma for `IsReverseTimeReduction`. -/
theorem isReverseTimeReduction_def (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsReverseTimeReduction σ q qb = (∀ p : ℝ × ℝ, qb p = σ * q (p.1, -p.2)) := (rfl)

/-- Unfolding lemma for `IsReverseTimeReduction`. -/
@[simp] theorem isReverseTimeReduction_iff (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsReverseTimeReduction σ q qb ↔ ∀ p : ℝ × ℝ, qb p = σ * q (p.1, -p.2) := (Iff.rfl)

/-- Reverse-space nonlocal MNLS reduction `q̄(x, t) = σ q*(-x, t)`. -/
def IsReverseSpaceReduction (σ : ℂ) (q qb : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, qb p = σ * star (q (-p.1, p.2))

/-- Definition unfolding lemma for `IsReverseSpaceReduction`. -/
theorem isReverseSpaceReduction_def (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsReverseSpaceReduction σ q qb = (∀ p : ℝ × ℝ, qb p = σ * star (q (-p.1, p.2))) := (rfl)

/-- Unfolding lemma for `IsReverseSpaceReduction`. -/
@[simp] theorem isReverseSpaceReduction_iff (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsReverseSpaceReduction σ q qb ↔ ∀ p : ℝ × ℝ, qb p = σ * star (q (-p.1, p.2)) := (Iff.rfl)

/-- Reverse-spacetime (PT) complex nonlocal MNLS reduction `q̄(x, t) = σ q(-x, -t)`. -/
def IsPtComplexReduction (σ : ℂ) (q qb : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, qb p = σ * q (-p.1, -p.2)

/-- Definition unfolding lemma for `IsPtComplexReduction`. -/
theorem isPtComplexReduction_def (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsPtComplexReduction σ q qb = (∀ p : ℝ × ℝ, qb p = σ * q (-p.1, -p.2)) := (rfl)

/-- Unfolding lemma for `IsPtComplexReduction`. -/
@[simp] theorem isPtComplexReduction_iff (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsPtComplexReduction σ q qb ↔ ∀ p : ℝ × ℝ, qb p = σ * q (-p.1, -p.2) := (Iff.rfl)

/-- Complex PT-conjugation nonlocal MKdV-type reduction `q̄(x, t) = σ q*(-x, -t)`. -/
def IsPtConjReduction (σ : ℂ) (q qb : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, qb p = σ * star (q (-p.1, -p.2))

/-- Definition unfolding lemma for `IsPtConjReduction`. -/
theorem isPtConjReduction_def (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsPtConjReduction σ q qb = (∀ p : ℝ × ℝ, qb p = σ * star (q (-p.1, -p.2))) := (rfl)

/-- Unfolding lemma for `IsPtConjReduction`. -/
@[simp] theorem isPtConjReduction_iff (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsPtConjReduction σ q qb ↔ ∀ p : ℝ × ℝ, qb p = σ * star (q (-p.1, -p.2)) := (Iff.rfl)

/-- Real PT nonlocal MKdV-type reduction: real-valued `q` with `q̄(x, t) = σ q(-x, -t)`. -/
def IsPtRealReduction (σ : ℂ) (q qb : ℝ × ℝ → ℂ) : Prop :=
  (∀ p : ℝ × ℝ, (q p).im = 0) ∧ ∀ p : ℝ × ℝ, qb p = σ * q (-p.1, -p.2)

/-- Definition unfolding lemma for `IsPtRealReduction`. -/
theorem isPtRealReduction_def (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsPtRealReduction σ q qb =
      ((∀ p : ℝ × ℝ, (q p).im = 0) ∧ ∀ p : ℝ × ℝ, qb p = σ * q (-p.1, -p.2)) := (rfl)

/-- Unfolding lemma for `IsPtRealReduction`. -/
@[simp] theorem isPtRealReduction_iff (σ : ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsPtRealReduction σ q qb ↔
      (∀ p : ℝ × ℝ, (q p).im = 0) ∧ ∀ p : ℝ × ℝ, qb p = σ * q (-p.1, -p.2) := (Iff.rfl)

private lemma isMaknsSolution_conj_x_iff {V' : ℂ → ℂ} {σ sx : ℝ} (hsx : sx ^ 2 = 1)
    {q qb : ℝ × ℝ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hred : ∀ p : ℝ × ℝ, qb p = (σ : ℂ) * star (q (sx * p.1, p.2)))
    (hstarV : ∀ p : ℝ × ℝ, star (V' (qb (sx * p.1, p.2) * q (sx * p.1, p.2))) = V' (qb p * q p)) :
    IsMaknsSolution V' q qb ↔ ∀ p : ℝ × ℝ, I * partialT q p + partialX (partialX q) p -
      V' ((σ : ℂ) * star (q (sx * p.1, p.2)) * q p) * q p = 0 := by
  have hqb_fn : qb = fun z ↦ (σ : ℂ) * star (q (sx * z.1, z.2)) := funext hred
  have hq_sx : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ q (sx * z.1, z.2)) :=
    hq.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hqx_sx : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ partialX q (sx * z.1, z.2)) :=
    (contDiff_partialX_infty hq).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hprod : ∀ p : ℝ × ℝ, qb p * q p = (σ : ℂ) * star (q (sx * p.1, p.2)) * q p :=
    fun p ↦ by rw [hred p]
  rw [isMaknsSolution_iff]
  refine ⟨fun h p ↦ by simpa only [hprod p] using (h p).1, fun h p ↦ ?_⟩
  have h1 : I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p = 0 := by
    simpa only [hprod p] using h p
  have h1n : I * partialT q (sx * p.1, p.2) + partialX (partialX q) (sx * p.1, p.2) -
      V' (qb (sx * p.1, p.2) * q (sx * p.1, p.2)) * q (sx * p.1, p.2) = 0 := by
    simpa only [hprod (sx * p.1, p.2)] using h (sx * p.1, p.2)
  have ht : partialT qb p = (σ : ℂ) * star (partialT q (sx * p.1, p.2)) := by
    rw [hqb_fn, partialT_const_mul, partialT_star (dt hq_sx p), partialT_scale_id hq sx p]
  have hxx : partialX (partialX qb) p = (σ : ℂ) * star (partialX (partialX q) (sx * p.1, p.2)) := by
    have hx : partialX qb = fun z ↦ ((σ : ℂ) * (sx : ℂ)) * star (partialX q (sx * z.1, z.2)) :=
      funext fun z ↦ by
        rw [hqb_fn, partialX_const_mul, partialX_star (dx hq_sx z), partialX_scale_id hq sx z]
        simp [mul_assoc]
    have hsxC : (sx : ℂ) ^ 2 = 1 := by exact_mod_cast hsx
    rw [hx, partialX_const_mul, partialX_star (dx hqx_sx p),
      partialX_scale_id (contDiff_partialX_infty hq) sx p]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
    linear_combination ((σ : ℂ) * (starRingEnd ℂ) (partialX (partialX q) (sx * p.1, p.2))) * hsxC
  refine ⟨h1, ?_⟩
  have hid : -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p =
      (σ : ℂ) * star (I * partialT q (sx * p.1, p.2) + partialX (partialX q) (sx * p.1, p.2) -
        V' (qb (sx * p.1, p.2) * q (sx * p.1, p.2)) * q (sx * p.1, p.2)) := by
    rw [ht, hxx]; simp only [star_sub, star_add, star_mul]
    rw [hstarV p, hred p]; simp only [Complex.star_def, Complex.conj_I]; ring
  rw [hid, h1n, star_zero, mul_zero]

private lemma isMaknsSolution_neg_t_iff {V' : ℂ → ℂ} {σ : ℂ} {sx : ℝ} (hsx : sx ^ 2 = 1)
    {q qb : ℝ × ℝ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hred : ∀ p : ℝ × ℝ, qb p = σ * q (sx * p.1, -p.2)) :
    IsMaknsSolution V' q qb ↔ ∀ p : ℝ × ℝ, I * partialT q p + partialX (partialX q) p -
      V' (σ * q (sx * p.1, -p.2) * q p) * q p = 0 := by
  have hqb_fn : qb = fun z ↦ σ * q (sx * z.1, -z.2) := funext hred
  have hprod : ∀ p : ℝ × ℝ, qb p * q p = σ * q (sx * p.1, -p.2) * q p := fun p ↦ by rw [hred p]
  have hsym : ∀ p : ℝ × ℝ, qb (sx * p.1, -p.2) * q (sx * p.1, -p.2) = qb p * q p := fun p ↦ by
    rw [hred (sx * p.1, -p.2), hred p, ← mul_assoc, ← sq, hsx, one_mul, neg_neg]; ring
  rw [isMaknsSolution_iff]
  refine ⟨fun h p ↦ by simpa only [hprod p] using (h p).1, fun h p ↦ ?_⟩
  have h1 : I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p = 0 := by
    simpa only [hprod p] using h p
  have h1n : I * partialT q (sx * p.1, -p.2) + partialX (partialX q) (sx * p.1, -p.2) -
      V' (qb (sx * p.1, -p.2) * q (sx * p.1, -p.2)) * q (sx * p.1, -p.2) = 0 := by
    simpa only [hprod (sx * p.1, -p.2)] using h (sx * p.1, -p.2)
  have ht : partialT qb p = -σ * partialT q (sx * p.1, -p.2) := by
    rw [hqb_fn, partialT_const_mul, partialT_scale_neg hq sx p]; ring
  have hxx : partialX (partialX qb) p = σ * partialX (partialX q) (sx * p.1, -p.2) := by
    have hx : partialX qb = fun z ↦ (σ * (sx : ℂ)) * partialX q (sx * z.1, -z.2) :=
      funext fun z ↦ by rw [hqb_fn, partialX_const_mul, partialX_scale_neg hq sx z]; ring
    have hsxC : (sx : ℂ) ^ 2 = 1 := by exact_mod_cast hsx
    rw [hx, partialX_const_mul, partialX_scale_neg (contDiff_partialX_infty hq) sx p]
    linear_combination (σ * partialX (partialX q) (sx * p.1, -p.2)) * hsxC
  refine ⟨h1, ?_⟩
  have hid : -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p =
      σ * (I * partialT q (sx * p.1, -p.2) + partialX (partialX q) (sx * p.1, -p.2) -
        V' (qb (sx * p.1, -p.2) * q (sx * p.1, -p.2)) * q (sx * p.1, -p.2)) := by
    rw [ht, hxx, hsym p, hred p]; ring
  rw [hid, h1n, mul_zero]

/-- Under `IsMnlsReduction`, `IsMaknsSolution` reduces to the MNLS-type PDE for `q`. -/
theorem isMaknsSolution_mnlsReduction_iff {V' : ℂ → ℂ} {σ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hV' : ∀ r : ℝ, (V' (r : ℂ)).im = 0)
    (hred : IsMnlsReduction (σ : ℂ) q qb) :
    IsMaknsSolution V' q qb ↔ ∀ p : ℝ × ℝ, I * partialT q p + partialX (partialX q) p -
      V' (((σ * Complex.normSq (q p) : ℝ) : ℂ)) * q p = 0 := by
  have hprod : ∀ p : ℝ × ℝ, qb p * q p = ((σ * Complex.normSq (q p) : ℝ) : ℂ) := fun p ↦ by
    rw [hred p, mul_assoc, show star (q p) * q p = (Complex.normSq (q p) : ℂ) by
      simpa [mul_comm] using Complex.mul_conj (q p)]; push_cast; rfl
  have heq := isMaknsSolution_conj_x_iff (V' := V') (sx := 1) (by norm_num) hq
    (by simpa [one_mul] using hred) fun p ↦ by
      rw [one_mul, hprod p, Complex.star_def,
        Complex.conj_eq_iff_im.mpr (hV' (σ * Complex.normSq (q p)))]
  simpa only [one_mul, ← hred _, ← hprod _] using heq

/-- Specialization of `isMaknsSolution_mnlsReduction_iff` at `σ = 1`:
`IsMaknsSolution V' q qb ↔ IsMnlsSolution V' q`. -/
theorem isMnlsSolution_of_mnlsReduction {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hV' : ∀ r : ℝ, (V' (r : ℂ)).im = 0)
    (hred : IsMnlsReduction 1 q qb) : IsMaknsSolution V' q qb ↔ IsMnlsSolution V' q := by
  rw [isMaknsSolution_mnlsReduction_iff (σ := (1 : ℝ)) hq hV' (by simpa using hred),
    isMnlsSolution_iff]; simp

/-- Under `IsReverseTimeReduction`, `IsMaknsSolution` reduces to the reverse-time PDE for `q`. -/
theorem isMaknsSolution_reverseTimeReduction_iff {V' : ℂ → ℂ} {σ : ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hred : IsReverseTimeReduction σ q qb) :
    IsMaknsSolution V' q qb ↔ ∀ p : ℝ × ℝ,
      I * partialT q p + partialX (partialX q) p - V' (σ * q (p.1, -p.2) * q p) * q p = 0 := by
  simpa [one_mul] using isMaknsSolution_neg_t_iff (V' := V') (sx := 1) (by norm_num) hq
    (by simpa [one_mul] using hred)

/-- Under `IsReverseSpaceReduction`, `IsMaknsSolution` reduces to the reverse-space PDE for `q`. -/
theorem isMaknsSolution_reverseSpaceReduction_iff {V' : ℂ → ℂ} {σ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hV' : ∀ z : ℂ, V' (star z) = star (V' z))
    (hred : IsReverseSpaceReduction (σ : ℂ) q qb) :
    IsMaknsSolution V' q qb ↔ ∀ p : ℝ × ℝ, I * partialT q p + partialX (partialX q) p -
      V' ((σ : ℂ) * star (q (-p.1, p.2)) * q p) * q p = 0 := by
  have hconj : ∀ p : ℝ × ℝ, star (qb (-1 * p.1, p.2) * q (-1 * p.1, p.2)) = qb p * q p := fun p ↦ by
    rw [neg_one_mul, hred (-p.1, p.2), hred p, neg_neg]
    simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
  simpa [neg_one_mul] using isMaknsSolution_conj_x_iff (V' := V') (sx := -1) (by norm_num) hq
    (by simpa [neg_one_mul] using hred) (fun p ↦ by rw [← hV', hconj p])

/-- Under `IsPtComplexReduction`, `IsMaknsSolution` reduces to the PT-complex PDE for `q`. -/
theorem isMaknsSolution_ptComplexReduction_iff {V' : ℂ → ℂ} {σ : ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hred : IsPtComplexReduction σ q qb) :
    IsMaknsSolution V' q qb ↔ ∀ p : ℝ × ℝ,
      I * partialT q p + partialX (partialX q) p - V' (σ * q (-p.1, -p.2) * q p) * q p = 0 := by
  simpa [neg_one_mul] using isMaknsSolution_neg_t_iff (V' := V') (sx := -1) (by norm_num) hq
    (by simpa [neg_one_mul] using hred)

/-- `IsPtComplexReduction 1 q qb` coincides with `IsParityConjugatePair 0 0 q qb`. -/
theorem isParityConjugatePair_of_ptComplexReduction {q qb : ℝ × ℝ → ℂ}
    (hred : IsPtComplexReduction 1 q qb) : IsParityConjugatePair 0 0 q qb := by
  rw [isParityConjugatePair_iff]; intro p; simpa [shiftedParity_apply] using (hred p).symm

/-- Under `IsPtConjReduction` with `σ ≠ 0`, `IsMaknsSolution` pairs `±i ∂ₜ q` equations. -/
theorem isMaknsSolution_ptConjReduction_iff {V' : ℂ → ℂ} {σ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hσ : σ ≠ 0) (hV' : ∀ z : ℂ, V' (star z) = star (V' z))
    (hred : IsPtConjReduction (σ : ℂ) q qb) :
    IsMaknsSolution V' q qb ↔ ∀ p : ℝ × ℝ,
      (I * partialT q p + partialX (partialX q) p -
          V' ((σ : ℂ) * star (q (-p.1, -p.2)) * q p) * q p = 0) ∧
        (-I * partialT q p + partialX (partialX q) p -
          V' ((σ : ℂ) * star (q (-p.1, -p.2)) * q p) * q p = 0) := by
  have hqb_fn : qb = fun z ↦ (σ : ℂ) * star (q (-z.1, -z.2)) := funext hred
  have hq_nxt : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ q (-z.1, -z.2)) :=
    hq.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)
  have hqx_nxt : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ partialX q (-z.1, -z.2)) :=
    (contDiff_partialX_infty hq).comp (contDiff_fst.neg.prodMk contDiff_snd.neg)
  have hprod : ∀ p : ℝ × ℝ, qb p * q p = (σ : ℂ) * star (q (-p.1, -p.2)) * q p :=
    fun p ↦ by rw [hred p]
  have hconj : ∀ p : ℝ × ℝ, star (qb (-p.1, -p.2) * q (-p.1, -p.2)) = qb p * q p := fun p ↦ by
    rw [hred (-p.1, -p.2), hred p, neg_neg, neg_neg]
    simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
  have h2_eq : ∀ p : ℝ × ℝ, -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p =
      (σ : ℂ) * star (-I * partialT q (-p.1, -p.2) + partialX (partialX q) (-p.1, -p.2) -
        V' (qb (-p.1, -p.2) * q (-p.1, -p.2)) * q (-p.1, -p.2)) := fun p ↦ by
    have ht : partialT qb p = -(σ : ℂ) * star (partialT q (-p.1, -p.2)) := by
      rw [hqb_fn, partialT_const_mul, partialT_star (dt hq_nxt p)]
      simpa [neg_one_mul, mul_neg] using congrArg ((σ : ℂ) * star ·) (partialT_scale_neg hq (-1) p)
    have hx : partialX qb = fun z ↦ -(σ : ℂ) * star (partialX q (-z.1, -z.2)) := funext fun z ↦ by
      rw [hqb_fn, partialX_const_mul, partialX_star (dx hq_nxt z)]
      simpa [neg_one_mul, mul_neg] using congrArg ((σ : ℂ) * star ·) (partialX_scale_neg hq (-1) z)
    have hxx : partialX (partialX qb) p = (σ : ℂ) * star (partialX (partialX q) (-p.1, -p.2)) := by
      rw [hx, partialX_const_mul, partialX_star (dx hqx_nxt p)]
      simpa [neg_one_mul, mul_neg] using
        congrArg (-(σ : ℂ) * star ·) (partialX_scale_neg (contDiff_partialX_infty hq) (-1) p)
    rw [ht, hxx, ← hconj p, hV', hred p]; simp [star_sub, star_add, star_mul]; ring
  rw [isMaknsSolution_iff]; constructor
  · intro h p; have h2 := (h (-p.1, -p.2)).2; rw [h2_eq (-p.1, -p.2), neg_neg, neg_neg] at h2
    have h2' := star_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hσ))
    simpa only [hprod p] using And.intro (h p).1 h2'
  · intro h p
    exact ⟨by simpa only [hprod p] using (h p).1, by
      have h2n : -I * partialT q (-p.1, -p.2) + partialX (partialX q) (-p.1, -p.2) -
          V' (qb (-p.1, -p.2) * q (-p.1, -p.2)) * q (-p.1, -p.2) = 0 := by
        simpa only [hprod (-p.1, -p.2)] using (h (-p.1, -p.2)).2
      rw [h2_eq p, h2n, star_zero, mul_zero]⟩

/-- `IsPtRealReduction` implies both PT reductions; for real `V'`, `∂ₜ q = 0`. -/
theorem ptRealReduction_properties {V' : ℂ → ℂ} {σ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hV' : ∀ r : ℝ, (V' (r : ℂ)).im = 0)
    (hred : IsPtRealReduction (σ : ℂ) q qb) :
    IsPtComplexReduction (σ : ℂ) q qb ∧ IsPtConjReduction (σ : ℂ) q qb ∧
      (IsMaknsSolution V' q qb → ∀ p : ℝ × ℝ, partialT q p = 0) := by
  refine ⟨hred.2, fun p ↦ by rw [hred.2 p, Complex.star_def, Complex.conj_eq_iff_im.mpr (hred.1 _)],
    fun hmakns p ↦ ?_⟩
  have im_x : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f → (∀ z, (f z).im = 0) →
      ∀ z, (partialX f z).im = 0 := fun {f} hf him z ↦ by
    have hfn : (fun y : ℝ ↦ f (y, z.2)) = fun y : ℝ ↦ ((f (y, z.2)).re : ℂ) :=
      funext fun y ↦ Complex.ext rfl (by simp [him])
    have hdC : HasDerivAt (fun y ↦ ((f (y, z.2)).re : ℂ)) _ z.1 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1
        (Complex.reCLM.differentiableAt.comp z.1 (dx hf z)).hasDerivAt
    rw [partialX_apply, hfn, hdC.deriv, Complex.ofRealCLM_apply, Complex.ofReal_im]
  have hqt_im : (partialT q p).im = 0 := by
    have hfn : (fun s : ℝ ↦ q (p.1, s)) = fun s : ℝ ↦ ((q (p.1, s)).re : ℂ) :=
      funext fun s ↦ Complex.ext rfl (by simp [hred.1])
    have hdC : HasDerivAt (fun s ↦ ((q (p.1, s)).re : ℂ)) _ p.2 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2
        (Complex.reCLM.differentiableAt.comp p.2 (dt hq p)).hasDerivAt
    rw [partialT_apply, hfn, hdC.deriv, Complex.ofRealCLM_apply, Complex.ofReal_im]
  have hqxx_im := im_x (contDiff_partialX_infty hq) (im_x hq hred.1) p
  have hprod : qb p * q p = ((σ * (q (-p.1, -p.2)).re * (q p).re : ℝ) : ℂ) := by
    have hr1 : q (-p.1, -p.2) = ((q (-p.1, -p.2)).re : ℂ) := Complex.ext rfl (by simp [hred.1])
    have hr2 : q p = ((q p).re : ℂ) := Complex.ext rfl (by simp [hred.1])
    rw [hred.2 p]; conv_lhs => rw [hr1, hr2]
    push_cast; ring
  have hV_im : (V' (qb p * q p) * q p).im = 0 := by rw [hprod, Complex.mul_im, hV', hred.1 p]; ring
  have him := congrArg Complex.im ((isMaknsSolution_iff V' q qb).mp hmakns p).1
  rw [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    hqxx_im, hV_im, hqt_im, Complex.zero_im] at him
  exact Complex.ext (by rw [Complex.zero_re]; linarith) hqt_im

private lemma planeWave_derivs (c k ω : ℂ) (p : ℝ × ℝ) :
    let f : ℝ × ℝ → ℂ := fun z ↦ Complex.exp (c * (k * z.1 - ω * z.2))
    partialX f p = c * k * f p ∧ partialT f p = -c * ω * f p := by
  intro f
  have hx := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_id p.1)
  have ht := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
  have hex := (Complex.hasDerivAt_exp _).scomp p.1
    (by simpa using ((hx.const_mul k).sub_const (ω * p.2)).const_mul c)
  have het := (Complex.hasDerivAt_exp _).scomp p.2
    (by simpa using (((ht.const_mul ω).const_sub (k * p.1))).const_mul c)
  exact ⟨by simpa [f, partialX_apply, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm,
      mul_assoc] using hex.deriv,
    by simpa [f, partialT_apply, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm,
      mul_assoc] using het.deriv⟩

/-- Joint intended-domain non-vacuity witness for Section 3 on a non-constant plane wave. -/
theorem exists_nontrivial_linear_makns_system (V' : ℂ → ℂ) (k : ℝ) (hk : k ≠ 0) :
    ∃ (q qb : ℝ × ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) qb ∧
      (∀ p : ℝ × ℝ, q p ≠ 0 ∧ qb p ≠ 0) ∧ (∀ p : ℝ × ℝ, partialX q p ≠ 0 ∧ partialX qb p ≠ 0) ∧
      IsParityConjugatePair 0 0 q qb ∧ IsPtComplexReduction 1 q qb ∧ IsMaknsSolution V' q qb ∧
      (∀ ζ : ℂ, 2 * ζ + (k : ℂ) ≠ 0 →
        (∀ p : ℝ × ℝ, (2 * ζ * qb p + I * partialX qb p ≠ 0) ∧
          (2 * ζ * q p - I * partialX q p ≠ 0)) ∧
        (∀ p : ℝ × ℝ, ∀ i j : Fin 2,
          partialT (fun z ↦ maknsMatrixM (linAx qb (fun _ ↦ 1) (fun _ ↦ 1) ζ)
            (linTildeAx q (fun _ ↦ 1) (fun _ ↦ 1) ζ) z i j) p -
            partialX (fun z ↦ maknsMatrixN (linAt V' q qb (fun _ ↦ 1) (fun _ ↦ 1) ζ)
              (linTildeAt V' q qb (fun _ ↦ 1) (fun _ ↦ 1) ζ) z i j) p +
            (maknsMatrixM (linAx qb (fun _ ↦ 1) (fun _ ↦ 1) ζ)
                (linTildeAx q (fun _ ↦ 1) (fun _ ↦ 1) ζ) p *
              maknsMatrixN (linAt V' q qb (fun _ ↦ 1) (fun _ ↦ 1) ζ)
                (linTildeAt V' q qb (fun _ ↦ 1) (fun _ ↦ 1) ζ) p -
              maknsMatrixN (linAt V' q qb (fun _ ↦ 1) (fun _ ↦ 1) ζ)
                (linTildeAt V' q qb (fun _ ↦ 1) (fun _ ↦ 1) ζ) p *
              maknsMatrixM (linAx qb (fun _ ↦ 1) (fun _ ↦ 1) ζ)
                (linTildeAx q (fun _ ↦ 1) (fun _ ↦ 1) ζ) p) i j = 0)) := by
  let ω : ℂ := (k : ℂ) ^ 2 + V' 1
  let q : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * ((k : ℂ) * p.1 - ω * p.2))
  let qb : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-I * ((k : ℂ) * p.1 - ω * p.2))
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (k : ℂ) * p.1 - ω * p.2) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    Complex.contDiff_exp (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := hexp.comp (contDiff_const.mul hlin)
  have hqb : ContDiff ℝ (⊤ : ℕ∞) qb := hexp.comp (contDiff_const.mul hlin)
  have hqd := fun z ↦ planeWave_derivs I (k : ℂ) ω z
  have hqbd := fun z ↦ planeWave_derivs (-I) (k : ℂ) ω z
  have hqbq : ∀ z, qb z * q z = 1 := fun z ↦ by
    simp only [q, qb, ← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hmakns : IsMaknsSolution V' q qb := by
    rw [isMaknsSolution_iff]; intro p
    have hqxx : partialX (partialX q) p = -((k : ℂ) ^ 2) * q p := by
      rw [show partialX q = fun z ↦ I * (k : ℂ) * q z from funext fun z ↦ (hqd z).1,
        partialX_const_mul, (hqd p).1]; linear_combination ((k : ℂ) ^ 2 * q p) * Complex.I_sq
    have hqbxx : partialX (partialX qb) p = -((k : ℂ) ^ 2) * qb p := by
      rw [show partialX qb = fun z ↦ -I * (k : ℂ) * qb z from funext fun z ↦ (hqbd z).1,
        partialX_const_mul, (hqbd p).1]; linear_combination ((k : ℂ) ^ 2 * qb p) * Complex.I_sq
    rw [hqbq p, (hqd p).2, hqxx, (hqbd p).2, hqbxx]
    refine ⟨?_, ?_⟩
    · linear_combination -(ω * q p) * (by rw [Complex.I_sq]; ring : I ^ 2 + 1 = 0)
    · linear_combination -(ω * qb p) * (by rw [Complex.I_sq]; ring : I ^ 2 + 1 = 0)
  refine ⟨q, qb, hq, hqb, fun p ↦ ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩, fun p ↦ ?_,
    (isParityConjugatePair_iff _ _ _ _).mpr fun p ↦ by
      simp only [q, qb, shiftedParity_apply]; congr 1; push_cast; ring,
    (isPtComplexReduction_iff _ _ _).mpr fun p ↦ by
      simp only [qb, q, one_mul]; congr 1; push_cast; ring, hmakns, fun ζ hzk ↦ ?_⟩
  · rw [(hqd p).1, (hqbd p).1]
    exact ⟨mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk))
        (Complex.exp_ne_zero _),
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk))
        (Complex.exp_ne_zero _)⟩
  · have hd1 : ∀ z, 2 * ζ * qb z + I * partialX qb z ≠ 0 := fun z ↦ by
      rw [(hqbd z).1, show 2 * ζ * qb z + I * (-I * (k : ℂ) * qb z) = (2 * ζ + (k : ℂ)) * qb z by
        linear_combination -((k : ℂ) * qb z) * Complex.I_sq]
      exact mul_ne_zero hzk (Complex.exp_ne_zero _)
    have hd2 : ∀ z, 2 * ζ * q z - I * partialX q z ≠ 0 := fun z ↦ by
      rw [(hqd z).1, show 2 * ζ * q z - I * (I * (k : ℂ) * q z) = (2 * ζ + (k : ℂ)) * q z by
        linear_combination -((k : ℂ) * q z) * Complex.I_sq]
      exact mul_ne_zero hzk (Complex.exp_ne_zero _)
    have hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)) := by
      rw [show (fun z ↦ V' (qb z * q z)) = fun _ ↦ V' 1 from funext fun z ↦ by rw [hqbq z]]
      exact contDiff_const
    exact ⟨fun p ↦ ⟨hd1 p, hd2 p⟩, fun p ↦ maknsMatrix_zeroCurvature_of_isMaknsSolution
      hq hqb contDiff_const contDiff_const contDiff_const contDiff_const hV' hmakns p
      (fun y _ ↦ hd1 (y, p.2)) (fun y _ ↦ hd2 (y, p.2))⟩

end Papers.arxiv_2203_14745
