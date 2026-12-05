module

public import PaperLib.Analysis.Calculus.PlanarPartial

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Foundations, Slab Calculus, and Riemann-Invariant Equivalence (`arXiv:2203.08100`)

Foundational definitions, calculus on closed time slabs `[0, T] × ℝ`, and the equivalence between
the 1D quasilinear wave Cauchy problem and the first-order Riemann-invariant transport system from
Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field degeneracy:
1D case* (`arXiv:2203.08100`, `main.tex`).

## Main declarations

* `Papers.arxiv_2203_08100.japaneseBracket`, `Papers.arxiv_2203_08100.japaneseBracket_def`,
  `Papers.arxiv_2203_08100.japaneseBracket_eq_sqrt`,
  `Papers.arxiv_2203_08100.japaneseBracket_pos`,
  `Papers.arxiv_2203_08100.one_le_japaneseBracket`,
  `Papers.arxiv_2203_08100.abs_le_japaneseBracket`,
  `Papers.arxiv_2203_08100.japaneseBracket_rpow_pos`,
  `Papers.arxiv_2203_08100.japaneseBracket_rpow_nonneg`,
  `Papers.arxiv_2203_08100.japaneseBracket_rpow_neg_le_one`,
  `Papers.arxiv_2203_08100.japaneseBracket_rpow_le_of_le`,
  `Papers.arxiv_2203_08100.japaneseBracket_sub_le`,
  `Papers.arxiv_2203_08100.japaneseBracket_rpow_le_two_mul`,
  `Papers.arxiv_2203_08100.contDiff_japaneseBracket`,
  `Papers.arxiv_2203_08100.hasDerivAt_japaneseBracket`: Japanese bracket `⟨x⟩ = (1 + x^2)^(1/2)`
  and
  weighted estimates.
* `Papers.arxiv_2203_08100.gammaExp`, `Papers.arxiv_2203_08100.gammaExp_def`,
  `Papers.arxiv_2203_08100.gammaExp_of_one_le`, `Papers.arxiv_2203_08100.gammaExp_of_lt_one`,
  `Papers.arxiv_2203_08100.gammaExp_nonneg`, `Papers.arxiv_2203_08100.gammaExp_le_left`,
  `Papers.arxiv_2203_08100.mul_add_gammaExp_le`,
  `Papers.arxiv_2203_08100.three_mul_sub_add_gammaExp`,
  `Papers.arxiv_2203_08100.two_mul_sub_add_gammaExp`: decay exponent `γ(a, α)` and algebraic
  inequalities.
* `Papers.arxiv_2203_08100.timeDeriv`, `Papers.arxiv_2203_08100.spaceDeriv`,
  `Papers.arxiv_2203_08100.uniqueDiffOn_slab`,
  `Papers.arxiv_2203_08100.ContDiffOn.hasDerivWithinAt_timeDeriv`,
  `Papers.arxiv_2203_08100.ContDiffOn.timeDeriv_eq_fderivWithin`,
  `Papers.arxiv_2203_08100.ContDiffOn.hasDerivAt_spaceDeriv`,
  `Papers.arxiv_2203_08100.ContDiffOn.spaceDeriv_eq_fderivWithin`,
  `Papers.arxiv_2203_08100.ContDiffOn.timeDeriv_contDiffOn`,
  `Papers.arxiv_2203_08100.ContDiffOn.spaceDeriv_contDiffOn`,
  `Papers.arxiv_2203_08100.contDiffOn_one_of_partials`,
  `Papers.arxiv_2203_08100.contDiffOn_one_of_partials_interior`,
  `Papers.arxiv_2203_08100.contDiffOn_two_of_partials`,
  `Papers.arxiv_2203_08100.timeDeriv_spaceDeriv_comm`,
  `Papers.arxiv_2203_08100.IsCb`, `Papers.arxiv_2203_08100.IsC1b`: partial derivatives and
  regularity criteria on
  closed time slabs `[0, T] × ℝ` and `ℝ`.
* `Papers.arxiv_2203_08100.IsWaveCauchySol`, `Papers.arxiv_2203_08100.riemannR`,
  `Papers.arxiv_2203_08100.riemannS`,
  `Papers.arxiv_2203_08100.nonlinN1`, `Papers.arxiv_2203_08100.nonlinN2`,
  `Papers.arxiv_2203_08100.linTermL`,
  `Papers.arxiv_2203_08100.IsRiemannTransportSol`,
  `Papers.arxiv_2203_08100.isRiemannTransportSol_of_isWaveCauchySol`,
  `Papers.arxiv_2203_08100.isWaveCauchySol_of_isRiemannTransportSol`,
  `Papers.arxiv_2203_08100.repaired_fs_c_identity`: Cauchy problem, Riemann invariants, transport
  system,
  and equivalence theorems.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 180–200, 246: `japaneseBracket`, `gammaExp`, exponent inequalities.
  * Lines 238–241: `IsCb`, `IsC1b`, slab partial derivatives `timeDeriv` and `spaceDeriv`.
  * Lines 97–100, 260–286, 823–854: `IsWaveCauchySol`, `riemannR`, `riemannS`, `nonlinN1`,
    `nonlinN2`, `linTermL`, `IsRiemannTransportSol`, equivalence theorems.
  * Lines 880–904: `repaired_fs_c_identity` for generalized wave speed `c(u)`.

## Formalization Notes

* In `main.tex` lines 897–904, the generalized transport system for `R = u_t + c(u) u_x`,
  `S = u_t - c(u) u_x` writes `u^a` instead of `c(u)` on the left-hand side and swaps/negates
  the quadratic factors to `RS - S^2` and `RS - R^2`. The repaired identities are formalized in
  `Papers.arxiv_2203_08100.repaired_fs_c_identity`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Japanese Bracket and Decay Exponent `γ(a, α)` -/

section JapaneseBracket

/-- Japanese bracket `⟨x⟩ = (1 + x ^ 2) ^ (1 / 2 : ℝ)`. -/
noncomputable def japaneseBracket (x : ℝ) : ℝ := (1 + x ^ 2) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `japaneseBracket`. -/
theorem japaneseBracket_def (x : ℝ) :
    japaneseBracket x = (1 + x ^ 2) ^ (1 / 2 : ℝ) := by rw [japaneseBracket]
/-- The Japanese bracket equals `√(1 + x ^ 2)`. -/
theorem japaneseBracket_eq_sqrt (x : ℝ) :
    japaneseBracket x = √(1 + x ^ 2) := by rw [japaneseBracket_def, Real.sqrt_eq_rpow]
/-- The Japanese bracket is strictly positive everywhere. -/
theorem japaneseBracket_pos (x : ℝ) : 0 < japaneseBracket x := by
  rw [japaneseBracket_def]; positivity
/-- The Japanese bracket is bounded below by `1`. -/
theorem one_le_japaneseBracket (x : ℝ) : 1 ≤ japaneseBracket x := by
  rw [japaneseBracket_eq_sqrt]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
/-- Absolute value is bounded above by the Japanese bracket. -/
theorem abs_le_japaneseBracket (x : ℝ) : |x| ≤ japaneseBracket x := by
  rw [japaneseBracket_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
/-- Real powers of the Japanese bracket are strictly positive. -/
theorem japaneseBracket_rpow_pos (x p : ℝ) : 0 < japaneseBracket x ^ p :=
  Real.rpow_pos_of_pos (japaneseBracket_pos x) p
/-- Real powers of the Japanese bracket are nonnegative. -/
theorem japaneseBracket_rpow_nonneg (x p : ℝ) : 0 ≤ japaneseBracket x ^ p :=
  (japaneseBracket_rpow_pos x p).le
/-- Negative real powers of the Japanese bracket are at most `1`. -/
theorem japaneseBracket_rpow_neg_le_one (x : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    japaneseBracket x ^ (-p) ≤ 1 := by
  rw [Real.rpow_neg (japaneseBracket_pos x).le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_japaneseBracket x) hp)
/-- Antitonicity of negative powers of the Japanese bracket in the exponent. -/
theorem japaneseBracket_rpow_le_of_le (x : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    japaneseBracket x ^ (-q) ≤ japaneseBracket x ^ (-p) :=
  Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (neg_le_neg hpq)
/-- Peetre's inequality for the Japanese bracket: `⟨x⟩ ≤ (1 + |x - y|) * ⟨y⟩`. -/
theorem japaneseBracket_sub_le (x y : ℝ) :
    japaneseBracket x ≤ (1 + |x - y|) * japaneseBracket y := by
  rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt,
    ← Real.sqrt_sq (by positivity : 0 ≤ 1 + |x - y|), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have habs : |x| ≤ |y| + |x - y| := by
    calc |x| = |(x - y) + y| := by ring_nf
      _ ≤ |x - y| + |y| := abs_add_le _ _
      _ = |y| + |x - y| := add_comm _ _
  have hsq : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) habs 2
  have h2y : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (1 - |y|)]
  have hcross : 2 * |y| * |x - y| ≤ 2 * |x - y| * (1 + y ^ 2) := by
    nlinarith [abs_nonneg (x - y), sq_nonneg y]
  calc 1 + x ^ 2 ≤ 1 + (|y| + |x - y|) ^ 2 := by linarith
    _ = 1 + y ^ 2 + 2 * |y| * |x - y| + |x - y| ^ 2 := by rw [add_sq, sq_abs]; ring
    _ ≤ 1 + y ^ 2 + 2 * |x - y| * (1 + y ^ 2) + |x - y| ^ 2 * (1 + y ^ 2) := by
      nlinarith [sq_nonneg (x - y), sq_nonneg y]
    _ = (1 + |x - y|) ^ 2 * (1 + y ^ 2) := by ring
/-- Weighted comparison of Japanese brackets under `(1 + |x - y|) ^ p ≤ 2`. -/
theorem japaneseBracket_rpow_le_two_mul {x y p : ℝ} (hp : 0 ≤ p)
    (hxy : (1 + |x - y|) ^ p ≤ 2) :
    japaneseBracket x ^ p ≤ 2 * japaneseBracket y ^ p ∧
      japaneseBracket y ^ (-p) ≤ 2 * japaneseBracket x ^ (-p) := by
  have hx := japaneseBracket_rpow_pos x p
  have hy := japaneseBracket_rpow_pos y p
  have hbase : japaneseBracket x ^ p ≤ 2 * japaneseBracket y ^ p := by
    calc japaneseBracket x ^ p
        ≤ ((1 + |x - y|) * japaneseBracket y) ^ p :=
          Real.rpow_le_rpow (japaneseBracket_pos x).le (japaneseBracket_sub_le x y) hp
      _ = (1 + |x - y|) ^ p * japaneseBracket y ^ p :=
          Real.mul_rpow (by positivity) (japaneseBracket_pos y).le
      _ ≤ 2 * japaneseBracket y ^ p :=
          mul_le_mul_of_nonneg_right hxy (japaneseBracket_rpow_nonneg y p)
  refine ⟨hbase, ?_⟩
  rw [Real.rpow_neg (japaneseBracket_pos y).le, Real.rpow_neg (japaneseBracket_pos x).le,
    inv_le_comm₀ hy (by positivity)]
  calc (2 * (japaneseBracket x ^ p)⁻¹)⁻¹ = japaneseBracket x ^ p / 2 := by field_simp
    _ ≤ (2 * japaneseBracket y ^ p) / 2 := by linarith
    _ = japaneseBracket y ^ p := by ring
/-- Smoothness of the Japanese bracket of any order. -/
theorem contDiff_japaneseBracket {n : ℕ∞ω} : ContDiff ℝ n japaneseBracket := by
  have hfun : japaneseBracket = fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 2 : ℝ) :=
    funext japaneseBracket_def
  rw [hfun]
  exact (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne (fun _ ↦ by positivity)

/-- Derivative of the Japanese bracket: `d/dx ⟨x⟩ = x / ⟨x⟩`. -/
theorem hasDerivAt_japaneseBracket (x : ℝ) :
    HasDerivAt japaneseBracket (x / japaneseBracket x) x := by
  have hfun : japaneseBracket = fun t : ℝ ↦ √(1 + t ^ 2) := funext japaneseBracket_eq_sqrt
  rw [hfun]; dsimp only
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x) using 1
    ring
  convert hinner.sqrt (by positivity) using 1
  field_simp

end JapaneseBracket

section GammaExponent

/-- Decay exponent `γ(a, α)` from `main.tex`: `0` for `a ≥ 1` and `(1 - a) * α` otherwise. -/
noncomputable def gammaExp (a α : ℝ) : ℝ := if 1 ≤ a then 0 else (1 - a) * α

/-- Definitional unfolding of `gammaExp`. -/
theorem gammaExp_def (a α : ℝ) :
    gammaExp a α = if 1 ≤ a then 0 else (1 - a) * α := by rw [gammaExp]

@[simp]
theorem gammaExp_of_one_le {a : ℝ} (ha : 1 ≤ a) (α : ℝ) : gammaExp a α = 0 := by
  rw [gammaExp_def]; exact ite_eq_left_iff.mpr fun h ↦ (h ha).elim

@[simp]
theorem gammaExp_of_lt_one {a : ℝ} (ha : a < 1) (α : ℝ) : gammaExp a α = (1 - a) * α := by
  rw [gammaExp_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt ha h).elim

/-- Nonnegativity of `gammaExp a α` for `0 ≤ α`. -/
theorem gammaExp_nonneg {a α : ℝ} (hα : 0 ≤ α) : 0 ≤ gammaExp a α := by
  rcases le_or_gt 1 a with ha | ha
  · simp [ha]
  · simp [ha]; nlinarith

/-- Upper bound `gammaExp a α ≤ α` for `0 ≤ a` and `0 ≤ α`. -/
theorem gammaExp_le_left {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) : gammaExp a α ≤ α := by
  rcases le_or_gt 1 a with ha1 | ha1
  · simp [ha1, hα]
  · simp [ha1]; nlinarith

/-- Key exponent balance `a * α + gammaExp a α ≤ β` when `0 ≤ a`, `0 ≤ α`, `α ≤ β`, `a * α ≤ β`. -/
theorem mul_add_gammaExp_le {a α β : ℝ} (ha0 : 0 ≤ a) (hα0 : 0 ≤ α)
    (hαβ : α ≤ β) (haβ : a * α ≤ β) : a * α + gammaExp a α ≤ β := by
  have hnonneg : 0 ≤ a * α + gammaExp a α :=
    add_nonneg (mul_nonneg ha0 hα0) (gammaExp_nonneg hα0)
  rcases le_or_gt 1 a with ha | ha
  · simpa [ha, hnonneg] using haβ
  · simp only [gammaExp_of_lt_one ha]; linarith
/-- Three-factor decay inequality `(2 + a) * α - 3 * β ≤ -gammaExp a α`. -/
theorem three_mul_sub_add_gammaExp {a α β : ℝ} (ha0 : 0 ≤ a) (hα0 : 0 ≤ α)
    (hαβ : α ≤ β) (haβ : a * α ≤ β) : (2 + a) * α - 3 * β ≤ -gammaExp a α := by
  linarith [mul_add_gammaExp_le ha0 hα0 hαβ haβ]
/-- Two-factor decay inequality `(1 + a) * α - 2 * β ≤ -gammaExp a α`. -/
theorem two_mul_sub_add_gammaExp {a α β : ℝ} (ha0 : 0 ≤ a) (hα0 : 0 ≤ α)
    (hαβ : α ≤ β) (haβ : a * α ≤ β) : (1 + a) * α - 2 * β ≤ -gammaExp a α := by
  linarith [mul_add_gammaExp_le ha0 hα0 hαβ haβ]
end GammaExponent

/-! ### 2. Slab Partial Derivatives and Regularity Criteria -/

section SlabCalculus

/-- Time partial derivative of `f : ℝ × ℝ → ℝ` on `[0, T] × ℝ` along the first coordinate. -/
noncomputable def timeDeriv (T : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1

/-- Space partial derivative of `f : ℝ × ℝ → ℝ` along the second coordinate. -/
noncomputable def spaceDeriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (p.1, y)) p.2

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def (T : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    timeDeriv T f p = derivWithin (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1 := by rw [timeDeriv]

/-- Definitional unfolding of `spaceDeriv`. -/
theorem spaceDeriv_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    spaceDeriv f p = deriv (fun y ↦ f (p.1, y)) p.2 := by rw [spaceDeriv]

/-- Congruence of `timeDeriv` for functions agreeing on `[0, T] × ℝ`. -/
theorem timeDeriv_congrOn {T : ℝ} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : EqOn f g (Set.Icc 0 T ×ˢ Set.univ)) (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) :
    timeDeriv T f p = timeDeriv T g p := by
  simp only [timeDeriv_def]
  exact derivWithin_congr (fun s hs ↦ h ⟨hs, mem_univ _⟩) (h hp)

/-- Congruence of `spaceDeriv` for functions agreeing on `[0, T] × ℝ`. -/
theorem spaceDeriv_congrOn {T : ℝ} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : EqOn f g (Set.Icc 0 T ×ˢ Set.univ)) (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) :
    spaceDeriv f p = spaceDeriv g p := by
  have heq : (fun y ↦ f (p.1, y)) = (fun y ↦ g (p.1, y)) :=
    funext fun y ↦ h ⟨hp.1, mem_univ y⟩
  simp [spaceDeriv_def, heq]

/-- On the open interior `(0, T) × ℝ`, `timeDeriv` agrees with `partialFst`. -/
theorem timeDeriv_eq_partialFst {T : ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo 0 T ×ˢ Set.univ) : timeDeriv T f p = partialFst f p := by
  rw [timeDeriv_def, partialFst_def, derivWithin_of_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)]

/-- `spaceDeriv` equals `partialSnd` everywhere. -/
theorem spaceDeriv_eq_partialSnd (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    spaceDeriv f p = partialSnd f p := by rw [spaceDeriv_def, partialSnd_def]

/-- A closed time slab `[0, T] × ℝ` with `0 < T` has unique derivatives everywhere. -/
theorem uniqueDiffOn_slab {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc hT) uniqueDiffOn_univ

/-- Time derivative of a constant function vanishes everywhere. -/
theorem timeDeriv_const (T c : ℝ) (p : ℝ × ℝ) : timeDeriv T (fun _ ↦ c) p = 0 := by
  simp [timeDeriv_def]
/-- Time derivative of a negation. -/
theorem timeDeriv_neg (T : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    timeDeriv T (fun q ↦ -f q) p = -timeDeriv T f p := by
  rw [timeDeriv_def, timeDeriv_def]
  exact derivWithin.neg (f := fun s ↦ f (s, p.2))
/-- Time derivative of a constant multiple. -/
theorem timeDeriv_const_mul (T c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    timeDeriv T (fun q ↦ c * f q) p = c * timeDeriv T f p := by
  simpa [timeDeriv_def, smul_eq_mul] using
    derivWithin_fun_const_smul_field c (fun s ↦ f (s, p.2)) (s := Set.Icc 0 T) (x := p.1)
/-- Time derivative of a sum on `[0, T] × ℝ`. -/
theorem timeDeriv_add {T : ℝ} (hT : 0 < T) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ)
    (hf : DifferentiableWithinAt ℝ (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1)
    (hg : DifferentiableWithinAt ℝ (fun s ↦ g (s, p.2)) (Set.Icc 0 T) p.1) :
    timeDeriv T (fun q ↦ f q + g q) p = timeDeriv T f p + timeDeriv T g p := by
  rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
  exact (hf.hasDerivWithinAt.fun_add hg.hasDerivWithinAt).derivWithin
    ((uniqueDiffOn_Icc hT) _ hp.1)
/-- Time derivative of a difference on `[0, T] × ℝ`. -/
theorem timeDeriv_sub {T : ℝ} (hT : 0 < T) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ)
    (hf : DifferentiableWithinAt ℝ (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1)
    (hg : DifferentiableWithinAt ℝ (fun s ↦ g (s, p.2)) (Set.Icc 0 T) p.1) :
    timeDeriv T (fun q ↦ f q - g q) p = timeDeriv T f p - timeDeriv T g p := by
  rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
  exact (hf.hasDerivWithinAt.fun_sub hg.hasDerivWithinAt).derivWithin
    ((uniqueDiffOn_Icc hT) _ hp.1)
/-- Product rule for `timeDeriv` on `[0, T] × ℝ`. -/
theorem timeDeriv_mul {T : ℝ} (hT : 0 < T) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ)
    (hf : DifferentiableWithinAt ℝ (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1)
    (hg : DifferentiableWithinAt ℝ (fun s ↦ g (s, p.2)) (Set.Icc 0 T) p.1) :
    timeDeriv T (fun q ↦ f q * g q) p = timeDeriv T f p * g p + f p * timeDeriv T g p := by
  rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
  exact (hf.hasDerivWithinAt.fun_mul hg.hasDerivWithinAt).derivWithin
    ((uniqueDiffOn_Icc hT) _ hp.1)
/-- Quotient rule for `timeDeriv` on `[0, T] × ℝ`. -/
theorem timeDeriv_div {T : ℝ} (hT : 0 < T) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ)
    (hf : DifferentiableWithinAt ℝ (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1)
    (hg : DifferentiableWithinAt ℝ (fun s ↦ g (s, p.2)) (Set.Icc 0 T) p.1)
    (hg0 : g p ≠ 0) :
    timeDeriv T (fun q ↦ f q / g q) p =
      (timeDeriv T f p * g p - f p * timeDeriv T g p) / g p ^ 2 := by
  rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
  exact (hf.hasDerivWithinAt.fun_div hg.hasDerivWithinAt hg0).derivWithin
    ((uniqueDiffOn_Icc hT) _ hp.1)
/-- Real power rule for `timeDeriv` of a positive function on `[0, T] × ℝ`. -/
theorem timeDeriv_rpow_pos {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (r : ℝ)
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) (hfpos : 0 < f p)
    (hf : DifferentiableWithinAt ℝ (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1) :
    timeDeriv T (fun q ↦ f q ^ r) p = r * f p ^ (r - 1) * timeDeriv T f p := by
  rw [timeDeriv_def, timeDeriv_def]
  have hcomp : HasDerivWithinAt (fun s ↦ f (s, p.2) ^ r)
      (r * f p ^ (r - 1) * derivWithin (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1)
      (Set.Icc 0 T) p.1 := by
    simpa [Function.comp_def, mul_comm, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := r) (x := f p) (Or.inl hfpos.ne')).comp_hasDerivWithinAt
        p.1 hf.hasDerivWithinAt
  exact hcomp.derivWithin ((uniqueDiffOn_Icc hT) _ hp.1)
/-- Chain rule for `timeDeriv` of a scalar post-composition `g ∘ f` on `[0, T] × ℝ`. -/
theorem timeDeriv_comp {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) (hg : DifferentiableAt ℝ g (f p))
    (hf : DifferentiableWithinAt ℝ (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1) :
    timeDeriv T (fun q ↦ g (f q)) p = deriv g (f p) * timeDeriv T f p := by
  rw [timeDeriv_def, timeDeriv_def]
  exact (hg.hasDerivAt.comp_hasDerivWithinAt p.1 hf.hasDerivWithinAt).derivWithin
    ((uniqueDiffOn_Icc hT) _ hp.1)
/-- Space derivative of a constant function vanishes. -/
theorem spaceDeriv_const (c : ℝ) (p : ℝ × ℝ) : spaceDeriv (fun _ ↦ c) p = 0 := by
  simp [spaceDeriv_def]
/-- Space derivative of a negation. -/
theorem spaceDeriv_neg (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    spaceDeriv (fun q ↦ -f q) p = -spaceDeriv f p := by simp [spaceDeriv_def]
/-- Space derivative of a constant multiple. -/
theorem spaceDeriv_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    spaceDeriv (fun q ↦ c * f q) p = c * spaceDeriv f p := by simp [spaceDeriv_def]
/-- Space derivative of a sum. -/
theorem spaceDeriv_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2)
    (hg : DifferentiableAt ℝ (fun y ↦ g (p.1, y)) p.2) :
    spaceDeriv (fun q ↦ f q + g q) p = spaceDeriv f p + spaceDeriv g p := by
  simpa [spaceDeriv_def] using deriv_fun_add hf hg
/-- Space derivative of a difference. -/
theorem spaceDeriv_sub {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2)
    (hg : DifferentiableAt ℝ (fun y ↦ g (p.1, y)) p.2) :
    spaceDeriv (fun q ↦ f q - g q) p = spaceDeriv f p - spaceDeriv g p := by
  simpa [spaceDeriv_def] using deriv_fun_sub hf hg
/-- Product rule for `spaceDeriv`. -/
theorem spaceDeriv_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2)
    (hg : DifferentiableAt ℝ (fun y ↦ g (p.1, y)) p.2) :
    spaceDeriv (fun q ↦ f q * g q) p = spaceDeriv f p * g p + f p * spaceDeriv g p := by
  simpa [spaceDeriv_def] using deriv_fun_mul hf hg
/-- Quotient rule for `spaceDeriv`. -/
theorem spaceDeriv_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2)
    (hg : DifferentiableAt ℝ (fun y ↦ g (p.1, y)) p.2) (hg0 : g p ≠ 0) :
    spaceDeriv (fun q ↦ f q / g q) p =
      (spaceDeriv f p * g p - f p * spaceDeriv g p) / g p ^ 2 := by
  simpa [spaceDeriv_def] using deriv_fun_div hf hg hg0
/-- Real power rule for `spaceDeriv` of a positive function. -/
theorem spaceDeriv_rpow_pos {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (r : ℝ)
    (hfpos : 0 < f p) (hf : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2) :
    spaceDeriv (fun q ↦ f q ^ r) p = r * f p ^ (r - 1) * spaceDeriv f p := by
  rw [spaceDeriv_def, spaceDeriv_def]
  have hcomp : HasDerivAt (fun y ↦ f (p.1, y) ^ r)
      (r * f p ^ (r - 1) * deriv (fun y ↦ f (p.1, y)) p.2) p.2 := by
    simpa [Function.comp_def, mul_comm, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := r) (x := f p) (Or.inl hfpos.ne')).comp p.2 hf.hasDerivAt
  exact hcomp.deriv
/-- Chain rule for `spaceDeriv` of a scalar post-composition `g ∘ f`. -/
theorem spaceDeriv_comp {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (f p))
    (hf : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2) :
    spaceDeriv (fun q ↦ g (f q)) p = deriv g (f p) * spaceDeriv f p := by
  rw [spaceDeriv_def, spaceDeriv_def]; exact deriv_comp p.2 hg hf

private lemma hasDerivWithinAt_slab_time {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) {t x : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ f (s, x))
      (fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ) (t, x) (1, 0)) (Set.Icc 0 T) t := by
  have hfd :=
    (hf.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s ↦ (s, x)) (1, 0) (Set.Icc 0 T) t :=
    (hasDerivWithinAt_id t (Set.Icc 0 T)).prodMk (hasDerivWithinAt_const t (Set.Icc 0 T) x)
  have hmaps : MapsTo (fun s ↦ (s, x)) (Set.Icc 0 T) (Set.Icc 0 T ×ˢ Set.univ) :=
    fun s hs ↦ ⟨hs, mem_univ x⟩
  exact hfd.comp_hasDerivWithinAt t hline hmaps

private lemma hasDerivAt_slab_space {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) {t x : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ f (t, y))
      (fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ) (t, x) (0, 1)) x := by
  rw [← hasDerivWithinAt_univ]
  have hfd :=
    (hf.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hline : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact hfd.comp_hasDerivWithinAt x hline.hasDerivWithinAt (fun y _ ↦ ⟨ht, mem_univ y⟩)

/-- On `[0, T] × ℝ` (`0 < T`), `timeDeriv T f (t, x)` of a `C¹` function equals the directional
Fréchet derivative at `(1, 0)`. -/
theorem ContDiffOn.timeDeriv_eq_fderivWithin {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) (hT : 0 < T)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) :
    timeDeriv T f (t, x) = fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ) (t, x) (1, 0) := by
  rw [timeDeriv_def]
  exact (hasDerivWithinAt_slab_time hf ht).derivWithin ((uniqueDiffOn_Icc hT) t ht)
/-- On `[0, T] × ℝ` (`0 < T`), a `C¹` function has within-interval time derivative `timeDeriv T f`
along `s ↦ (s, x)`. -/
theorem ContDiffOn.hasDerivWithinAt_timeDeriv {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) (hT : 0 < T)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ f (s, x)) (timeDeriv T f (t, x)) (Set.Icc 0 T) t := by
  rw [ContDiffOn.timeDeriv_eq_fderivWithin hf hT ht]; exact hasDerivWithinAt_slab_time hf ht
/-- On `[0, T] × ℝ`, `spaceDeriv f (t, x)` of a `C¹` function equals the directional Fréchet
derivative at `(0, 1)`. -/
theorem ContDiffOn.spaceDeriv_eq_fderivWithin {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) {t x : ℝ} (ht : t ∈ Set.Icc 0 T) :
    spaceDeriv f (t, x) = fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ) (t, x) (0, 1) := by
  rw [spaceDeriv_def]; exact (hasDerivAt_slab_space hf ht).deriv
/-- On `[0, T] × ℝ`, a `C¹` function has spatial slice derivative `spaceDeriv f (t, x)` along
`y ↦ (t, y)`. -/
theorem ContDiffOn.hasDerivAt_spaceDeriv {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) {t x : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ f (t, y)) (spaceDeriv f (t, x)) x := by
  rw [ContDiffOn.spaceDeriv_eq_fderivWithin hf ht]; exact hasDerivAt_slab_space hf ht
/-- A `C^(m + 1)` function on `[0, T] × ℝ` (`0 < T`) has `C^m` time derivative `timeDeriv T f`
on `[0, T] × ℝ`. -/
theorem ContDiffOn.timeDeriv_contDiffOn {T : ℝ} {m : ℕ∞} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ∞) f (Set.Icc 0 T ×ˢ Set.univ)) (hT : 0 < T) :
    ContDiffOn ℝ m (timeDeriv T f) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hm1 : (1 : ℕ∞ω) ≤ ((m + 1 : ℕ∞) : ℕ∞ω) := by
    exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)
  have hcd := hf; rw [WithTop.coe_add, WithTop.coe_one] at hcd
  have hfd := ((contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)).mp hcd).2.2
  exact (hfd.clm_apply contDiffOn_const).congr fun p hp ↦
    ContDiffOn.timeDeriv_eq_fderivWithin (hf.of_le hm1) hT hp.1
/-- A `C^(m + 1)` function on `[0, T] × ℝ` (`0 < T`) has `C^m` space derivative `spaceDeriv f`
on `[0, T] × ℝ`. -/
theorem ContDiffOn.spaceDeriv_contDiffOn {T : ℝ} {m : ℕ∞} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ∞) f (Set.Icc 0 T ×ˢ Set.univ)) (hT : 0 < T) :
    ContDiffOn ℝ m (spaceDeriv f) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hm1 : (1 : ℕ∞ω) ≤ ((m + 1 : ℕ∞) : ℕ∞ω) := by
    exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)
  have hcd := hf; rw [WithTop.coe_add, WithTop.coe_one] at hcd
  have hfd := ((contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)).mp hcd).2.2
  exact (hfd.clm_apply contDiffOn_const).congr fun p hp ↦
    ContDiffOn.spaceDeriv_eq_fderivWithin (hf.of_le hm1) hp.1
/-- Criterion for `C¹` regularity on `[0, T] × ℝ` (`0 < T`) from continuous partial derivatives. -/
theorem contDiffOn_one_of_partials {T : ℝ} (hT : 0 < T) {f ft fx : ℝ × ℝ → ℝ}
    (hft_cont : ContinuousOn ft (Set.Icc 0 T ×ˢ Set.univ))
    (hfx_cont : ContinuousOn fx (Set.Icc 0 T ×ˢ Set.univ))
    (hft_deriv : ∀ t ∈ Set.Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s ↦ f (s, x)) (ft (t, x)) (Set.Icc 0 T) t)
    (hfx_deriv : ∀ t ∈ Set.Icc 0 T, ∀ x,
      HasDerivAt (fun y ↦ f (t, y)) (fx (t, x)) x) :
    ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ) := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + fx p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
      HasFDerivWithinAt f (L p) (Set.Icc 0 T ×ˢ Set.univ) p := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
      (hfx_cont (t, x) ⟨ht, mem_univ x⟩ (Metric.ball_mem_nhds (fx (t, x)) (half_pos hε)))
    have hft_o := hasDerivWithinAt_iff_isLittleO.mp (hft_deriv t ht x)
    rw [Asymptotics.isLittleO_iff] at hft_o
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp (hft_o (half_pos hε))
    refine Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨t', x'⟩ ⟨hdist, ht', _⟩
    have hdist1 : dist (t', x') (t, x) < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist2 : dist t' t < δ₂ :=
      lt_of_le_of_lt (by simp [Prod.dist_eq]) (lt_of_lt_of_le hdist (min_le_right _ _))
    have hterm1 : ‖f (t', x') - f (t', x) - fx (t, x) * (x' - x)‖ ≤ (ε / 2) * |x' - x| := by
      let g : ℝ → ℝ := fun y ↦ f (t', y) - fx (t, x) * y
      have hg_hasDeriv : ∀ y, HasDerivAt g (fx (t', y) - fx (t, x)) y := fun y ↦ by
        have hlin : HasDerivAt (fun z : ℝ ↦ fx (t, x) * z) (fx (t, x)) y := by
          simpa using (hasDerivAt_id y).const_mul (fx (t, x))
        exact (hfx_deriv t' ht' y).fun_sub hlin
      have hg_deriv : ∀ y ∈ Set.uIcc x x', ‖deriv g y‖ ≤ ε / 2 := by
        intro y hy; rw [(hg_hasDeriv y).deriv]
        have hyx : dist y x ≤ dist x' x := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total x x' with hxx' | hxx'
          · rw [Set.uIcc_of_le hxx'] at hy; rw [abs_of_nonneg (sub_nonneg.mpr hxx')]
            exact abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
          · rw [Set.uIcc_of_ge hxx'] at hy; rw [abs_of_nonpos (sub_nonpos.mpr hxx')]
            exact abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
        have hdy : dist (t', y) (t, x) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_le_of_lt (by simp [Prod.dist_eq]) hdist1,
            lt_of_le_of_lt hyx (lt_of_le_of_lt (by simp [Prod.dist_eq]) hdist1)⟩
        simpa [Real.dist_eq] using (Metric.mem_ball.mp (hball₁ ⟨hdy, ht', mem_univ y⟩)).le
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ (hg_hasDeriv y).differentiableAt) hg_deriv
        (convex_uIcc x x') Set.left_mem_uIcc Set.right_mem_uIcc
      have hge : g x' - g x = f (t', x') - f (t', x) - fx (t, x) * (x' - x) := by simp [g]; ring
      rw [hge, Real.norm_eq_abs] at hmv; simpa [Real.norm_eq_abs] using hmv
    have hterm2 : ‖f (t', x) - f (t, x) - ft (t, x) * (t' - t)‖ ≤ (ε / 2) * |t' - t| := by
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hball₂ ⟨hdist2, ht'⟩
    have hnx : |x' - x| ≤ ‖(t', x') - (t, x)‖ := by simp [Real.norm_eq_abs]
    have hnt : |t' - t| ≤ ‖(t', x') - (t, x)‖ := by simp [Real.norm_eq_abs]
    have hsum_eq : f (t', x') - f (t, x) - L (t, x) ((t', x') - (t, x)) =
        (f (t', x') - f (t', x) - fx (t, x) * (x' - x)) +
          (f (t', x) - f (t, x) - ft (t, x) * (t' - t)) := by
      simp [L, smul_eq_mul]; ring
    calc ‖f (t', x') - f (t, x) - L (t, x) ((t', x') - (t, x))‖
        ≤ ‖f (t', x') - f (t', x) - fx (t, x) * (x' - x)‖ +
            ‖f (t', x) - f (t, x) - ft (t, x) * (t' - t)‖ := by rw [hsum_eq]; exact norm_add_le _ _
      _ ≤ (ε / 2) * |x' - x| + (ε / 2) * |t' - t| := add_le_add hterm1 hterm2
      _ ≤ (ε / 2) * ‖(t', x') - (t, x)‖ + (ε / 2) * ‖(t', x') - (t, x)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hnx (by positivity))
            (mul_le_mul_of_nonneg_left hnt (by positivity))
      _ = ε * ‖(t', x') - (t, x)‖ := by ring
  have hL_cont : ContinuousOn L (Set.Icc 0 T ×ˢ Set.univ) :=
    (hft_cont.smul continuousOn_const).add (hfx_cont.smul continuousOn_const)
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by simp]
  exact (contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)).mpr
    ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt, fun h ↦ absurd h (by simp),
      contDiffOn_zero.mpr (hL_cont.congr fun p hp ↦
        (hfd p hp).fderivWithin ((uniqueDiffOn_slab hT) p hp))⟩
/-- Variant of `contDiffOn_one_of_partials` requiring time differentiability only on `(0, T)`. -/
theorem contDiffOn_one_of_partials_interior {T : ℝ} (hT : 0 < T) {f ft fx : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T ×ˢ Set.univ))
    (hft_cont : ContinuousOn ft (Set.Icc 0 T ×ˢ Set.univ))
    (hfx_cont : ContinuousOn fx (Set.Icc 0 T ×ˢ Set.univ))
    (hft_deriv : ∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ f (s, x)) (ft (t, x)) t)
    (hfx_deriv : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun y ↦ f (t, y)) (fx (t, x)) x) :
    ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ) := by
  refine contDiffOn_one_of_partials hT hft_cont hfx_cont (fun t ht x ↦ ?_) hfx_deriv
  exact TauCeti.hasDerivWithinAt_Icc_of_continuousOn
    (hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩)
    (hft_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩)
    (fun s hs ↦ hft_deriv s hs x) ht
/-- Criterion for `C²` regularity on `[0, T] × ℝ` (`0 < T`): `f`, `timeDeriv T f`, and
`spaceDeriv f` are all `C¹` on `[0, T] × ℝ`. -/
theorem contDiffOn_two_of_partials {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ))
    (hft : ContDiffOn ℝ 1 (timeDeriv T f) (Set.Icc 0 T ×ˢ Set.univ))
    (hfx : ContDiffOn ℝ 1 (spaceDeriv f) (Set.Icc 0 T ×ˢ Set.univ)) :
    ContDiffOn ℝ 2 f (Set.Icc 0 T ×ˢ Set.univ) := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    timeDeriv T f p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      spaceDeriv f p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_cd : ContDiffOn ℝ 1 L (Set.Icc 0 T ×ˢ Set.univ) :=
    (hft.smul contDiffOn_const).add (hfx.smul contDiffOn_const)
  have hfeq : EqOn (fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ)) L (Set.Icc 0 T ×ˢ Set.univ) := by
    intro p hp; apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    have hsplit : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit]
    simp only [map_add, map_smul, smul_eq_mul, L, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_one, mul_zero,
      add_zero, zero_add]
    rw [← ContDiffOn.timeDeriv_eq_fderivWithin hf hT hp.1,
      ← ContDiffOn.spaceDeriv_eq_fderivWithin hf hp.1]
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num]
  exact (contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)).mpr
    ⟨hf.differentiableOn one_ne_zero, fun h ↦ absurd h (by simp), hL_cd.congr hfeq⟩

/-- **Schwarz–Clairaut mixed-partial symmetry** on the closed time slab `[0, T] × ℝ` (`0 < T`). -/
theorem timeDeriv_spaceDeriv_comm {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T ×ˢ Set.univ)) {t x : ℝ} (ht : t ∈ Set.Icc 0 T) :
    timeDeriv T (spaceDeriv f) (t, x) = spaceDeriv (timeDeriv T f) (t, x) := by
  have hp : (t, x) ∈ Set.Icc 0 T ×ˢ Set.univ := ⟨ht, mem_univ x⟩
  have hclo : (t, x) ∈ closure (interior (Set.Icc 0 T ×ˢ (Set.univ : Set ℝ))) := by
    rw [interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
      closure_Ioo hT.ne, closure_univ]; exact hp
  have hsymm : IsSymmSndFDerivWithinAt ℝ f (Set.Icc 0 T ×ˢ Set.univ) (t, x) :=
    (hf (t, x) hp).isSymmSndFDerivWithinAt (by simp) (uniqueDiffOn_slab hT) hclo hp
  have hfd_cd : ContDiffOn ℝ 1 (fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ))
      (Set.Icc 0 T ×ˢ Set.univ) := by
    have hf' := hf; rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num] at hf'
    exact ((contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)).mp hf').2.2
  have hfd_at := (hfd_cd.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt
  have hf1 : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ) := hf.of_le (by norm_num)
  have hfx_cd := ContDiffOn.spaceDeriv_contDiffOn hf hT (m := 1)
  have hft_cd := ContDiffOn.timeDeriv_contDiffOn hf hT (m := 1)
  have hL_fx : fderivWithin ℝ (spaceDeriv f) (Set.Icc 0 T ×ˢ Set.univ) (t, x) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderivWithin ℝ (fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ))
          (Set.Icc 0 T ×ˢ Set.univ) (t, x)) := by
    have hfx_eq : EqOn (spaceDeriv f)
        (fun q ↦ fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ) q (0, 1))
        (Set.Icc 0 T ×ˢ Set.univ) := fun q hq ↦ ContDiffOn.spaceDeriv_eq_fderivWithin hf1 hq.1
    rw [fderivWithin_congr hfx_eq (hfx_eq hp)]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasFDerivWithinAt
      (t, x) hfd_at).fderivWithin ((uniqueDiffOn_slab hT) (t, x) hp)
  have hL_ft : fderivWithin ℝ (timeDeriv T f) (Set.Icc 0 T ×ˢ Set.univ) (t, x) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderivWithin ℝ (fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ))
          (Set.Icc 0 T ×ˢ Set.univ) (t, x)) := by
    have hft_eq : EqOn (timeDeriv T f)
        (fun q ↦ fderivWithin ℝ f (Set.Icc 0 T ×ˢ Set.univ) q (1, 0))
        (Set.Icc 0 T ×ˢ Set.univ) := fun q hq ↦ ContDiffOn.timeDeriv_eq_fderivWithin hf1 hT hq.1
    rw [fderivWithin_congr hft_eq (hft_eq hp)]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasFDerivWithinAt
      (t, x) hfd_at).fderivWithin ((uniqueDiffOn_slab hT) (t, x) hp)
  rw [ContDiffOn.timeDeriv_eq_fderivWithin hfx_cd hT ht,
    ContDiffOn.spaceDeriv_eq_fderivWithin hft_cd ht, hL_fx, hL_ft]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (1, 0) (0, 1)

/-- Bounded continuous functions `C_b(ℝ)`: continuous and globally bounded. -/
def IsCb (f : ℝ → ℝ) : Prop := Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C
/-- Definitional unfolding of `IsCb`. -/
theorem isCb_def (f : ℝ → ℝ) : IsCb f = (Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C) := by rw [IsCb]
@[simp, grind =]
theorem isCb_iff (f : ℝ → ℝ) : IsCb f ↔ Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C := by rw [isCb_def]
/-- Bounded `C¹` functions `C¹_b(ℝ)`: `ContDiff ℝ 1` with `|f x| + |deriv f x|` globally bounded. -/
def IsC1b (f : ℝ → ℝ) : Prop := ContDiff ℝ 1 f ∧ ∃ C, ∀ x, |f x| + |deriv f x| ≤ C
/-- Definitional unfolding of `IsC1b`. -/
theorem isC1b_def (f : ℝ → ℝ) :
    IsC1b f = (ContDiff ℝ 1 f ∧ ∃ C, ∀ x, |f x| + |deriv f x| ≤ C) := by rw [IsC1b]
@[simp, grind =]
theorem isC1b_iff (f : ℝ → ℝ) :
    IsC1b f ↔ ContDiff ℝ 1 f ∧ ∃ C, ∀ x, |f x| + |deriv f x| ≤ C := by rw [isC1b_def]
end SlabCalculus
/-! ### 3. Quasilinear Wave Cauchy Problem, Riemann Invariants, and Equivalence -/
section WaveAndRiemann
/-- Classical `C²` solution to the 1D quasilinear wave Cauchy problem `\eqref{req}` on
`[0, T] × ℝ`. -/
def IsWaveCauchySol (T a : ℝ) (u₀ u₁ F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 2 u (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p) ∧
  (∀ x, u (0, x) = u₀ x) ∧ (∀ x, timeDeriv T u (0, x) = u₁ x) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x, timeDeriv T (timeDeriv T u) (t, x) =
    spaceDeriv (fun q ↦ u q ^ (2 * a) * spaceDeriv u q) (t, x) + F (u (t, x)) * spaceDeriv u (t, x))
/-- Definitional unfolding of `IsWaveCauchySol`. -/
theorem isWaveCauchySol_def (T a : ℝ) (u₀ u₁ F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsWaveCauchySol T a u₀ u₁ F u =
      (0 < T ∧ ContDiffOn ℝ 2 u (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p) ∧
      (∀ x, u (0, x) = u₀ x) ∧ (∀ x, timeDeriv T u (0, x) = u₁ x) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x, timeDeriv T (timeDeriv T u) (t, x) =
        spaceDeriv (fun q ↦ u q ^ (2 * a) * spaceDeriv u q) (t, x) +
          F (u (t, x)) * spaceDeriv u (t, x))) := by rw [IsWaveCauchySol]
@[simp, grind =]
theorem isWaveCauchySol_iff (T a : ℝ) (u₀ u₁ F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsWaveCauchySol T a u₀ u₁ F u ↔
      0 < T ∧ ContDiffOn ℝ 2 u (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p) ∧
      (∀ x, u (0, x) = u₀ x) ∧ (∀ x, timeDeriv T u (0, x) = u₁ x) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x, timeDeriv T (timeDeriv T u) (t, x) =
        spaceDeriv (fun q ↦ u q ^ (2 * a) * spaceDeriv u q) (t, x) +
          F (u (t, x)) * spaceDeriv u (t, x)) := by rw [isWaveCauchySol_def]
/-- First Riemann invariant `R = ∂_t u + u^a ∂_x u` from `\eqref{ri}`. -/
noncomputable def riemannR (T a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  timeDeriv T u p + u p ^ a * spaceDeriv u p
/-- Definitional unfolding of `riemannR`. -/
theorem riemannR_def (T a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannR T a u p = timeDeriv T u p + u p ^ a * spaceDeriv u p := by rw [riemannR]
/-- Second Riemann invariant `S = ∂_t u - u^a ∂_x u` from `\eqref{ri}`. -/
noncomputable def riemannS (T a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  timeDeriv T u p - u p ^ a * spaceDeriv u p
/-- Definitional unfolding of `riemannS`. -/
theorem riemannS_def (T a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannS T a u p = timeDeriv T u p - u p ^ a * spaceDeriv u p := by rw [riemannS]
/-- Quadratic nonlinearity `N₁(u, R, S) = (a / (2 u)) (R² - R S)` in `\eqref{fs}`. -/
noncomputable def nonlinN1 (a u R S : ℝ) : ℝ := a / (2 * u) * (R ^ 2 - R * S)
/-- Definitional unfolding of `nonlinN1`. -/
theorem nonlinN1_def (a u R S : ℝ) :
    nonlinN1 a u R S = a / (2 * u) * (R ^ 2 - R * S) := by rw [nonlinN1]
/-- Quadratic nonlinearity `N₂(u, R, S) = (a / (2 u)) (S² - R S)` in `\eqref{fs}`. -/
noncomputable def nonlinN2 (a u R S : ℝ) : ℝ := a / (2 * u) * (S ^ 2 - R * S)
/-- Definitional unfolding of `nonlinN2`. -/
theorem nonlinN2_def (a u R S : ℝ) :
    nonlinN2 a u R S = a / (2 * u) * (S ^ 2 - R * S) := by rw [nonlinN2]
/-- Lower-order source term `L(u, R, S) = F(u) (R - S) / (2 u^a)` in `\eqref{fs}`. -/
noncomputable def linTermL (F : ℝ → ℝ) (a u R S : ℝ) : ℝ := F u * (R - S) / (2 * u ^ a)
/-- Definitional unfolding of `linTermL`. -/
theorem linTermL_def (F : ℝ → ℝ) (a u R S : ℝ) :
    linTermL F a u R S = F u * (R - S) / (2 * u ^ a) := by rw [linTermL]
/-- Classical `C¹` solution `(u, R, S)` to the Riemann-invariant transport equations
`\eqref{fs2}`. -/
def IsRiemannTransportSol (T a : ℝ) (F : ℝ → ℝ) (u R S : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) ∧
  ContDiffOn ℝ 1 R (Set.Icc 0 T ×ˢ Set.univ) ∧ ContDiffOn ℝ 1 S (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p) ∧
  (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
    timeDeriv T R p - u p ^ a * spaceDeriv R p =
      nonlinN1 a (u p) (R p) (S p) + linTermL F a (u p) (R p) (S p) ∧
    timeDeriv T S p + u p ^ a * spaceDeriv S p =
      nonlinN2 a (u p) (R p) (S p) + linTermL F a (u p) (R p) (S p))
/-- Definitional unfolding of `IsRiemannTransportSol`. -/
theorem isRiemannTransportSol_def (T a : ℝ) (F : ℝ → ℝ) (u R S : ℝ × ℝ → ℝ) :
    IsRiemannTransportSol T a F u R S =
      (0 < T ∧ ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContDiffOn ℝ 1 R (Set.Icc 0 T ×ˢ Set.univ) ∧ ContDiffOn ℝ 1 S (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p) ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
        timeDeriv T R p - u p ^ a * spaceDeriv R p =
          nonlinN1 a (u p) (R p) (S p) + linTermL F a (u p) (R p) (S p) ∧
        timeDeriv T S p + u p ^ a * spaceDeriv S p =
          nonlinN2 a (u p) (R p) (S p) + linTermL F a (u p) (R p) (S p))) := by
  rw [IsRiemannTransportSol]
@[simp, grind =]
theorem isRiemannTransportSol_iff (T a : ℝ) (F : ℝ → ℝ) (u R S : ℝ × ℝ → ℝ) :
    IsRiemannTransportSol T a F u R S ↔
      0 < T ∧ ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContDiffOn ℝ 1 R (Set.Icc 0 T ×ˢ Set.univ) ∧ ContDiffOn ℝ 1 S (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p) ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
        timeDeriv T R p - u p ^ a * spaceDeriv R p =
          nonlinN1 a (u p) (R p) (S p) + linTermL F a (u p) (R p) (S p) ∧
        timeDeriv T S p + u p ^ a * spaceDeriv S p =
          nonlinN2 a (u p) (R p) (S p) + linTermL F a (u p) (R p) (S p)) := by
  rw [isRiemannTransportSol_def]

private lemma slab_time_diff {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) :
    DifferentiableWithinAt ℝ (fun s ↦ f (s, p.2)) (Set.Icc 0 T) p.1 :=
  (ContDiffOn.hasDerivWithinAt_timeDeriv hf hT hp.1).differentiableWithinAt

private lemma slab_space_diff {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) :
    DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2 :=
  (ContDiffOn.hasDerivAt_spaceDeriv hf hp.1).differentiableAt

private lemma riemann_transport_from_wave_c2 {T : ℝ} (hT : 0 < T) {c F : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 T ×ˢ Set.univ)) (hc : ContDiffOn ℝ 1 c (Set.Ioi 0))
    (hupos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p)
    (hcne : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, c (u p) ≠ 0)
    (hpde : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
      timeDeriv T (timeDeriv T u) p =
        spaceDeriv (fun q ↦ c (u q) ^ 2 * spaceDeriv u q) p + F (u p) * spaceDeriv u p)
    {R S : ℝ × ℝ → ℝ}
    (hR_eq : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, R p = timeDeriv T u p + c (u p) * spaceDeriv u p)
    (hS_eq : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, S p = timeDeriv T u p - c (u p) * spaceDeriv u p)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) :
    timeDeriv T R p - c (u p) * spaceDeriv R p =
      (deriv c (u p) / (2 * c (u p))) * (R p ^ 2 - R p * S p) +
        F (u p) * (R p - S p) / (2 * c (u p)) ∧
    timeDeriv T S p + c (u p) * spaceDeriv S p =
      (deriv c (u p) / (2 * c (u p))) * (S p ^ 2 - R p * S p) +
        F (u p) * (R p - S p) / (2 * c (u p)) := by
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hut1 := ContDiffOn.timeDeriv_contDiffOn hu hT (m := 1)
  have hux1 := ContDiffOn.spaceDeriv_contDiffOn hu hT (m := 1)
  have hcu1 : ContDiffOn ℝ 1 (fun q ↦ c (u q)) (Set.Icc 0 T ×ˢ Set.univ) :=
    hc.comp hu1 (fun q hq ↦ hupos q hq)
  have hcux1 := hcu1.mul hux1
  have hut_td := slab_time_diff hT hut1 hp; have hut_sd := slab_space_diff hut1 hp
  have hux_td := slab_time_diff hT hux1 hp
  have hux_sd := slab_space_diff hux1 hp; have hu_td := slab_time_diff hT hu1 hp
  have hu_sd := slab_space_diff hu1 hp; have hcu_td := slab_time_diff hT hcu1 hp
  have hcu_sd := slab_space_diff hcu1 hp; have hcu2_sd := slab_space_diff (hcu1.pow 2) hp
  have hcux_td := slab_time_diff hT hcux1 hp; have hcux_sd := slab_space_diff hcux1 hp
  have hc_at : DifferentiableAt ℝ c (u p) :=
    (hc.contDiffAt (isOpen_Ioi.mem_nhds (hupos p hp))).differentiableAt one_ne_zero
  have hcu_t_eq : timeDeriv T (fun q ↦ c (u q)) p = deriv c (u p) * timeDeriv T u p :=
    timeDeriv_comp hT hp hc_at hu_td
  have hcu_x_eq : spaceDeriv (fun q ↦ c (u q)) p = deriv c (u p) * spaceDeriv u p :=
    spaceDeriv_comp hc_at hu_sd
  have hcu2_x_eq : spaceDeriv (fun q ↦ c (u q) ^ 2) p =
      2 * c (u p) * deriv c (u p) * spaceDeriv u p := by
    have hpow := (hasDerivAt_pow 2 (c (u p))).comp p.2 hcu_sd.hasDerivAt
    have heq : spaceDeriv (fun q ↦ c (u q) ^ 2) p =
        2 * c (u p) * spaceDeriv (fun q ↦ c (u q)) p := by
      rw [spaceDeriv_def, spaceDeriv_def]
      simpa [Function.comp_def, mul_assoc] using hpow.deriv
    rw [heq, hcu_x_eq]; ring
  have hpde_p : timeDeriv T (timeDeriv T u) p =
      2 * c (u p) * deriv c (u p) * spaceDeriv u p ^ 2 +
        c (u p) ^ 2 * spaceDeriv (spaceDeriv u) p + F (u p) * spaceDeriv u p := by
    have hsp := spaceDeriv_mul (f := fun q ↦ c (u q) ^ 2) (g := spaceDeriv u) hcu2_sd hux_sd
    rw [hcu2_x_eq] at hsp
    have hsp' : spaceDeriv (fun q ↦ c (u q) ^ 2 * spaceDeriv u q) p =
        2 * c (u p) * deriv c (u p) * spaceDeriv u p ^ 2 +
          c (u p) ^ 2 * spaceDeriv (spaceDeriv u) p := by rw [hsp]; ring
    rw [hpde p hp, hsp']
  have hcomm := timeDeriv_spaceDeriv_comm hT hu (x := p.2) hp.1
  have hR_t : timeDeriv T R p = timeDeriv T (timeDeriv T u) p +
      deriv c (u p) * timeDeriv T u p * spaceDeriv u p +
        c (u p) * timeDeriv T (spaceDeriv u) p := by
    rw [timeDeriv_congrOn hR_eq hp, timeDeriv_add hT hp hut_td hcux_td,
      timeDeriv_mul hT hp hcu_td hux_td, hcu_t_eq]; ring
  have hR_x : spaceDeriv R p = spaceDeriv (timeDeriv T u) p +
      deriv c (u p) * spaceDeriv u p ^ 2 + c (u p) * spaceDeriv (spaceDeriv u) p := by
    rw [spaceDeriv_congrOn hR_eq hp, spaceDeriv_add hut_sd hcux_sd,
      spaceDeriv_mul hcu_sd hux_sd, hcu_x_eq]; ring
  have hS_t : timeDeriv T S p = timeDeriv T (timeDeriv T u) p -
      deriv c (u p) * timeDeriv T u p * spaceDeriv u p -
        c (u p) * timeDeriv T (spaceDeriv u) p := by
    rw [timeDeriv_congrOn hS_eq hp, timeDeriv_sub hT hp hut_td hcux_td,
      timeDeriv_mul hT hp hcu_td hux_td, hcu_t_eq]; ring
  have hS_x : spaceDeriv S p = spaceDeriv (timeDeriv T u) p -
      deriv c (u p) * spaceDeriv u p ^ 2 - c (u p) * spaceDeriv (spaceDeriv u) p := by
    rw [spaceDeriv_congrOn hS_eq hp, spaceDeriv_sub hut_sd hcux_sd,
      spaceDeriv_mul hcu_sd hux_sd, hcu_x_eq]; ring
  have hc0 : c (u p) ≠ 0 := hcne p hp
  refine ⟨?_, ?_⟩
  · rw [hR_t, hR_x, hcomm, hpde_p, hR_eq p hp, hS_eq p hp]; field_simp; ring
  · rw [hS_t, hS_x, hcomm, hpde_p, hR_eq p hp, hS_eq p hp]; field_simp; ring

/-- **Forward equivalence (`\eqref{req}` to `\eqref{fs}`/`\eqref{fs2}`)**: a classical `C²`
solution `u` to `\eqref{req}` with `F` continuous on `[0, ∞)` produces a `C¹` solution
`(u, riemannR T a u, riemannS T a u)` to the Riemann-invariant transport system. -/
theorem isRiemannTransportSol_of_isWaveCauchySol {T a : ℝ} {u₀ u₁ F : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsWaveCauchySol T a u₀ u₁ F u) (hF : ContinuousOn F (Set.Ici 0)) :
    IsRiemannTransportSol T a F u (riemannR T a u) (riemannS T a u) := by
  rw [isWaveCauchySol_def] at hu
  rcases hu with ⟨hT, hu2, hupos, _, _, hpde⟩
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) := hu2.of_le (by norm_num)
  have hut1 := ContDiffOn.timeDeriv_contDiffOn hu2 hT (m := 1)
  have hux1 := ContDiffOn.spaceDeriv_contDiffOn hu2 hT (m := 1)
  have hua1 : ContDiffOn ℝ 1 (fun q ↦ u q ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
    hu1.rpow_const_of_ne (fun q hq ↦ (hupos q hq).ne')
  have hR1 : ContDiffOn ℝ 1 (riemannR T a u) (Set.Icc 0 T ×ˢ Set.univ) :=
    (hut1.add (hua1.mul hux1)).congr (fun q _ ↦ riemannR_def T a u q)
  have hS1 : ContDiffOn ℝ 1 (riemannS T a u) (Set.Icc 0 T ×ˢ Set.univ) :=
    (hut1.sub (hua1.mul hux1)).congr (fun q _ ↦ riemannS_def T a u q)
  have hpde_icc : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, timeDeriv T (timeDeriv T u) p =
      spaceDeriv (fun q ↦ u q ^ (2 * a) * spaceDeriv u q) p + F (u p) * spaceDeriv u p := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hlhs_cont : ContinuousOn (fun s ↦ timeDeriv T (timeDeriv T u) (s, x)) (Set.Icc 0 T) :=
        ((ContDiffOn.timeDeriv_contDiffOn hut1 hT (m := 0)).continuousOn).comp
          (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
      have hrhs_cont : ContinuousOn (fun s ↦
          spaceDeriv (fun q ↦ u q ^ (2 * a) * spaceDeriv u q) (s, x) +
            F (u (s, x)) * spaceDeriv u (s, x)) (Set.Icc 0 T) := by
        have hu2a1 : ContDiffOn ℝ 1 (fun q ↦ u q ^ (2 * a)) (Set.Icc 0 T ×ˢ Set.univ) :=
          hu1.rpow_const_of_ne (fun q hq ↦ (hupos q hq).ne')
        have hsp_cont :=
          (ContDiffOn.spaceDeriv_contDiffOn (hu2a1.mul hux1) hT (m := 0)).continuousOn
        have hF_cont : ContinuousOn (fun q ↦ F (u q)) (Set.Icc 0 T ×ˢ Set.univ) :=
          hF.comp hu1.continuousOn (fun q hq ↦ (hupos q hq).le)
        exact (hsp_cont.add (hF_cont.mul hux1.continuousOn)).comp
          (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
      have h0_clo : (0 : ℝ) ∈ closure (Set.Ioc 0 T) := by
        rw [closure_Ioc hT.ne]; exact left_mem_Icc.mpr hT.le
      have : (𝓝[Set.Ioc 0 T] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_clo
      exact tendsto_nhds_unique
        ((hlhs_cont 0 (left_mem_Icc.mpr hT.le)).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self))
        (((hrhs_cont 0 (left_mem_Icc.mpr hT.le)).mono_left
          (nhdsWithin_mono _ Ioc_subset_Icc_self)).congr'
            (eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ (hpde s hs x).symm))
    · exact hpde t ⟨ht0, ht.2⟩ x
  have hpde_all : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, timeDeriv T (timeDeriv T u) p =
      spaceDeriv (fun q ↦ (u q ^ a) ^ 2 * spaceDeriv u q) p + F (u p) * spaceDeriv u p := by
    intro p hp
    have hpow2 : EqOn (fun q ↦ (u q ^ a) ^ 2 * spaceDeriv u q)
        (fun q ↦ u q ^ (2 * a) * spaceDeriv u q) (Set.Icc 0 T ×ˢ Set.univ) := by
      intro q hq; dsimp only
      rw [← Real.rpow_natCast (u q ^ a) 2, ← Real.rpow_mul (hupos q hq).le, mul_comm a]; simp
    rw [spaceDeriv_congrOn hpow2 hp]; exact hpde_icc p hp
  have hc_cd : ContDiffOn ℝ 1 (fun θ : ℝ ↦ θ ^ a) (Set.Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hθ ↦ ne_of_gt hθ)
  rw [isRiemannTransportSol_def]
  refine ⟨hT, hu1, hR1, hS1, hupos, fun p hp ↦ ?_⟩
  have hres := riemann_transport_from_wave_c2 hT hu2 hc_cd hupos
    (fun q hq ↦ (Real.rpow_pos_of_pos (hupos q hq) a).ne') hpde_all
    (fun q _ ↦ riemannR_def T a u q) (fun q _ ↦ riemannS_def T a u q) hp
  have hpos : 0 < u p := hupos p hp
  have hpow_ne : u p ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
  rw [(Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).deriv,
    show u p ^ (a - 1) = u p ^ a / u p by rw [Real.rpow_sub hpos, Real.rpow_one]] at hres
  rw [nonlinN1_def, nonlinN2_def, linTermL_def]
  exact ⟨by convert hres.1 using 1; field_simp, by convert hres.2 using 1; field_simp⟩

/-- Recovering `riemannR T a u = R` on `[0, T] × ℝ` from the partial-derivative relations. -/
theorem riemannR_eq_of_partials {T a : ℝ} {u R S : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hupos : 0 < u p) (hut : timeDeriv T u p = (R p + S p) / 2)
    (hux : spaceDeriv u p = (R p - S p) / (2 * u p ^ a)) : riemannR T a u p = R p := by
  have hpow : u p ^ a ≠ 0 := (Real.rpow_pos_of_pos hupos a).ne'
  rw [riemannR_def, hut, hux]; field_simp; ring
/-- Recovering `riemannS T a u = S` on `[0, T] × ℝ` from the partial-derivative relations. -/
theorem riemannS_eq_of_partials {T a : ℝ} {u R S : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hupos : 0 < u p) (hut : timeDeriv T u p = (R p + S p) / 2)
    (hux : spaceDeriv u p = (R p - S p) / (2 * u p ^ a)) : riemannS T a u p = S p := by
  have hpow : u p ^ a ≠ 0 := (Real.rpow_pos_of_pos hupos a).ne'
  rw [riemannS_def, hut, hux]; field_simp; ring
/-- **Backward equivalence (`\eqref{fs}`/`\eqref{fs2}` to `\eqref{req}`)**: a `C¹` solution
`(u, R, S)` to the Riemann-invariant transport system with `u_t = (R + S) / 2`,
`u_x = (R - S) / (2 u^a)`, and initial data `(u₀, u₁)` gives a `C²` classical solution `u` to
`\eqref{req}`, with `riemannR T a u = R` and `riemannS T a u = S` on `[0, T] × ℝ`. -/
theorem isWaveCauchySol_of_isRiemannTransportSol {T a : ℝ} {u₀ u₁ F : ℝ → ℝ}
    {u R S : ℝ × ℝ → ℝ} (hRS : IsRiemannTransportSol T a F u R S)
    (hut : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, timeDeriv T u p = (R p + S p) / 2)
    (hux : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, spaceDeriv u p = (R p - S p) / (2 * u p ^ a))
    (hu0 : ∀ x, u (0, x) = u₀ x) (hu1_init : ∀ x, (R (0, x) + S (0, x)) / 2 = u₁ x) :
    IsWaveCauchySol T a u₀ u₁ F u ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, riemannR T a u p = R p ∧ riemannS T a u p = S p) := by
  rw [isRiemannTransportSol_def] at hRS
  rcases hRS with ⟨hT, hu1, hR1, hS1, hupos, hpde⟩
  have hua1 : ContDiffOn ℝ 1 (fun q ↦ u q ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
    hu1.rpow_const_of_ne (fun q hq ↦ (hupos q hq).ne')
  have hut1 : ContDiffOn ℝ 1 (timeDeriv T u) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((hR1.add hS1).div_const 2).congr fun q hq ↦ hut q hq
  have hux1 : ContDiffOn ℝ 1 (spaceDeriv u) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((hR1.sub hS1).div (contDiffOn_const.mul hua1)
      (fun q hq ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hupos q hq) a).ne')).congr
      fun q hq ↦ hux q hq
  have hu2 := contDiffOn_two_of_partials hT hu1 hut1 hux1
  rw [isWaveCauchySol_def]
  refine ⟨⟨hT, hu2, hupos, hu0, fun x ↦ ?_, fun t ht x ↦ ?_⟩, fun p hp ↦
    ⟨riemannR_eq_of_partials (hupos p hp) (hut p hp) (hux p hp),
      riemannS_eq_of_partials (hupos p hp) (hut p hp) (hux p hp)⟩⟩
  · rw [hut (0, x) ⟨left_mem_Icc.mpr hT.le, mem_univ x⟩, hu1_init x]
  · have hp : (t, x) ∈ Set.Icc 0 T ×ˢ Set.univ := ⟨Ioc_subset_Icc_self ht, mem_univ x⟩
    have hR_td := slab_time_diff hT hR1 hp; have hS_td := slab_time_diff hT hS1 hp
    have hR_sd := slab_space_diff hR1 hp; have hS_sd := slab_space_diff hS1 hp
    have hu_sd := slab_space_diff hu1 hp; have hua_sd := slab_space_diff hua1 hp
    have hux_sd := slab_space_diff hux1 hp
    have hu2a_sd := slab_space_diff (hu1.rpow_const_of_ne (p := 2 * a)
      (fun q hq ↦ (hupos q hq).ne')) hp
    have hpos : 0 < u (t, x) := hupos (t, x) hp
    have hpow_ne : u (t, x) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
    have hutt : timeDeriv T (timeDeriv T u) (t, x) =
        (timeDeriv T R (t, x) + timeDeriv T S (t, x)) / 2 := by
      rw [timeDeriv_congrOn hut hp, timeDeriv_congrOn (f := fun q ↦ (R q + S q) / 2)
        (g := fun q ↦ (1 / 2 : ℝ) * (R q + S q)) (fun q _ ↦ by ring) hp,
        timeDeriv_const_mul, timeDeriv_add hT hp hR_td hS_td]; ring
    have huxx : spaceDeriv (spaceDeriv u) (t, x) =
        ((spaceDeriv R (t, x) - spaceDeriv S (t, x)) * (2 * u (t, x) ^ a) -
          (R (t, x) - S (t, x)) * (2 * a * u (t, x) ^ (a - 1) * spaceDeriv u (t, x))) /
          (2 * u (t, x) ^ a) ^ 2 := by
      rw [spaceDeriv_congrOn hux hp,
        spaceDeriv_div (f := fun q ↦ R q - S q) (g := fun q ↦ 2 * u q ^ a)
          (hR_sd.sub hS_sd) (hua_sd.const_mul 2) (mul_ne_zero two_ne_zero hpow_ne),
        spaceDeriv_sub hR_sd hS_sd, spaceDeriv_const_mul, spaceDeriv_rpow_pos a hpos hu_sd]; ring
    have hrhs_sp : spaceDeriv (fun q ↦ u q ^ (2 * a) * spaceDeriv u q) (t, x) =
        2 * a * u (t, x) ^ (2 * a - 1) * spaceDeriv u (t, x) ^ 2 +
          u (t, x) ^ (2 * a) * spaceDeriv (spaceDeriv u) (t, x) := by
      rw [spaceDeriv_mul (f := fun q ↦ u q ^ (2 * a)) (g := spaceDeriv u) hu2a_sd hux_sd,
        spaceDeriv_rpow_pos (2 * a) hpos hu_sd]; ring
    obtain ⟨hReq, hSeq⟩ := hpde (t, x) hp
    have hRt : timeDeriv T R (t, x) = u (t, x) ^ a * spaceDeriv R (t, x) +
        nonlinN1 a (u (t, x)) (R (t, x)) (S (t, x)) +
        linTermL F a (u (t, x)) (R (t, x)) (S (t, x)) := by linarith
    have hSt : timeDeriv T S (t, x) = -u (t, x) ^ a * spaceDeriv S (t, x) +
        nonlinN2 a (u (t, x)) (R (t, x)) (S (t, x)) +
        linTermL F a (u (t, x)) (R (t, x)) (S (t, x)) := by linarith
    have h2a_eq : u (t, x) ^ (2 * a) = u (t, x) ^ a * u (t, x) ^ a := by
      rw [← Real.rpow_add hpos, two_mul]
    rw [hutt, hRt, hSt, hrhs_sp, huxx, nonlinN1_def, nonlinN2_def, linTermL_def, hux (t, x) hp,
      show u (t, x) ^ (2 * a - 1) = u (t, x) ^ a * u (t, x) ^ a / u (t, x) by
        rw [Real.rpow_sub hpos, Real.rpow_one, h2a_eq],
      show u (t, x) ^ (a - 1) = u (t, x) ^ a / u (t, x) by
        rw [Real.rpow_sub hpos, Real.rpow_one], h2a_eq]
    have hu_ne : u (t, x) ≠ 0 := hpos.ne'
    field_simp; ring
/-- **Repaired generalized Riemann-invariant identity** (`main.tex` lines 880–904): for `c` `C¹`
on `(0, ∞)` and `u` `C²` on `[0, T] × ℝ` solving `∂_t² u = ∂_x(c(u)² ∂_x u) + F(u) ∂_x u`
with `0 < u` and `c(u) ≠ 0`, the invariants `R = ∂_t u + c(u) ∂_x u` and
`S = ∂_t u - c(u) ∂_x u` satisfy the corrected transport equations with speed `c(u)` and
quadratic factors `R² - R S` and `S² - R S`. -/
theorem repaired_fs_c_identity {T : ℝ} (hT : 0 < T) {c F : ℝ → ℝ} {u R S : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 T ×ˢ Set.univ)) (hc : ContDiffOn ℝ 1 c (Set.Ioi 0))
    (hupos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p)
    (hcne : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, c (u p) ≠ 0)
    (hpde : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
      timeDeriv T (timeDeriv T u) p =
        spaceDeriv (fun q ↦ c (u q) ^ 2 * spaceDeriv u q) p + F (u p) * spaceDeriv u p)
    (hR_eq : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, R p = timeDeriv T u p + c (u p) * spaceDeriv u p)
    (hS_eq : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, S p = timeDeriv T u p - c (u p) * spaceDeriv u p) :
    ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
      timeDeriv T R p - c (u p) * spaceDeriv R p =
        (deriv c (u p) / (2 * c (u p))) * (R p ^ 2 - R p * S p) +
          F (u p) * (R p - S p) / (2 * c (u p)) ∧
      timeDeriv T S p + c (u p) * spaceDeriv S p =
        (deriv c (u p) / (2 * c (u p))) * (S p ^ 2 - R p * S p) +
          F (u p) * (R p - S p) / (2 * c (u p)) :=
  fun _ hp ↦ riemann_transport_from_wave_c2 hT hu hc hupos hcne hpde hR_eq hS_eq hp
end WaveAndRiemann
end Papers.arxiv_2203_08100
