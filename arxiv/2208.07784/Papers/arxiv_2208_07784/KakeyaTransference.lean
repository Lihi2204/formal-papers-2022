module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Restriction estimates for the
   flat disks over finite fields", arXiv:2208.07784, https://arxiv.org/abs/2208.07784, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126714. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07784.Defs
public import PaperLib.Analysis.FiniteFieldRestriction.KakeyaPillar

import Mathlib.Tactic.Positivity

/-!
# Kakeya Maximal Transference for the Flat Disk (`arXiv:2208.07784`)

Finite-field Kakeya maximal bounds, Mockenhaupt--Tao paraboloid-to-Kakeya transference for the
flat disk $\mathcal{F} \subseteq F^{2d}$, and the resulting paraboloid-to-flat-disk transference
formula.

## Main declarations

- Kakeya maximal framework: `kakeyaLine`, `kakeyaMaximal`, `kakeyaBestConst`, `kakeya_one_top`,
  `kakeya_planar_two_le`, and `ellenberg_oberlin_tao_kakeya_theorem` (using the allowlisted
  megatheorem `FiniteFieldRestriction.ellenberg_oberlin_tao_kakeya_maximal` for $d \ge 3$).
- Mockenhaupt--Tao transference: `flatDisk_paraboloid_kakeya_transference` showing
  $R^*_{\mathcal{F}}(p \to r) \le R^*_P(2 \to r)\,K\bigl((r / 2)' \to (p / 2)'\bigr)^{1/2}$
  for all $d \ge 2$ and $2 \le p, r \le \infty$ under standard Lean axioms.
- Paraboloid-to-flat-disk transference formula:
  `flatDisk_paraboloid_transference_formula_of_kakeya`, `flatDisk_paraboloid_dim_two_formula`
  (unconditional at $d = 2$ under standard Lean axioms), `flatDisk_paraboloid_formula_uniform`
  (uniform in $q$ via `FiniteFieldRestriction.kakeyaBestConst_paraboloid_interp_le`), and
  `flatDisk_paraboloid_formula_top` ($r = \infty$).
- Concrete witness over `ZMod 3`: `flatDisk_paraboloid_kakeya_transference_zmod3`.

## Source correspondence

From Doowon Koh, *Restriction estimates for the flat disks over finite fields*
(`arXiv:2208.07784v2`, `main.tex`):

- Sec. 2.3 (`\eqref{Kdef}`, `Theorem \ref{Kdd}`, `Theorem \ref{PFK}`, `main.tex:336-359`):
  `kakeyaLine`, `kakeyaMaximal`, `kakeyaBestConst`, `kakeya_one_top`, `kakeya_planar_two_le`,
  `ellenberg_oberlin_tao_kakeya_theorem`, `flatDisk_paraboloid_kakeya_transference`.
- Sec. 5 (`Proposition \ref{LemFormula}`, `\eqref{FlatF}`, `main.tex:643-664`):
  `flatDisk_paraboloid_transference_formula_of_kakeya`, `flatDisk_paraboloid_dim_two_formula`,
  `flatDisk_paraboloid_formula_uniform`, `flatDisk_paraboloid_formula_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07784

open FiniteFieldRestriction
open scoped BigOperators ENNReal NNReal

/-! ### 1. Kakeya Maximal Framework -/

section KakeyaFramework

/-- Non-horizontal affine line $\ell(z_0, v) = \{(z_0 + t v, t) : t \in F\} \subset F^m \times F$
in direction $v \in F^m$ with basepoint $z_0 \in F^m$. -/
def kakeyaLine {F : Type*} [Ring F] [Fintype F] {m : ℕ} [DecidableEq F]
    (z₀ v : Fin m → F) : Finset ((Fin m → F) × F) :=
  FiniteFieldRestriction.kakeyaLine z₀ v

/-- Definitional identity for `kakeyaLine`. -/
theorem kakeyaLine_def {F : Type*} [Ring F] [Fintype F] {m : ℕ} [DecidableEq F]
    (z₀ v : Fin m → F) :
    kakeyaLine z₀ v = FiniteFieldRestriction.kakeyaLine z₀ v := by rfl

/-- Membership criterion for `kakeyaLine`. -/
@[simp] theorem mem_kakeyaLine_iff {F : Type*} [Ring F] [Fintype F] {m : ℕ} [DecidableEq F]
    {z₀ v : Fin m → F} {η : (Fin m → F) × F} :
    η ∈ kakeyaLine z₀ v ↔ η.1 = z₀ + η.2 • v := by
  rw [kakeyaLine_def, FiniteFieldRestriction.mem_kakeyaLine_iff]

/-- The finite-field Kakeya maximal function
$h^*(v) = \max_{z_0 \in F^m} \sum_{\eta \in \ell(z_0, v)} |h(\eta)|$. -/
noncomputable def kakeyaMaximal {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    (h : (Fin m → F) × F → ℂ) (v : Fin m → F) : ℝ :=
  FiniteFieldRestriction.kakeyaMaximal h v

/-- Definitional identity for `kakeyaMaximal`. -/
theorem kakeyaMaximal_def {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    (h : (Fin m → F) × F → ℂ) :
    kakeyaMaximal h = FiniteFieldRestriction.kakeyaMaximal h := by rfl

/-- Evaluation of `kakeyaMaximal`. -/
@[simp] theorem kakeyaMaximal_apply {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    kakeyaMaximal h v = FiniteFieldRestriction.kakeyaMaximal h v := by rfl

/-- Optimal $L^p(F^m \times F, dm) \to L^r(F^m, dv)$ Kakeya maximal constant
$K_{F, m + 1}(p \to r)$. -/
noncomputable def kakeyaBestConst (F : Type*) [Ring F] [Fintype F] (m : ℕ) (p r : ℝ≥0∞) : ℝ :=
  FiniteFieldRestriction.kakeyaBestConst F m p r

/-- Definitional identity for `kakeyaBestConst`. -/
theorem kakeyaBestConst_def (F : Type*) [Ring F] [Fintype F] (m : ℕ) (p r : ℝ≥0∞) :
    kakeyaBestConst F m p r = FiniteFieldRestriction.kakeyaBestConst F m p r := by rfl

/-- Elementary endpoint $K_{F, m + 1}(1 \to \infty) = 1$, under standard Lean axioms. -/
theorem kakeya_one_top (F : Type*) [Ring F] [Fintype F] (m : ℕ) :
    kakeyaBestConst F m 1 ⊤ = 1 :=
  kakeyaBestConst_one_top F m

/-- Planar ($d = 2$, $m = 1$) Córdoba $L^2$ Kakeya estimate $K_{F, 2}(2 \to 2) \le \sqrt{2}$,
under standard Lean axioms. -/
theorem kakeya_planar_two_le (F : Type*) [Field F] [Fintype F] :
    kakeyaBestConst F 1 2 2 ≤ Real.sqrt 2 :=
  kakeyaBestConst_planar_two_le F

/-- **Ellenberg--Oberlin--Tao finite-field Kakeya maximal theorem**: for every dimension
$d \ge 2$ ($m = d - 1 \ge 1$), there exists $C \ge 1$ depending only on $d$ such that
$K_{F, d}(d \to d) \le C$ uniformly over all finite fields $F$. Uses the allowlisted megatheorem
`FiniteFieldRestriction.ellenberg_oberlin_tao_kakeya_maximal` for $d \ge 3$ (the case $d = 2$
holds under standard Lean axioms via `kakeya_planar_two_le`). -/
theorem ellenberg_oberlin_tao_kakeya_theorem (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Type*} [Field F] [Fintype F],
      kakeyaBestConst F (d - 1) (d : ℝ≥0∞) (d : ℝ≥0∞) ≤ C := by
  obtain ⟨C, hC1, hC⟩ := kakeyaBestConst_self_le (d - 1) (by omega)
  refine ⟨C, hC1, fun {F} _ _ ↦ ?_⟩
  rw [kakeyaBestConst_def]
  have hcast : ((d - 1 + 1 : ℕ) : ℝ≥0∞) = (d : ℝ≥0∞) := by
    congr 1; omega
  rw [← hcast]
  exact hC

end KakeyaFramework

/-! ### 2. Mockenhaupt--Tao Paraboloid-to-Kakeya Transference -/

section Transference

private lemma ambientLpNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ≃ β) (r : ℝ≥0∞) (g : β → ℂ) :
    ambientLpNorm r (fun x ↦ g (φ x)) = ambientLpNorm r g := by
  by_cases hr0 : r = 0
  · subst hr0; simp [ambientLpNorm_zero_exp]
  by_cases hrtop : r = ⊤
  · subst hrtop
    refine le_antisymm ?_ ?_
    · rw [ambientLpNorm_top_le_iff _ (ambientLpNorm_nonneg _ _)]
      exact fun x ↦ norm_le_ambientLpNorm ENNReal.top_ne_zero g (φ x)
    · rw [ambientLpNorm_top_le_iff _ (ambientLpNorm_nonneg _ _)]
      intro y
      have h := norm_le_ambientLpNorm ENNReal.top_ne_zero (fun x ↦ g (φ x)) (φ.symm y)
      simpa using h
  · rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop, ambientLpNorm_eq_ffLpNorm hr0 hrtop,
      ffLpNorm_def, ffLpNorm_def]
    exact congrArg (· ^ (1 / r.toReal)) (Fintype.sum_equiv φ _ _ fun _ ↦ rfl)

private lemma flatDiskLift_coord_first {F : Type*} [CommSemiring F] {m : ℕ}
    (α β : Fin m → F) (i : Fin m) :
    flatDiskLift α β ⟨i.1, by omega⟩ = α i := by
  have h := congrArg (fun p ↦ p.1.1 i) (flatDiskCoordEquiv_flatDiskLift (Nat.succ_pos m) α β)
  exact (flatDiskCoordEquiv_apply_fst_fst (Nat.succ_pos m) (flatDiskLift α β) i).symm.trans h

private lemma flatDiskLift_coord_mid {F : Type*} [CommSemiring F] {m : ℕ}
    (α β : Fin m → F) :
    flatDiskLift α β ⟨m, by omega⟩ = dotProd α α := by
  have h := congrArg (fun p ↦ p.1.2) (flatDiskCoordEquiv_flatDiskLift (Nat.succ_pos m) α β)
  exact (flatDiskCoordEquiv_apply_fst_snd (Nat.succ_pos m) (flatDiskLift α β)).symm.trans h

private lemma flatDiskLift_coord_second {F : Type*} [CommSemiring F] {m : ℕ}
    (α β : Fin m → F) (i : Fin m) :
    flatDiskLift α β ⟨(m + 1) + i.1, by omega⟩ = β i := by
  have h := congrArg (fun p ↦ p.2.1 i) (flatDiskCoordEquiv_flatDiskLift (Nat.succ_pos m) α β)
  exact (flatDiskCoordEquiv_apply_snd_fst (Nat.succ_pos m) (flatDiskLift α β) i).symm.trans h

private lemma flatDiskLift_coord_last {F : Type*} [CommSemiring F] {m : ℕ}
    (α β : Fin m → F) :
    flatDiskLift α β ⟨2 * m + 1, by omega⟩ = dotProd α β := by
  have h := congrArg (fun p ↦ p.2.2) (flatDiskCoordEquiv_flatDiskLift (Nat.succ_pos m) α β)
  exact (flatDiskCoordEquiv_apply_snd_snd (Nat.succ_pos m) (flatDiskLift α β)).symm.trans h

private lemma flatDiskLift_mem_flatDisk {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} (α β : Fin m → F) :
    flatDiskLift α β ∈ flatDisk F (m + 1) := by
  rw [mem_flatDisk_succ_iff]
  refine ⟨?_, ?_⟩
  · rw [flatDiskLift_coord_mid, dotProd_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [flatDiskLift_coord_first, sq]
  · rw [flatDiskLift_coord_last, dotProd_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [flatDiskLift_coord_first, flatDiskLift_coord_second]

private lemma sum_flatDisk_succ {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} {M : Type*} [AddCommMonoid M] (g : (Fin (2 * (m + 1)) → F) → M) :
    ∑ x ∈ flatDisk F (m + 1), g x =
      ∑ α : Fin m → F, ∑ β : Fin m → F, g (flatDiskLift α β) := by
  have hprod :
      ∑ p : (Fin m → F) × (Fin m → F), g (flatDiskLift p.1 p.2) =
        ∑ α : Fin m → F, ∑ β : Fin m → F, g (flatDiskLift α β) :=
    Fintype.sum_prod_type (fun p : (Fin m → F) × (Fin m → F) ↦ g (flatDiskLift p.1 p.2))
  rw [← hprod]
  let φ := flatDiskCoordEquiv F (Nat.succ_pos m)
  refine (Finset.sum_bij (fun p _ ↦ flatDiskLift p.1 p.2)
    (fun p _ ↦ flatDiskLift_mem_flatDisk p.1 p.2) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun y hy ↦ ?_) fun _ _ ↦ rfl).symm
  · have hc := congrArg φ h
    simp only [φ, flatDiskCoordEquiv_flatDiskLift, Prod.mk.injEq] at hc
    exact Prod.ext hc.1.1 hc.2.1
  · rw [mem_flatDisk_succ_iff] at hy
    refine ⟨((φ y).1.1, (φ y).2.1), Finset.mem_univ _, φ.injective ?_⟩
    dsimp only [φ]
    rw [flatDiskCoordEquiv_flatDiskLift]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · rw [flatDiskCoordEquiv_apply_fst_snd, dotProd_def]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [flatDiskCoordEquiv_apply_fst_fst, ← sq]).trans hy.1.symm
    · rw [flatDiskCoordEquiv_apply_snd_snd, dotProd_def]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [flatDiskCoordEquiv_apply_fst_fst, flatDiskCoordEquiv_apply_snd_fst]).trans hy.2.symm

private noncomputable def transferenceSlice {F : Type*} [CommRing F] [Fintype F] {m : ℕ}
    (e : AddChar F ℂ) (f : (Fin (2 * (m + 1)) → F) → ℂ) (y : Fin m → F) (s : F)
    (ξ : (Fin m → F) × F) : ℂ :=
  (Fintype.card F : ℂ) ^ (-(m : ℤ)) *
    ∑ β : Fin m → F, f (flatDiskLift ξ.1 β) * e (dotProd (y + s • ξ.1) β)

private lemma flatDiskExt_coordSplit_eq_paraboloidExt {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {m : ℕ} (e : AddChar F ℂ) (f : (Fin (2 * (m + 1)) → F) → ℂ)
    (x y : Fin m → F) (t s : F) :
    flatDiskExt e (m + 1) f ((flatDiskCoordEquiv F (Nat.succ_pos m)).symm ((x, t), (y, s))) =
      paraboloidExt e (transferenceSlice e f y s) (x, t) := by
  have hd : 1 ≤ m + 1 := Nat.succ_pos m
  let z := (flatDiskCoordEquiv F hd).symm ((x, t), (y, s))
  rw [flatDiskExt_eq_sum_lift, paraboloidExt_eq_sum_univ]
  have hz : flatDiskCoordEquiv F hd z = ((x, t), (y, s)) := Equiv.apply_symm_apply _ _
  have hcast : (-(2 * ((m + 1 - 1 : ℕ) : ℤ))) = -(m : ℤ) + -(m : ℤ) := by
    have : m + 1 - 1 = m := rfl
    rw [this]; omega
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcast, zpow_add₀ hq, mul_assoc]
  congr 1
  simp_rw [transferenceSlice, paraboloidLift_fst, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hdot : dotProd z (flatDiskLift α β) =
      dotProdExt (x, t) (paraboloidLift α) + dotProd (y + s • α) β := by
    rw [dotProd_flatDiskCoordEquiv hd z (flatDiskLift α β), hz,
      flatDiskCoordEquiv_flatDiskLift hd α β, dotProdExt_mk, paraboloidLift_fst,
      paraboloidLift_snd, dotProd_add_left, dotProd_smul_left]
    ring
  rw [hdot, e.map_add_eq_mul]
  ring

private lemma rpow_two_mul_half {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

private lemma transference_stepA {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (e : AddChar F ℂ) (f : (Fin (2 * (m + 1)) → F) → ℂ)
    {r : ℝ≥0∞} (hr : 2 ≤ r) :
    let u : (Fin m → F) × F → ℝ :=
      fun ys ↦ paraboloidLpNorm 2 (transferenceSlice e f ys.1 ys.2) ^ 2
    ambientLpNorm r (flatDiskExt e (m + 1) f) ≤
      extensionBestConst e (paraboloidFinset F m) 2 r *
        ambientLpNorm (r / 2) (fun ys ↦ (u ys : ℂ)) ^ (1 / 2 : ℝ) := by
  intro u
  have hr1 : 1 ≤ r := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hr
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hpar_le : ∀ ys : (Fin m → F) × F,
      ambientLpNorm r (paraboloidExt e (transferenceSlice e f ys.1 ys.2)) ≤
        extensionBestConst e (paraboloidFinset F m) 2 r * u ys ^ (1 / 2 : ℝ) := by
    intro ⟨y, s⟩
    let ϕ := transferenceSlice e f y s
    have h1 : ambientLpNorm r
        (varietyExt e (paraboloidFinset F m) (fun w ↦ ϕ ((coordSplitEquiv F m).symm w))) ≤
        extensionBestConst e (paraboloidFinset F m) 2 r *
          varietyLpNorm (paraboloidFinset F m) 2 (fun w ↦ ϕ ((coordSplitEquiv F m).symm w)) :=
      ambientLpNorm_varietyExt_le_extensionBestConst e (paraboloidFinset_nonempty F m)
        (by norm_num) hr1 _
    have hL : ambientLpNorm r
        (varietyExt e (paraboloidFinset F m) (fun w ↦ ϕ ((coordSplitEquiv F m).symm w))) =
        ambientLpNorm r (paraboloidExt e ϕ) := by
      rw [← ambientLpNorm_comp_equiv (coordSplitEquiv F m).symm r (paraboloidExt e ϕ)]
      refine congrArg (ambientLpNorm r) (funext fun w ↦ ?_)
      conv_lhs => arg 4; rw [← Equiv.apply_symm_apply (coordSplitEquiv F m) w]
      exact varietyExt_paraboloidFinset_eq e ϕ ((coordSplitEquiv F m).symm w)
    have hR : varietyLpNorm (paraboloidFinset F m) 2
        (fun w ↦ ϕ ((coordSplitEquiv F m).symm w)) = u (y, s) ^ (1 / 2 : ℝ) := by
      have h2 := varietyLpNorm_paraboloidFinset_comp (F := F) (m := m) (p := 2) (by norm_num) ϕ
      rw [ENNReal.ofReal_ofNat] at h2
      rw [h2]
      exact (rpow_two_mul_half (paraboloidLpNorm_nonneg 2 ϕ)).symm
    rwa [hL, hR] at h1
  have hu_nn : ∀ ys, 0 ≤ u ys := fun _ ↦ sq_nonneg _
  have hRP_nn : 0 ≤ extensionBestConst e (paraboloidFinset F m) 2 r :=
    extensionBestConst_nonneg _ _ _ _
  have hflat_split : ambientLpNorm r (flatDiskExt e (m + 1) f) =
      ambientLpNorm r (fun p : ((Fin m → F) × F) × ((Fin m → F) × F) ↦
        paraboloidExt e (transferenceSlice e f p.2.1 p.2.2) p.1) := by
    rw [← ambientLpNorm_comp_equiv (flatDiskCoordEquiv F (Nat.succ_pos m)).symm r
      (flatDiskExt e (m + 1) f)]
    refine congrArg (ambientLpNorm r) (funext fun ⟨⟨x, t⟩, ⟨y, s⟩⟩ ↦ ?_)
    exact flatDiskExt_coordSplit_eq_paraboloidExt e f x y t s
  rw [hflat_split]
  by_cases hrtop : r = ⊤
  · subst hrtop
    rw [ENNReal.top_div_of_ne_top (by norm_num)]
    refine (ambientLpNorm_top_le_iff _ (mul_nonneg hRP_nn
      (Real.rpow_nonneg (ambientLpNorm_nonneg _ _) _))).mpr fun ⟨xt, ys⟩ ↦ ?_
    have hxt : ‖paraboloidExt e (transferenceSlice e f ys.1 ys.2) xt‖ ≤
        ambientLpNorm ⊤ (paraboloidExt e (transferenceSlice e f ys.1 ys.2)) :=
      norm_le_ambientLpNorm ENNReal.top_ne_zero _ xt
    have hu_le : u ys ≤ ambientLpNorm ⊤ (fun z ↦ (u z : ℂ)) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (hu_nn ys)] using
        norm_le_ambientLpNorm ENNReal.top_ne_zero (fun z ↦ (u z : ℂ)) ys
    have hur : u ys ^ (1 / 2 : ℝ) ≤ ambientLpNorm ⊤ (fun z ↦ (u z : ℂ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (hu_nn ys) hu_le (by norm_num)
    exact (hxt.trans (hpar_le ys)).trans (mul_le_mul_of_nonneg_left hur hRP_nn)
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    have hr_ge2 : 2 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
    have hs1 : 1 ≤ r / 2 :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
        (by simpa using hr)
    have hs0 : r / 2 ≠ 0 := (zero_lt_one.trans_le hs1).ne'
    have hstop : r / 2 ≠ ⊤ := ENNReal.div_ne_top hrtop (by norm_num)
    have hs_toReal : (r / 2).toReal = r.toReal / 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    have hpow : ambientLpNorm r (fun p : ((Fin m → F) × F) × ((Fin m → F) × F) ↦
          paraboloidExt e (transferenceSlice e f p.2.1 p.2.2) p.1) ^ r.toReal ≤
        (extensionBestConst e (paraboloidFinset F m) 2 r *
          ambientLpNorm (r / 2) (fun z ↦ (u z : ℂ)) ^ (1 / 2 : ℝ)) ^ r.toReal := by
      rw [ambientLpNorm_rpow hr0 hrtop, Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ ys : (Fin m → F) × F, ∑ xt : (Fin m → F) × F,
            ‖paraboloidExt e (transferenceSlice e f ys.1 ys.2) xt‖ ^ r.toReal
          = ∑ ys : (Fin m → F) × F,
              ambientLpNorm r (paraboloidExt e (transferenceSlice e f ys.1 ys.2)) ^ r.toReal :=
            Finset.sum_congr rfl fun ys _ ↦ (ambientLpNorm_rpow hr0 hrtop _).symm
        _ ≤ ∑ ys : (Fin m → F) × F,
              (extensionBestConst e (paraboloidFinset F m) 2 r * u ys ^ (1 / 2 : ℝ)) ^ r.toReal :=
            Finset.sum_le_sum fun ys _ ↦ Real.rpow_le_rpow (ambientLpNorm_nonneg _ _)
              (hpar_le ys) hr_pos.le
        _ = extensionBestConst e (paraboloidFinset F m) 2 r ^ r.toReal *
              ∑ ys : (Fin m → F) × F, u ys ^ (r.toReal / 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ys _ ↦ ?_
            rw [Real.mul_rpow hRP_nn (Real.rpow_nonneg (hu_nn ys) _), ← Real.rpow_mul (hu_nn ys)]
            congr 2; ring
        _ = extensionBestConst e (paraboloidFinset F m) 2 r ^ r.toReal *
              ambientLpNorm (r / 2) (fun z ↦ (u z : ℂ)) ^ (r.toReal / 2) := by
            congr 1
            rw [← hs_toReal, ambientLpNorm_rpow hs0 hstop]
            refine Finset.sum_congr rfl fun ys _ ↦ ?_
            rw [Complex.norm_real, Real.norm_of_nonneg (hu_nn ys)]
        _ = (extensionBestConst e (paraboloidFinset F m) 2 r *
              ambientLpNorm (r / 2) (fun z ↦ (u z : ℂ)) ^ (1 / 2 : ℝ)) ^ r.toReal := by
            rw [Real.mul_rpow hRP_nn (Real.rpow_nonneg (ambientLpNorm_nonneg _ _) _),
              ← Real.rpow_mul (ambientLpNorm_nonneg _ _)]
            congr 2; ring
    have hr_le := Real.rpow_le_rpow (Real.rpow_nonneg (ambientLpNorm_nonneg _ _) _) hpow
      (div_nonneg zero_le_one hr_pos.le)
    rwa [← Real.rpow_mul (ambientLpNorm_nonneg _ _),
      ← Real.rpow_mul (mul_nonneg hRP_nn (Real.rpow_nonneg (ambientLpNorm_nonneg _ _) _)),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one, Real.rpow_one] at hr_le

private lemma exists_kakeya_dual_witness {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    {s : ℝ≥0∞} (hs1 : 1 ≤ s) {u : (Fin m → F) × F → ℝ} (hu : ∀ ys, 0 ≤ u ys) :
    ∃ h_re : (Fin m → F) × F → ℝ, (∀ ys, 0 ≤ h_re ys) ∧
      kakeyaDomLpNorm s.conjExponent (fun ys ↦ (h_re ys : ℂ)) ≤ 1 ∧
      ambientLpNorm s (fun ys ↦ (u ys : ℂ)) ≤ ∑ ys : (Fin m → F) × F, u ys * h_re ys := by
  classical
  rcases eq_or_lt_of_le hs1 with rfl | hs_gt1
  · have hconj : (1 : ℝ≥0∞).conjExponent = ⊤ := ENNReal.HolderConjugate.one_top.conjExponent_eq
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩
    · rw [hconj]
      exact kakeyaDomLpNorm_top_le zero_le_one fun _ ↦ by simp
    · rw [ambientLpNorm_one]
      refine Finset.sum_le_sum fun ys _ ↦ ?_
      rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (hu ys)]
  · by_cases hstop : s = ⊤
    · subst hstop
      have hconj : (⊤ : ℝ≥0∞).conjExponent = 1 :=
        ENNReal.HolderConjugate.top_one.conjExponent_eq
      obtain ⟨ys₀, _, hys₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
      refine ⟨fun ys ↦ if ys = ys₀ then 1 else 0,
        fun ys ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · rw [hconj, kakeyaDomLpNorm_one]
        have hsum1 : ∑ ys : (Fin m → F) × F, ‖((if ys = ys₀ then (1 : ℝ) else 0 : ℝ) : ℂ)‖ =
            1 := by
          have hite : ∀ ys : (Fin m → F) × F,
              ‖((if ys = ys₀ then (1 : ℝ) else 0 : ℝ) : ℂ)‖ =
                if ys = ys₀ then (1 : ℝ) else 0 := fun ys ↦ by
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun ys _ ↦ hite ys]
          simp
        exact hsum1.le
      · rw [ambientLpNorm_top_le_iff _ (Finset.sum_nonneg fun ys _ ↦ mul_nonneg (hu ys)
          (by split_ifs <;> norm_num))]
        intro ys
        have hsum : ∑ y : (Fin m → F) × F, u y * (if y = ys₀ then (1 : ℝ) else 0) = u ys₀ := by
          simp
        rw [hsum, Complex.norm_real, Real.norm_of_nonneg (hu ys)]
        exact hys₀ ▸ Finset.le_sup' u (Finset.mem_univ ys)
    · have hs0 : s ≠ 0 := (zero_lt_one.trans hs_gt1).ne'
      have hconj : s.HolderConjugate s.conjExponent :=
        ENNReal.HolderConjugate.conjExponent hs1
      have hs_toReal : 1 < s.toReal := by
        simpa using ENNReal.toReal_strict_mono hstop hs_gt1
      have hs_pos : 0 < s.toReal := zero_lt_one.trans hs_toReal
      have hs_real_conj : s.toReal.HolderConjugate s.conjExponent.toReal :=
        hconj.toReal hs_toReal
      have hs'_gt1 : 1 < s.conjExponent.toReal := hs_real_conj.symm.lt
      have hs'_pos : 0 < s.conjExponent.toReal := zero_lt_one.trans hs'_gt1
      have hmul_conj : (s.toReal - 1) * s.conjExponent.toReal = s.toReal := by
        have hinv := hs_real_conj.inv_add_inv_eq_one
        have ha : s.toReal ≠ 0 := hs_pos.ne'
        have hb : s.conjExponent.toReal ≠ 0 := hs'_pos.ne'
        field_simp at hinv
        linarith
      have hs'_top : s.conjExponent ≠ ⊤ := by
        intro h
        have h1 := hs_real_conj.inv_add_inv_eq_one
        simp [h] at h1
        linarith [inv_lt_one_of_one_lt₀ hs_toReal]
      have hs'_0 : s.conjExponent ≠ 0 := by
        intro h
        have h1 := hs_real_conj.inv_add_inv_eq_one
        simp [h] at h1
        linarith [inv_lt_one_of_one_lt₀ hs_toReal]
      set U : ℝ := ambientLpNorm s (fun ys ↦ (u ys : ℂ))
      rcases eq_or_lt_of_le (ambientLpNorm_nonneg s (fun ys ↦ (u ys : ℂ))) with hU0 | hUpos
      · refine ⟨0, fun _ ↦ le_rfl, ?_, ?_⟩
        · have hzero : (fun ys : (Fin m → F) × F ↦ (((0 : (Fin m → F) × F → ℝ) ys : ℝ) : ℂ)) =
              0 := rfl
          rw [hzero, kakeyaDomLpNorm_zero]
          exact zero_le_one
        · rw [show U = 0 from hU0.symm]
          simp
      · let h_re : (Fin m → F) × F → ℝ := fun ys ↦ u ys ^ (s.toReal - 1) / U ^ (s.toReal - 1)
        have hre_nn : ∀ ys, 0 ≤ h_re ys := fun ys ↦
          div_nonneg (Real.rpow_nonneg (hu ys) _) (Real.rpow_nonneg hUpos.le _)
        have hU_rpow : ∑ ys : (Fin m → F) × F, u ys ^ s.toReal = U ^ s.toReal := by
          dsimp [U]
          rw [ambientLpNorm_rpow hs0 hstop]
          refine Finset.sum_congr rfl fun ys _ ↦ ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (hu ys)]
        have hdom : kakeyaDomLpNorm s.conjExponent (fun ys ↦ (h_re ys : ℂ)) ≤ 1 := by
          rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hs'_0 hs'_top, ffLpNorm_def]
          have hsum : ∑ ys : (Fin m → F) × F, ‖(h_re ys : ℂ)‖ ^ s.conjExponent.toReal = 1 := by
            have hterm : ∀ ys : (Fin m → F) × F,
                ‖(h_re ys : ℂ)‖ ^ s.conjExponent.toReal = u ys ^ s.toReal / U ^ s.toReal := by
              intro ys
              rw [Complex.norm_real, Real.norm_of_nonneg (hre_nn ys),
                Real.div_rpow (Real.rpow_nonneg (hu ys) _) (Real.rpow_nonneg hUpos.le _),
                ← Real.rpow_mul (hu ys), ← Real.rpow_mul hUpos.le, hmul_conj]
            rw [Finset.sum_congr rfl fun ys _ ↦ hterm ys, ← Finset.sum_div, hU_rpow,
              div_self (Real.rpow_pos_of_pos hUpos _).ne']
          rw [hsum, Real.one_rpow]
        have hinner : U ≤ ∑ ys : (Fin m → F) × F, u ys * h_re ys := by
          have hterm : ∀ ys : (Fin m → F) × F,
              u ys * h_re ys = u ys ^ s.toReal / U ^ (s.toReal - 1) := by
            intro ys
            dsimp [h_re]
            rw [mul_div_assoc']
            congr 1
            rcases eq_or_lt_of_le (hu ys) with h0 | hypos
            · rw [← h0, zero_mul, Real.zero_rpow hs_pos.ne']
            · rw [mul_comm, ← Real.rpow_add_one hypos.ne', sub_add_cancel]
          rw [Finset.sum_congr rfl fun ys _ ↦ hterm ys, ← Finset.sum_div, hU_rpow]
          have heq : U ^ s.toReal / U ^ (s.toReal - 1) = U := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hUpos _).ne', mul_comm,
              ← Real.rpow_add_one hUpos.ne', sub_add_cancel]
          exact heq.ge
        exact ⟨h_re, hre_nn, hdom, hinner⟩

private lemma transference_stepC {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) (f : (Fin (2 * (m + 1)) → F) → ℂ)
    {h_re : (Fin m → F) × F → ℝ} (hre_nn : ∀ ys, 0 ≤ h_re ys) :
    let u : (Fin m → F) × F → ℝ :=
      fun ys ↦ paraboloidLpNorm 2 (transferenceSlice e f ys.1 ys.2) ^ 2
    let h : (Fin m → F) × F → ℂ := fun ys ↦ (h_re ys : ℂ)
    ∑ ys : (Fin m → F) × F, u ys * h_re ys ≤
      (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ α : Fin m → F,
        kakeyaMaximal h (-α) *
          ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2) := by
  intro u h
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hu_exp : ∀ (y : Fin m → F) (s : F),
      u (y, s) = (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
        ∑ α : Fin m → F, ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 := fun y s ↦ by
    dsimp [u]
    rw [paraboloidLpNorm_two_sq, sum_paraboloid]
  let Ψ : (Fin m → F) → (Fin m → F) → ℂ := fun α z ↦
    (Fintype.card F : ℂ) ^ (-(m : ℤ)) *
      ∑ β : Fin m → F, f (flatDiskLift α β) * e (dotProd z β)
  have hΨ_eq : ∀ (α y : Fin m → F) (s : F),
      transferenceSlice e f y s (paraboloidLift α) = Ψ α (y + s • α) := fun α y s ↦ by
    simp only [transferenceSlice, paraboloidLift_fst, Ψ]
  have hα_bound : ∀ α : Fin m → F,
      ∑ s : F, ∑ y : Fin m → F,
          ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) ≤
        kakeyaMaximal h (-α) *
          ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2) := by
    intro α
    have hsub : ∀ s : F,
        ∑ y : Fin m → F, ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) =
          ∑ z : Fin m → F, ‖Ψ α z‖ ^ 2 * h_re (z - s • α, s) := fun s ↦ by
      refine Fintype.sum_equiv (Equiv.addRight (s • α))
        (fun y ↦ ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s))
        (fun z ↦ ‖Ψ α z‖ ^ 2 * h_re (z - s • α, s)) fun y ↦ ?_
      rw [Equiv.coe_addRight]
      dsimp only
      rw [hΨ_eq, add_sub_cancel_right]
    have hswap :
        ∑ s : F, ∑ y : Fin m → F,
            ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) =
          ∑ z : Fin m → F, ∑ s : F, ‖Ψ α z‖ ^ 2 * h_re (z - s • α, s) := by
      rw [Finset.sum_congr rfl fun s _ ↦ hsub s, Finset.sum_comm]
    have hkak : ∀ z : Fin m → F,
        ∑ s : F, ‖Ψ α z‖ ^ 2 * h_re (z - s • α, s) ≤
          ‖Ψ α z‖ ^ 2 * kakeyaMaximal h (-α) := fun z ↦ by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsum_norm : ∑ s : F, h_re (z - s • α, s) =
          ∑ s : F, ‖h (z + s • (-α), s)‖ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [smul_neg, ← sub_eq_add_neg]
        dsimp [h]
        rw [Complex.norm_real, Real.norm_of_nonneg (hre_nn _)]
      rw [hsum_norm, kakeyaMaximal_apply]
      exact sum_norm_le_kakeyaMaximal h z (-α)
    have hplanch : ∑ z : Fin m → F, ‖Ψ α z‖ ^ 2 =
        (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2 := by
      let gα : (Fin m → F) → ℂ := fun β ↦ f (flatDiskLift α β)
      have hΨ_fourier : ∀ z : Fin m → F,
          ‖Ψ α z‖ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ‖varietyFourier e gα (-z)‖ := fun z ↦ by
        have hid : Ψ α z = (Fintype.card F : ℂ) ^ (-(m : ℤ)) * varietyFourier e gα (-z) := by
          dsimp [Ψ, gα]
          rw [varietyFourier_def]
          congr 1
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [dotProd_neg_right, neg_neg, dotProd_comm]
        rw [hid, norm_mul, norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast]
        simp
      have hsum_neg : ∑ z : Fin m → F, ‖varietyFourier e gα (-z)‖ ^ 2 =
          ∑ z : Fin m → F, ‖varietyFourier e gα z‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.neg (Fin m → F)) _ _ fun _ ↦ rfl
      calc
        ∑ z : Fin m → F, ‖Ψ α z‖ ^ 2
          = ∑ z : Fin m → F,
              ((Fintype.card F : ℝ) ^ (-(m : ℝ))) ^ 2 * ‖varietyFourier e gα (-z)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [hΨ_fourier z, mul_pow]
        _ = ((Fintype.card F : ℝ) ^ (-(m : ℝ))) ^ 2 *
              ∑ z : Fin m → F, ‖varietyFourier e gα (-z)‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ((Fintype.card F : ℝ) ^ (-(m : ℝ))) ^ 2 *
              ((Fintype.card F : ℝ) ^ m * ∑ β : Fin m → F, ‖gα β‖ ^ 2) := by
            rw [hsum_neg, sum_norm_varietyFourier_sq he gα]
        _ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2 := by
            rw [← mul_assoc]; congr 1
            rw [sq, ← Real.rpow_natCast (Fintype.card F : ℝ) m, mul_assoc,
              ← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc
      ∑ s : F, ∑ y : Fin m → F,
          ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s)
        = ∑ z : Fin m → F, ∑ s : F, ‖Ψ α z‖ ^ 2 * h_re (z - s • α, s) := hswap
      _ ≤ ∑ z : Fin m → F, ‖Ψ α z‖ ^ 2 * kakeyaMaximal h (-α) :=
          Finset.sum_le_sum fun z _ ↦ hkak z
      _ = kakeyaMaximal h (-α) * ∑ z : Fin m → F, ‖Ψ α z‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ = kakeyaMaximal h (-α) *
            ((Fintype.card F : ℝ) ^ (-(m : ℝ)) *
              ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2) := by
          rw [hplanch]
  have hpull : ∀ (y : Fin m → F) (s : F),
      ((Fintype.card F : ℝ) ^ (-(m : ℝ)) *
          ∑ α : Fin m → F, ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2) * h_re (y, s) =
        (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
          ∑ α : Fin m → F, ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) :=
    fun y s ↦ by rw [mul_assoc, Finset.sum_mul]
  have hrearr :
      ∑ y : Fin m → F, ∑ s : F, ∑ α : Fin m → F,
          ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) =
        ∑ α : Fin m → F, ∑ s : F, ∑ y : Fin m → F,
          ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) := by
    rw [Finset.sum_comm]
    have h1 :
        ∑ s : F, ∑ y : Fin m → F, ∑ α : Fin m → F,
            ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) =
          ∑ s : F, ∑ α : Fin m → F, ∑ y : Fin m → F,
            ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]
  calc
    ∑ ys : (Fin m → F) × F, u ys * h_re ys
      = ∑ y : Fin m → F, ∑ s : F,
          ((Fintype.card F : ℝ) ^ (-(m : ℝ)) *
            ∑ α : Fin m → F, ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2) *
            h_re (y, s) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hu_exp y s]
    _ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
          ∑ α : Fin m → F, ∑ s : F, ∑ y : Fin m → F,
            ‖transferenceSlice e f y s (paraboloidLift α)‖ ^ 2 * h_re (y, s) := by
        simp_rw [hpull, ← Finset.mul_sum, hrearr]
    _ ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ α : Fin m → F,
          kakeyaMaximal h (-α) *
            ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hα_bound α)
          (Real.rpow_nonneg hq_pos.le _)

private lemma kakeyaDirLpNorm_neg_dir {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    (r : ℝ≥0∞) (h : (Fin m → F) × F → ℂ) :
    kakeyaDirLpNorm r (fun α ↦ kakeyaMaximal h (-α)) = kakeyaDirLpNorm r (kakeyaMaximal h) := by
  by_cases hr0 : r = 0
  · simp [hr0, kakeyaDirLpNorm_zero_exp]
  by_cases hrtop : r = ⊤
  · subst hrtop
    refine le_antisymm ?_ ?_
    · exact kakeyaDirLpNorm_top_le (kakeyaDirLpNorm_nonneg ⊤ _) fun α ↦
        abs_le_kakeyaDirLpNorm_top (kakeyaMaximal h) (-α)
    · refine kakeyaDirLpNorm_top_le (kakeyaDirLpNorm_nonneg ⊤ _) fun α ↦ ?_
      simpa using abs_le_kakeyaDirLpNorm_top (fun v ↦ kakeyaMaximal h (-v)) (-α)
  · rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop,
      kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
    congr 2
    exact Fintype.sum_equiv (Equiv.neg (Fin m → F)) _ _ fun _ ↦ rfl

private lemma transference_stepD {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (f : (Fin (2 * (m + 1)) → F) → ℂ) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (h : (Fin m → F) × F → ℂ) :
    (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ α : Fin m → F,
        kakeyaMaximal h (-α) *
          ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2) ≤
      kakeyaDirLpNorm (p / 2).conjExponent (kakeyaMaximal h) *
        varietyLpNorm (flatDisk F (m + 1)) p f ^ 2 := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  let q : ℝ := Fintype.card F
  have hq_pow : ((Finset.univ : Finset (Fin m → F)).card : ℝ)⁻¹ = q ^ (-(m : ℝ)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      ← Real.rpow_natCast q m, ← Real.rpow_neg hq_pos.le]
  let A : (Fin m → F) → ℝ := fun α ↦
    q ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2
  let B : (Fin m → F) → ℝ := fun α ↦
    varietyLpNorm (Finset.univ : Finset (Fin m → F)) p (fun β ↦ f (flatDiskLift α β))
  have hB_nn : ∀ α, 0 ≤ B α := fun α ↦ varietyLpNorm_nonneg _ _ _
  have hAB : ∀ α, A α ≤ B α ^ 2 := fun α ↦ by
    have hA_eq : A α = varietyLpNorm (Finset.univ : Finset (Fin m → F)) 2
        (fun β ↦ f (flatDiskLift α β)) ^ 2 := by
      rw [varietyLpNorm_two_sq, hq_pow]
    have hmono := varietyLpNorm_mono_exp (Finset.univ_nonempty :
      (Finset.univ : Finset (Fin m → F)).Nonempty) hp (fun β ↦ f (flatDiskLift α β))
    rw [hA_eq]
    exact (sq_le_sq₀ (varietyLpNorm_nonneg _ _ _) (hB_nn α)).mpr hmono
  have hstep1 : q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α) * A α ≤
      q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α) * B α ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
      (Real.rpow_nonneg hq_pos.le _)
    refine mul_le_mul_of_nonneg_left (hAB α) ?_
    rw [kakeyaMaximal_apply]
    exact kakeyaMaximal_nonneg h (-α)
  refine hstep1.trans ?_
  rcases eq_or_lt_of_le hp with rfl | hp_gt2
  · have hdiv : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
    have hconj : (1 : ℝ≥0∞).conjExponent = ⊤ := ENNReal.HolderConjugate.one_top.conjExponent_eq
    rw [hdiv, hconj]
    have hB_eq : q ^ (-(m : ℝ)) * ∑ α : Fin m → F, B α ^ 2 =
        varietyLpNorm (flatDisk F (m + 1)) 2 f ^ 2 := by
      have hterm : ∀ α : Fin m → F, B α ^ 2 = A α := fun α ↦ by
        dsimp [B, A]; rw [varietyLpNorm_two_sq, hq_pow]
      rw [Finset.sum_congr rfl fun α _ ↦ hterm α]
      dsimp only [A]
      rw [← Finset.mul_sum, ← mul_assoc, ← Real.rpow_add hq_pos, varietyLpNorm_two_sq,
        card_flatDisk (F := F) (Nat.succ_pos m), sum_flatDisk_succ]
      congr 1
      have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [hsub, Nat.cast_pow, ← Real.rpow_natCast q (2 * m), ← Real.rpow_neg hq_pos.le]
      congr 1; push_cast; ring
    calc
      q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α) * B α ^ 2
        ≤ q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaDirLpNorm ⊤ (kakeyaMaximal h) * B α ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
            (Real.rpow_nonneg hq_pos.le _)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hle := abs_le_kakeyaDirLpNorm_top (kakeyaMaximal h) (-α)
          rwa [kakeyaMaximal_apply, abs_of_nonneg (kakeyaMaximal_nonneg h (-α))] at hle
      _ = kakeyaDirLpNorm ⊤ (kakeyaMaximal h) * (q ^ (-(m : ℝ)) * ∑ α : Fin m → F, B α ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ = kakeyaDirLpNorm ⊤ (kakeyaMaximal h) * varietyLpNorm (flatDisk F (m + 1)) 2 f ^ 2 := by
          rw [hB_eq]
  · by_cases hptop : p = ⊤
    · subst hptop
      have hdiv : (⊤ : ℝ≥0∞) / 2 = ⊤ := ENNReal.top_div_of_ne_top (by norm_num)
      have hconj : (⊤ : ℝ≥0∞).conjExponent = 1 :=
        ENNReal.HolderConjugate.top_one.conjExponent_eq
      rw [hdiv, hconj]
      have hB_le : ∀ α : Fin m → F, B α ≤ varietyLpNorm (flatDisk F (m + 1)) ⊤ f := fun α ↦ by
        dsimp [B]
        rw [varietyLpNorm_top_le_iff _ _ (varietyLpNorm_nonneg _ _ _)]
        intro β _
        exact norm_le_varietyLpNorm_top _ _ (flatDiskLift_mem_flatDisk α β)
      have hdir1 : q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α) =
          kakeyaDirLpNorm 1 (kakeyaMaximal h) := by
        rw [← kakeyaDirLpNorm_neg_dir 1 h,
          kakeyaDirLpNorm_of_ne_zero_of_ne_top one_ne_zero ENNReal.one_ne_top,
          ENNReal.toReal_one, one_div_one, Real.rpow_one]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Real.rpow_one, kakeyaMaximal_apply, abs_of_nonneg (kakeyaMaximal_nonneg h (-α))]
      calc
        q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α) * B α ^ 2
          ≤ q ^ (-(m : ℝ)) * ∑ α : Fin m → F,
              kakeyaMaximal h (-α) * varietyLpNorm (flatDisk F (m + 1)) ⊤ f ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
              (Real.rpow_nonneg hq_pos.le _)
            refine mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (hB_nn α) (varietyLpNorm_nonneg _ _ _)).mpr (hB_le α)) ?_
            rw [kakeyaMaximal_apply]
            exact kakeyaMaximal_nonneg h (-α)
        _ = (q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α)) *
              varietyLpNorm (flatDisk F (m + 1)) ⊤ f ^ 2 := by
            rw [← Finset.sum_mul]; ring
        _ = kakeyaDirLpNorm 1 (kakeyaMaximal h) * varietyLpNorm (flatDisk F (m + 1)) ⊤ f ^ 2 := by
            rw [hdir1]
    · have hp0 : p ≠ 0 := (zero_lt_one.trans (lt_trans (by norm_num) hp_gt2)).ne'
      have hp_toReal : 2 < p.toReal := by
        simpa using ENNReal.toReal_strict_mono hptop hp_gt2
      have hp_pos : 0 < p.toReal := by linarith
      set t : ℝ≥0∞ := p / 2
      set t' : ℝ≥0∞ := t.conjExponent
      have ht_gt1 : 1 < t :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
          (by simpa using hp_gt2)
      have ht_top : t ≠ ⊤ := ENNReal.div_ne_top hptop (by norm_num)
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht_gt1).ne'
      have ht_conj : t.HolderConjugate t' := ENNReal.HolderConjugate.conjExponent ht_gt1.le
      have ht_toReal : 1 < t.toReal := by
        simpa using ENNReal.toReal_strict_mono ht_top ht_gt1
      have ht_real_eq : t.toReal = p.toReal / 2 := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
      have ht_real_conj : t.toReal.HolderConjugate t'.toReal := ht_conj.toReal ht_toReal
      have ht'_gt1 : 1 < t'.toReal := ht_real_conj.symm.lt
      have ht_pos : 0 < t.toReal := zero_lt_one.trans ht_toReal
      have ht'_pos : 0 < t'.toReal := zero_lt_one.trans ht'_gt1
      have ht'_top : t' ≠ ⊤ := by
        intro htop
        have h1 := ht_real_conj.inv_add_inv_eq_one
        simp [htop] at h1
        linarith [inv_lt_one_of_one_lt₀ ht_toReal]
      have ht'_0 : t' ≠ 0 := by
        intro hzero
        have h1 := ht_real_conj.inv_add_inv_eq_one
        simp [hzero] at h1
        linarith [inv_lt_one_of_one_lt₀ ht_toReal]
      let u : (Fin m → F) → ℂ := fun α ↦ (kakeyaMaximal h (-α) : ℂ)
      let v : (Fin m → F) → ℂ := fun α ↦ (B α ^ 2 : ℂ)
      have hholder := norm_sum_mul_star_le_ambientLpNorm ht_conj.symm u v
      have hLHS : ∑ α : Fin m → F, kakeyaMaximal h (-α) * B α ^ 2 =
          ‖∑ α : Fin m → F, u α * star (v α)‖ := by
        have hsum_eq : ∑ α : Fin m → F, u α * star (v α) =
            ((∑ α : Fin m → F, kakeyaMaximal h (-α) * B α ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp [u, v]
        have hsum_nn : 0 ≤ ∑ α : Fin m → F, kakeyaMaximal h (-α) * B α ^ 2 :=
          Finset.sum_nonneg fun α _ ↦
            mul_nonneg (by rw [kakeyaMaximal_apply]; exact kakeyaMaximal_nonneg h (-α))
              (sq_nonneg _)
        rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
      have hU : ambientLpNorm t' u =
          q ^ ((m : ℝ) / t'.toReal) * kakeyaDirLpNorm t' (kakeyaMaximal h) := by
        rw [← kakeyaDirLpNorm_neg_dir t' h, ambientLpNorm_eq_ffLpNorm ht'_0 ht'_top, ffLpNorm_def,
          kakeyaDirLpNorm_of_ne_zero_of_ne_top ht'_0 ht'_top]
        have hsum_u : ∑ α : Fin m → F, ‖u α‖ ^ t'.toReal =
            ∑ α : Fin m → F, |kakeyaMaximal h (-α)| ^ t'.toReal := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          dsimp [u]
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [hsum_u, Real.mul_rpow (Real.rpow_nonneg hq_pos.le _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul hq_pos.le, neg_mul, mul_one_div, ← mul_assoc,
          ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      have hV : ambientLpNorm t v =
          q ^ ((m : ℝ) / t.toReal) * varietyLpNorm (flatDisk F (m + 1)) p f ^ 2 := by
        rw [ambientLpNorm_eq_ffLpNorm ht0 ht_top, ffLpNorm_def]
        have hterm : ∀ α : Fin m → F,
            ‖v α‖ ^ t.toReal =
              q ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ p.toReal := by
          intro α
          dsimp [v]
          rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
            ← Real.rpow_natCast (B α) 2, ← Real.rpow_mul (hB_nn α),
            show ((2 : ℕ) : ℝ) * t.toReal = p.toReal by norm_num; rw [ht_real_eq]; ring]
          dsimp [B]
          rw [varietyLpNorm_rpow _ hp0 hptop, hq_pow]
        have hsum_v : ∑ α : Fin m → F, ‖v α‖ ^ t.toReal =
            q ^ (m : ℝ) * varietyLpNorm (flatDisk F (m + 1)) p f ^ p.toReal := by
          rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
            varietyLpNorm_rpow _ hp0 hptop, card_flatDisk (F := F) (Nat.succ_pos m),
            sum_flatDisk_succ]
          have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
          rw [hsub, Nat.cast_pow, ← Real.rpow_natCast q (2 * m), ← Real.rpow_neg hq_pos.le,
            ← mul_assoc, ← Real.rpow_add hq_pos]
          congr 2; push_cast; ring
        rw [hsum_v, Real.mul_rpow (Real.rpow_nonneg hq_pos.le _)
            (Real.rpow_nonneg (varietyLpNorm_nonneg _ _ _) _),
          ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul (varietyLpNorm_nonneg _ _ _),
          mul_one_div, show p.toReal * (1 / t.toReal) = 2 by rw [ht_real_eq]; field_simp,
          Real.rpow_two]
      have hq_exp : q ^ (-(m : ℝ)) * (q ^ ((m : ℝ) / t'.toReal) * q ^ ((m : ℝ) / t.toReal)) =
          1 := by
        have hinv := ht_real_conj.inv_add_inv_eq_one
        have hexp : -(m : ℝ) + ((m : ℝ) / t'.toReal + (m : ℝ) / t.toReal) = 0 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, add_comm (t'.toReal⁻¹), hinv, mul_one,
            neg_add_cancel]
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, hexp, Real.rpow_zero]
      calc
        q ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α) * B α ^ 2
          = q ^ (-(m : ℝ)) * ‖∑ α : Fin m → F, u α * star (v α)‖ := by rw [hLHS]
        _ ≤ q ^ (-(m : ℝ)) * (ambientLpNorm t' u * ambientLpNorm t v) :=
            mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hq_pos.le _)
        _ = (q ^ (-(m : ℝ)) * (q ^ ((m : ℝ) / t'.toReal) * q ^ ((m : ℝ) / t.toReal))) *
              (kakeyaDirLpNorm t' (kakeyaMaximal h) *
                varietyLpNorm (flatDisk F (m + 1)) p f ^ 2) := by
            rw [hU, hV]; ring
        _ = kakeyaDirLpNorm t' (kakeyaMaximal h) *
              varietyLpNorm (flatDisk F (m + 1)) p f ^ 2 := by
            rw [hq_exp, one_mul]

/-- **Mockenhaupt--Tao paraboloid-to-Kakeya transference theorem**: for every finite commutative
ring (in particular, any finite field) $F$, dimension $d \ge 2$, primitive additive character
$e : \mathrm{AddChar}\;F\;\mathbb{C}$, and all extended exponents $2 \le p, r \le \infty$,
$$R^*_{\mathcal{F}}(p \to r) \le R^*_P(2 \to r)\,
  K\bigl((r / 2)' \to (p / 2)'\bigr)^{1/2}.$$
Proved under standard Lean axioms. -/
theorem flatDisk_paraboloid_kakeya_transference
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d)
    {p r : ℝ≥0∞} (hp : 2 ≤ p) (hr : 2 ≤ r) :
    flatDiskRStar e d p r ≤
      extensionBestConst e (paraboloidFinset F (d - 1)) 2 r *
        (kakeyaBestConst F (d - 1) ((r / 2).conjExponent) ((p / 2).conjExponent)) ^
          (1 / 2 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hm_eq : m + 1 - 1 = m := rfl
  rw [hm_eq, flatDiskRStar_def, flatDisk_def]
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp
  have hr1 : 1 ≤ r := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hr
  have hRP_nn : 0 ≤ extensionBestConst e (paraboloidFinset F m) 2 r :=
    extensionBestConst_nonneg _ _ _ _
  have hK_nn : 0 ≤ kakeyaBestConst F m ((r / 2).conjExponent) ((p / 2).conjExponent) :=
    kakeyaBestConst_nonneg _ _ _ _
  rw [extensionBestConst_le_iff e (flatDiskFinset_nonempty F (m + 1)) hp1 hr1
    (mul_nonneg hRP_nn (Real.rpow_nonneg hK_nn _))]
  intro f
  let u : (Fin m → F) × F → ℝ := fun ys ↦ paraboloidLpNorm 2 (transferenceSlice e f ys.1 ys.2) ^ 2
  have hu_nn : ∀ ys, 0 ≤ u ys := fun _ ↦ sq_nonneg _
  have hr2_1 : 1 ≤ r / 2 :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
      (by simpa using hr)
  have hp2_1 : 1 ≤ p / 2 :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
      (by simpa using hp)
  have hr'_1 : 1 ≤ (r / 2).conjExponent :=
    (ENNReal.HolderConjugate.conjExponent hr2_1).symm.one_le
  have hp'_1 : 1 ≤ (p / 2).conjExponent :=
    (ENNReal.HolderConjugate.conjExponent hp2_1).symm.one_le
  obtain ⟨h_re, hre_nn, hdom_le, hstepB⟩ := exists_kakeya_dual_witness hr2_1 hu_nn
  let h : (Fin m → F) × F → ℂ := fun ys ↦ (h_re ys : ℂ)
  have hstepA := transference_stepA e f hr
  have hstepC := transference_stepC he f hre_nn
  have hstepD := transference_stepD f hp h
  have hkak_bound : kakeyaDirLpNorm (p / 2).conjExponent (kakeyaMaximal h) ≤
      kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent := by
    rw [kakeyaBestConst_def]
    calc
      kakeyaDirLpNorm (p / 2).conjExponent (kakeyaMaximal h)
        = kakeyaDirLpNorm (p / 2).conjExponent (FiniteFieldRestriction.kakeyaMaximal h) := by
          rfl
      _ ≤ FiniteFieldRestriction.kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent *
            kakeyaDomLpNorm (r / 2).conjExponent h :=
          kakeyaDirLpNorm_kakeyaMaximal_le hr'_1 hp'_1 h
      _ ≤ FiniteFieldRestriction.kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent *
            1 :=
          mul_le_mul_of_nonneg_left hdom_le (kakeyaBestConst_nonneg _ _ _ _)
      _ = FiniteFieldRestriction.kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent :=
          mul_one _
  have hU_le : ambientLpNorm (r / 2) (fun ys ↦ (u ys : ℂ)) ≤
      kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent *
        varietyLpNorm (flatDisk F (m + 1)) p f ^ 2 := by
    calc
      ambientLpNorm (r / 2) (fun ys ↦ (u ys : ℂ))
        ≤ ∑ ys : (Fin m → F) × F, u ys * h_re ys := hstepB
      _ ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ α : Fin m → F, kakeyaMaximal h (-α) *
            ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ β : Fin m → F, ‖f (flatDiskLift α β)‖ ^ 2) :=
          hstepC
      _ ≤ kakeyaDirLpNorm (p / 2).conjExponent (kakeyaMaximal h) *
            varietyLpNorm (flatDisk F (m + 1)) p f ^ 2 := hstepD
      _ ≤ kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent *
            varietyLpNorm (flatDisk F (m + 1)) p f ^ 2 :=
          mul_le_mul_of_nonneg_right hkak_bound (sq_nonneg _)
  have hU_sqrt : ambientLpNorm (r / 2) (fun ys ↦ (u ys : ℂ)) ^ (1 / 2 : ℝ) ≤
      kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent ^ (1 / 2 : ℝ) *
        varietyLpNorm (flatDisk F (m + 1)) p f := by
    have hpow := Real.rpow_le_rpow (ambientLpNorm_nonneg _ _) hU_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow hK_nn (sq_nonneg _),
      rpow_two_mul_half (varietyLpNorm_nonneg _ _ _)] at hpow
    exact hpow
  calc
    ambientLpNorm r (varietyExt e (flatDiskFinset F (m + 1)) f)
      = ambientLpNorm r (flatDiskExt e (m + 1) f) := by
          rw [flatDiskExt_def, flatDisk_def]
    _ ≤ extensionBestConst e (paraboloidFinset F m) 2 r *
          ambientLpNorm (r / 2) (fun ys ↦ (u ys : ℂ)) ^ (1 / 2 : ℝ) := hstepA
    _ ≤ extensionBestConst e (paraboloidFinset F m) 2 r *
          (kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent ^ (1 / 2 : ℝ) *
            varietyLpNorm (flatDisk F (m + 1)) p f) :=
        mul_le_mul_of_nonneg_left hU_sqrt hRP_nn
    _ = (extensionBestConst e (paraboloidFinset F m) 2 r *
          kakeyaBestConst F m (r / 2).conjExponent (p / 2).conjExponent ^ (1 / 2 : ℝ)) *
          varietyLpNorm (flatDiskFinset F (m + 1)) p f := by
        rw [flatDisk_def]; ring

end Transference

/-! ### 3. Paraboloid-to-Flat-Disk Transference Formula -/

section TransferenceFormula

private lemma flatDisk_formula_exponents {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    (hr : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ r) :
    let p : ℝ := 2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2)
    2 < r ∧ 2 ≤ p ∧
      ((ENNReal.ofReal r) / 2).conjExponent = ENNReal.ofReal (r / (r - 2)) ∧
      ((ENNReal.ofReal p) / 2).conjExponent = ENNReal.ofReal (r * ((d : ℝ) - 1) / 2) := by
  intro p
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hr0_gt2 : 2 < 2 * (d : ℝ) / ((d : ℝ) - 1) := by
    rw [lt_div_iff₀ hdm1_pos]; linarith
  have hr_gt2 : 2 < r := hr0_gt2.trans_le hr
  have hr_pos : 0 < r := by linarith
  have hrm2_pos : 0 < r - 2 := sub_pos.mpr hr_gt2
  have hden_ge2 : 2 ≤ r * (d : ℝ) - r - 2 := by
    have h1 : 2 * (d : ℝ) ≤ r * ((d : ℝ) - 1) := (div_le_iff₀ hdm1_pos).mp hr
    linarith
  have hden_pos : 0 < r * (d : ℝ) - r - 2 := by linarith
  have hp_ge2 : 2 ≤ p := by
    dsimp [p]
    rw [le_div_iff₀ hden_pos]
    linarith
  have hr_div_eq : (ENNReal.ofReal r) / 2 = ENNReal.ofReal (r / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp_div_eq : (ENNReal.ofReal p) / 2 = ENNReal.ofReal (p / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hconj_r : (ENNReal.ofReal (r / 2)).HolderConjugate (ENNReal.ofReal (r / (r - 2))) := by
    rw [ENNReal.holderConjugate_iff,
      ← ENNReal.ofReal_inv_of_pos (div_pos hr_pos zero_lt_two),
      ← ENNReal.ofReal_inv_of_pos (div_pos hr_pos hrm2_pos),
      ← ENNReal.ofReal_add (inv_nonneg.mpr (div_pos hr_pos zero_lt_two).le)
        (inv_nonneg.mpr (div_pos hr_pos hrm2_pos).le)]
    have hsum : (r / 2)⁻¹ + (r / (r - 2))⁻¹ = 1 := by
      field_simp [hr_pos.ne', hrm2_pos.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hp_pos : 0 < p := by linarith
  have hrd_pos : 0 < r * ((d : ℝ) - 1) / 2 := by positivity
  have hconj_p :
      (ENNReal.ofReal (p / 2)).HolderConjugate (ENNReal.ofReal (r * ((d : ℝ) - 1) / 2)) := by
    rw [ENNReal.holderConjugate_iff,
      ← ENNReal.ofReal_inv_of_pos (div_pos hp_pos zero_lt_two),
      ← ENNReal.ofReal_inv_of_pos hrd_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr (div_pos hp_pos zero_lt_two).le)
        (inv_nonneg.mpr hrd_pos.le)]
    have hsum : (p / 2)⁻¹ + (r * ((d : ℝ) - 1) / 2)⁻¹ = 1 := by
      dsimp [p]
      field_simp [hr_pos.ne', hdm1_pos.ne', hden_pos.ne']
      ring
    rw [hsum, ENNReal.ofReal_one]
  refine ⟨hr_gt2, hp_ge2, ?_, ?_⟩
  · rw [hr_div_eq]; exact hconj_r.conjExponent_eq
  · rw [hp_div_eq]; exact hconj_p.conjExponent_eq

/-- **Transference formula from paraboloid and Kakeya bounds** (abstract form): for every
$d \ge 2$ and real $r \ge \frac{2d}{d - 1}$, setting $p = \frac{2 r (d - 1)}{r d - r - 2}$,
$$R^*_{\mathcal{F}}(p \to r) \le R^*_P(2 \to r)\,
  K\Bigl(\frac{r}{r - 2} \longrightarrow \frac{r (d - 1)}{2}\Bigr)^{1/2}.$$
Proved under standard Lean axioms. -/
theorem flatDisk_paraboloid_transference_formula_of_kakeya
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ r) :
    flatDiskRStar e d (ENNReal.ofReal (2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2)))
        (ENNReal.ofReal r) ≤
      extensionBestConst e (paraboloidFinset F (d - 1)) 2 (ENNReal.ofReal r) *
        (kakeyaBestConst F (d - 1) (ENNReal.ofReal (r / (r - 2)))
          (ENNReal.ofReal (r * ((d : ℝ) - 1) / 2))) ^ (1 / 2 : ℝ) := by
  obtain ⟨hr_gt2, hp_ge2, hcr, hcp⟩ := flatDisk_formula_exponents hd hr
  have hp_E : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp_ge2
  have hr_E : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hr_gt2.le
  have h := flatDisk_paraboloid_kakeya_transference he hd hp_E hr_E
  rwa [hcr, hcp] at h

/-- **Planar ($d = 2$) paraboloid-to-flat-disk transference formula**: for every finite field $F$,
primitive additive character $e$, and real $r \ge 4$,
$$R^*_{\mathcal{F}}\Bigl(\frac{2r}{r - 2} \to r\Bigr) \le R^*_P(2 \to r)\,2^{1/r}.$$
Proved under standard Lean axioms using `kakeyaBestConst_paraboloid_interp_dim_two_le`. -/
theorem flatDisk_paraboloid_dim_two_formula
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {r : ℝ} (hr : 4 ≤ r) :
    flatDiskRStar e 2 (ENNReal.ofReal (2 * r / (r - 2))) (ENNReal.ofReal r) ≤
      extensionBestConst e (paraboloidFinset F 1) 2 (ENNReal.ofReal r) * (2 : ℝ) ^ (1 / r) := by
  have hr' : 2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) ≤ r := by norm_num; exact hr
  have htrans := flatDisk_paraboloid_transference_formula_of_kakeya he (d := 2) le_rfl hr'
  have hp_eq : 2 * r * (((2 : ℕ) : ℝ) - 1) / (r * ((2 : ℕ) : ℝ) - r - 2) = 2 * r / (r - 2) := by
    norm_num; ring
  have hr_eq : r * (((2 : ℕ) : ℝ) - 1) / 2 = r / 2 := by norm_num
  rw [hp_eq, hr_eq] at htrans
  have hkak : kakeyaBestConst F 1 (ENNReal.ofReal (r / (r - 2))) (ENNReal.ofReal (r / 2)) ≤
      (Real.sqrt 2) ^ (4 / r) := by
    rw [kakeyaBestConst_def]
    exact kakeyaBestConst_paraboloid_interp_dim_two_le hr
  have hkak_sqrt :
      kakeyaBestConst F 1 (ENNReal.ofReal (r / (r - 2))) (ENNReal.ofReal (r / 2)) ^ (1 / 2 : ℝ) ≤
        (2 : ℝ) ^ (1 / r) := by
    have h1 := Real.rpow_le_rpow (kakeyaBestConst_nonneg _ _ _ _) hkak
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hr0 : r ≠ 0 := by linarith
    have hpow : ((Real.sqrt 2) ^ (4 / r)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / r) := by
      rw [Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; field_simp; ring
    exact hpow ▸ h1
  have hRP_nn : 0 ≤ extensionBestConst e (paraboloidFinset F 1) 2 (ENNReal.ofReal r) :=
    extensionBestConst_nonneg _ _ _ _
  exact htrans.trans (mul_le_mul_of_nonneg_left hkak_sqrt hRP_nn)

/-- **Uniform paraboloid-to-flat-disk transference formula**: for every dimension $d \ge 2$ and
real $r \ge \frac{2d}{d - 1}$, setting $p = \frac{2 r (d - 1)}{r d - r - 2}$, there exists a
finite constant $K > 0$ depending only on $d$ and $r$ (via
`kakeyaBestConst_paraboloid_interp_le`, invoking the allowlisted megatheorem
`ellenberg_oberlin_tao_kakeya_maximal`) such that any paraboloid bound $R^*_P(2 \to r) \le C_P$
over a finite field $F$ implies $R^*_{\mathcal{F}}(p \to r) \le K C_P$ and the corresponding
$L^p(\mathcal{F}, d\sigma) \to L^r(F^{2d})$ extension inequality. -/
theorem flatDisk_paraboloid_formula_uniform {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ r) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
        {e : AddChar F ℂ}, e.IsPrimitive → ∀ {C_P : ℝ}, 0 ≤ C_P →
        extensionBestConst e (paraboloidFinset F (d - 1)) 2 (ENNReal.ofReal r) ≤ C_P →
        flatDiskRStar e d (ENNReal.ofReal (2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2)))
            (ENNReal.ofReal r) ≤ K * C_P ∧
          ∀ f : (Fin (2 * d) → F) → ℂ,
            ambientLpNorm (ENNReal.ofReal r) (flatDiskExt e d f) ≤
              (K * C_P) * varietyLpNorm (flatDisk F d)
                (ENNReal.ofReal (2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2))) f := by
  have hm : 1 ≤ d - 1 := by omega
  obtain ⟨C₀, hC₀_ge1, hC₀⟩ := kakeyaBestConst_paraboloid_interp_le (d - 1) hm
  have hm_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hd_cast : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by
    congr 1; omega
  have hr' : 2 * ((d - 1 + 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ r := by
    rwa [hm_cast, hd_cast]
  let K : ℝ := (C₀ ^ (2 * ((d - 1 + 1 : ℕ) : ℝ) / (r * ((d - 1 : ℕ) : ℝ)))) ^ (1 / 2 : ℝ)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by linarith) _) _
  refine ⟨K, hK_pos, fun {F} _ _ _ {e} he {C_P} hCP_nn hP ↦ ?_⟩
  have htrans := flatDisk_paraboloid_transference_formula_of_kakeya he hd hr
  have hkak : kakeyaBestConst F (d - 1) (ENNReal.ofReal (r / (r - 2)))
      (ENNReal.ofReal (r * ((d : ℝ) - 1) / 2)) ≤
      C₀ ^ (2 * ((d - 1 + 1 : ℕ) : ℝ) / (r * ((d - 1 : ℕ) : ℝ))) := by
    rw [kakeyaBestConst_def, ← hm_cast]
    exact hC₀ hr'
  have hkak_sqrt : (kakeyaBestConst F (d - 1) (ENNReal.ofReal (r / (r - 2)))
      (ENNReal.ofReal (r * ((d : ℝ) - 1) / 2))) ^ (1 / 2 : ℝ) ≤ K :=
    Real.rpow_le_rpow (kakeyaBestConst_nonneg _ _ _ _) hkak (by norm_num)
  have hRP_nn : 0 ≤ extensionBestConst e (paraboloidFinset F (d - 1)) 2 (ENNReal.ofReal r) :=
    extensionBestConst_nonneg _ _ _ _
  have hRstar : flatDiskRStar e d
      (ENNReal.ofReal (2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2))) (ENNReal.ofReal r) ≤
      K * C_P := by
    calc
      flatDiskRStar e d
          (ENNReal.ofReal (2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2))) (ENNReal.ofReal r)
        ≤ extensionBestConst e (paraboloidFinset F (d - 1)) 2 (ENNReal.ofReal r) *
            (kakeyaBestConst F (d - 1) (ENNReal.ofReal (r / (r - 2)))
              (ENNReal.ofReal (r * ((d : ℝ) - 1) / 2))) ^ (1 / 2 : ℝ) := htrans
      _ ≤ C_P * K := mul_le_mul hP hkak_sqrt (Real.rpow_nonneg
          (kakeyaBestConst_nonneg _ _ _ _) _) hCP_nn
      _ = K * C_P := mul_comm _ _
  refine ⟨hRstar, fun f ↦ ?_⟩
  obtain ⟨hr_gt2, hp_ge2, _, _⟩ := flatDisk_formula_exponents hd hr
  have hp1 : 1 ≤ ENNReal.ofReal (2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hr1 : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hKC_nn : 0 ≤ K * C_P := mul_nonneg hK_pos.le hCP_nn
  have hiff := (extensionBestConst_le_iff e (flatDisk_nonempty F d) hp1 hr1 hKC_nn).mp
    (by simpa [flatDiskRStar_def, flatDisk_def] using hRstar)
  simpa [flatDiskExt_def, flatDisk_def] using hiff f

/-- Endpoint $r = \infty$ paraboloid-to-flat-disk extension bound:
$R^*_{\mathcal{F}}(2 \to \infty) \le 1$ under standard Lean axioms. -/
theorem flatDisk_paraboloid_formula_top
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) :
    flatDiskRStar e d 2 ⊤ ≤ 1 := by
  rw [flatDiskRStar_def, flatDisk_def,
    extensionBestConst_le_iff e (flatDiskFinset_nonempty F d) (by norm_num) le_top zero_le_one]
  intro f
  rw [one_mul, ambientLpNorm_top_le_iff _ (varietyLpNorm_nonneg _ _ _)]
  intro m
  calc
    ‖varietyExt e (flatDiskFinset F d) f m‖
      = ‖flatDiskExt e d f m‖ := by rw [flatDiskExt_apply, flatDisk_def]
    _ = ‖((flatDisk F d).card : ℂ)⁻¹ * ∑ x ∈ flatDisk F d, f x * e (dotProd m x)‖ := by
        rw [flatDiskExt_apply, varietyExt_def, flatDisk_def]
    _ ≤ ((flatDisk F d).card : ℝ)⁻¹ * ∑ x ∈ flatDisk F d, ‖f x‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_addChar_eq_one, mul_one]
    _ = varietyLpNorm (flatDisk F d) 1 f := (varietyLpNorm_one (flatDisk F d) f).symm
    _ ≤ varietyLpNorm (flatDiskFinset F d) 2 f := by
        rw [flatDisk_def]
        exact varietyLpNorm_mono_exp (flatDiskFinset_nonempty F d) (by norm_num) f

end TransferenceFormula

/-! ### 4. Concrete Non-Degeneracy Witness over `ZMod 3` -/

section ZMod3Witnesses

/-- Concrete witness over $\mathbb{F}_3$ verifying `flatDisk_paraboloid_kakeya_transference`
and `flatDisk_paraboloid_dim_two_formula` at $d = 2$, $p = 4$, $r = 4$ under standard Lean
axioms: all factors are bounded below by $1$, $K_{\mathbb{F}_3, 2}(2 \to 2) \le \sqrt{2}$, and
$R^*_{\mathcal{F}}(4 \to 4) \le R^*_P(2 \to 4)\,K_{\mathbb{F}_3, 2}(2 \to 2)^{1/2} \le
R^*_P(2 \to 4)\,2^{1/4}$. -/
theorem flatDisk_paraboloid_kakeya_transference_zmod3 :
    let e := canonicalAddChar (ZMod 3)
    1 ≤ flatDiskRStar e 2 4 4 ∧
      1 ≤ kakeyaBestConst (ZMod 3) 1 2 2 ∧
      kakeyaBestConst (ZMod 3) 1 2 2 ≤ Real.sqrt 2 ∧
      flatDiskRStar e 2 4 4 ≤
        extensionBestConst e (paraboloidFinset (ZMod 3) 1) 2 4 *
          (kakeyaBestConst (ZMod 3) 1 2 2) ^ (1 / 2 : ℝ) ∧
      flatDiskRStar e 2 4 4 ≤
        extensionBestConst e (paraboloidFinset (ZMod 3) 1) 2 4 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
  intro e
  have he : e.IsPrimitive := isPrimitive_canonicalAddChar (ZMod 3)
  have hF_ge1 : 1 ≤ flatDiskRStar e 2 4 4 := by
    have hV := flatDiskFinset_nonempty (ZMod 3) 2
    have h0 : (1 : ℝ) = ‖varietyExt e (flatDiskFinset (ZMod 3) 2) 1 0‖ := by
      rw [varietyExt_one_zero e hV, norm_one]
    have hnorm := norm_le_ambientLpNorm (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (varietyExt e (flatDiskFinset (ZMod 3) 2) 1) 0
    have hext := ambientLpNorm_varietyExt_le_extensionBestConst e hV (p := 4) (r := 4)
      (by norm_num) (by norm_num) 1
    have hconst : varietyLpNorm (flatDiskFinset (ZMod 3) 2) 4 1 = 1 :=
      varietyLpNorm_const_one hV (by norm_num)
    rw [hconst, mul_one] at hext
    rw [flatDiskRStar_def, flatDisk_def]
    linarith [h0, hnorm, hext]
  have hkak_z3 := kakeyaBestConst_zmod3_planar
  have htrans := flatDisk_paraboloid_kakeya_transference (F := ZMod 3) he (d := 2) le_rfl
    (p := 4) (r := 4) (by norm_num) (by norm_num)
  have h4div2 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hconj2 : (2 : ℝ≥0∞).conjExponent = 2 :=
    (ENNReal.HolderConjugate.instTwoTwo).conjExponent_eq
  rw [h4div2, hconj2] at htrans
  have hdim2 := flatDisk_paraboloid_dim_two_formula (F := ZMod 3) he (r := 4) (by norm_num)
  have h2r : 2 * (4 : ℝ) / (4 - 2) = 4 := by norm_num
  rw [h2r, ENNReal.ofReal_ofNat] at hdim2
  exact ⟨hF_ge1, hkak_z3.1, hkak_z3.2, htrans, hdim2⟩

end ZMod3Witnesses

end Papers.arxiv_2208_07784
