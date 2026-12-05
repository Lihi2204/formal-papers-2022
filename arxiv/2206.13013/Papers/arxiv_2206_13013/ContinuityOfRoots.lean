/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross,
   "Continuity of the roots of a polynomial", arXiv:2206.13013 (v3),
   https://arxiv.org/abs/2206.13013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Papers.arxiv_2206_13013.AllRoots
public import Papers.arxiv_2206_13013.ZeroRoot

/-!
# Continuity of Polynomial Roots over Algebraically Closed Normed Fields

This module proves the full continuity of polynomial roots with multiplicity for all fixed-degree
polynomials over an algebraically closed normed field $K$: every sufficiently small polynomial
$\delta$-deformation $g$ of $f$ is $\varepsilon$-aligned to $f$, its root multiset matches that
of $f$ via `Multiset.Rel`, and any enumeration of the roots of $g$ matches one of $f$ up to
permutation. It also transfers both alignment and permutation matching to unbundled real absolute
values via `WithAbs`, and instantiates the results on non-degenerate polynomials over $\mathbb{C}$,
$\mathrm{PadicAlgCl}\,2$, and $\mathbb{C}_2$.

## Main declarations

* `Papers.arxiv_2206_13013.exists_delta_isEpsAligned`: every sufficiently small polynomial
  $\delta$-deformation of a degree-$n$ polynomial $f$ over an algebraically closed normed field is
  $\varepsilon$-aligned to $f$ (covering $n = 0$ and the no-nonzero-root case as well as the
  nonzero-root case).
* `Papers.arxiv_2206_13013.exists_delta_isEpsAligned_of_exists_nonzero_root`: the continuity
  theorem for polynomials of degree $n \ge 1$ admitting a nonzero root.
* `Papers.arxiv_2206_13013.not_nonzero_root_quotient_witness`: concrete witness $f(X) = X(X - 1)$
  over $\mathbb{C}$ whose quotient by $X - 1$ has no nonzero root.
* `Papers.arxiv_2206_13013.exists_delta_rel_roots_norm_sub_lt`: `Multiset.Rel` matching of roots
  under sufficiently small $\delta$-deformations.
* `Papers.arxiv_2206_13013.exists_delta_perm_isSeqDeltaDeformation_roots`: permutation matching of
  root enumerations under sufficiently small $\delta$-deformations.
* `Papers.arxiv_2206_13013.exists_delta_isEpsAligned_absVal`,
  `Papers.arxiv_2206_13013.exists_delta_perm_roots_absVal`: alignment and permutation-matching
  corollaries for an unbundled `AbsoluteValue K ℝ`.
* `Papers.arxiv_2206_13013.complex_allRootsSimple_witness`,
  `Papers.arxiv_2206_13013.complex_continuity_of_roots_witness`,
  `Papers.arxiv_2206_13013.padicAlgCl_continuity_of_roots_witness`,
  `Papers.arxiv_2206_13013.padicComplex_continuity_of_roots_witness`: intended-domain non-vacuity
  witnesses over $\mathbb{C}$, $\mathrm{PadicAlgCl}\,2$, and $\mathbb{C}_2$ (including separable
  simple-root preservation over $\mathbb{C}$).

## Source correspondence

* `main.tex` (`arXiv:2206.13013v3`):
  * Section 1 (lines 200–239, 294–302): root-sequence permutation matching
    `Papers.arxiv_2206_13013.exists_delta_perm_isSeqDeltaDeformation_roots`, multiset matching
    `Papers.arxiv_2206_13013.exists_delta_rel_roots_norm_sub_lt`, unbundled absolute-value
    formulations `Papers.arxiv_2206_13013.exists_delta_isEpsAligned_absVal` and
    `Papers.arxiv_2206_13013.exists_delta_perm_roots_absVal`, and intended-domain instantiations
    over $\mathbb{C}$, $\mathrm{PadicAlgCl}\,2$, and $\mathbb{C}_2$.
  * Section 4,  (lines 754–838):
    `Papers.arxiv_2206_13013.exists_delta_isEpsAligned_of_exists_nonzero_root` and the
    unrestricted-degree inductive theorem `Papers.arxiv_2206_13013.exists_delta_isEpsAligned`.

## Formalization notes

* **Induction-step scope and $f$-dependence in Section 4
  (`main.tex`, lines 754–806)**: In `arXiv:2206.13013v3`, the
  authors added explicit $f$-dependence ($\delta(f,\varepsilon)$,
  $\lambda(\hat{f},\varepsilon)$, $\delta_1(f,\kappa)$) to
   and its proof (lines 754–806), while the inductive
  proof step (lines 772–785) still invokes the degree $n - 1$ induction hypothesis (stated only
  for polynomials with a nonzero root) on $\hat{f}(z) = f(z) / (z - \zeta_1)$, illustrated by
  `Papers.arxiv_2206_13013.not_nonzero_root_quotient_witness`. Indeed, for $f(z) = z(z - 1)$
  ($n = 2$, $\zeta_1 = 1$), the quotient $\hat{f}(z) = z$ has only $0$ as a root. Running the
  induction over all degree-$n$ polynomials and dispatching the no-nonzero-root branch via

  (`Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot`) avoids this in
  `Papers.arxiv_2206_13013.exists_delta_isEpsAligned`.
-/

public section

namespace Papers.arxiv_2206_13013

open Polynomial

section Continuity

private theorem exists_delta_isEpsAligned_of_no_nonzero_root
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ))
    (hno : ∀ ζ : K, ζ ≠ 0 → ¬ f.IsRoot ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g → IsEpsAligned ε f g := by
  have hf_ne : f ≠ 0 := ne_zero_of_coe_le_degree hf.ge
  have hf_nat : f.natDegree = n := natDegree_eq_of_degree_eq_some hf
  have hroots_zero : ∀ ζ ∈ f.roots, ζ = 0 := fun ζ hζ ↦ by
    by_contra hne
    exact hno ζ hne (isRoot_of_mem_roots hζ)
  have hcard : f.roots.card = n := by
    rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots, hf_nat]
  have hroots : f.roots = Multiset.replicate n (0 : K) :=
    Multiset.eq_replicate.mpr ⟨hcard, hroots_zero⟩
  have hf_eq : f = C f.leadingCoeff * X ^ n := by
    calc
      f = C f.leadingCoeff * (f.roots.map fun a ↦ X - C a).prod :=
        (IsAlgClosed.splits f).eq_prod_roots
      _ = C f.leadingCoeff * X ^ n := by
        rw [hroots, Multiset.map_replicate, C_0, sub_zero, Multiset.prod_replicate]
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  obtain ⟨δ, hδ, hg⟩ := exists_delta_noNonzeroRoot hlc hε
  refine ⟨δ, hδ, fun g hdef ↦ ?_⟩
  rw [hf_eq]
  exact (hg g (hf_eq ▸ hdef)).2

private theorem exists_delta_isEpsAligned_succ_of_nonzero_root
    {K : Type*} [NormedField K] [IsAlgClosed K] {k : ℕ}
    (ih : ∀ {f : K[X]}, f.degree = (k : WithBot ℕ) → ∀ {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation k δ f g → IsEpsAligned ε f g)
    {f : K[X]} (hf : f.degree = ((k + 1 : ℕ) : WithBot ℕ))
    (hnz : ∃ ζ₁ : K, ζ₁ ≠ 0 ∧ f.IsRoot ζ₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation (k + 1) δ f g → IsEpsAligned ε f g := by
  classical
  obtain ⟨ζ₁, hζ₁_ne, hζ₁⟩ := hnz
  cases k with
  | zero =>
    have hf_ne : f ≠ 0 := ne_zero_of_coe_le_degree hf.ge
    have hf_nat : f.natDegree = 1 := natDegree_eq_of_degree_eq_some hf
    have hcard : f.roots.card = 1 := by
      rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots, hf_nat]
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
    have hζ₁_mem : ζ₁ ∈ f.roots := (mem_roots hf_ne).mpr hζ₁
    rw [ha, Multiset.mem_singleton] at hζ₁_mem
    have hroots : f.roots = {ζ₁} := hζ₁_mem ▸ ha
    obtain ⟨δ, hδ, hroot⟩ :=
      exists_delta_forall_isRoot_exists_isRoot_norm_lt hf hε
    refine ⟨δ, hδ, fun g hdef ↦ ?_⟩
    obtain ⟨ω₁, hω₁, hω₁_lt⟩ := hroot g hdef ζ₁ hζ₁
    have hg_ne : g ≠ 0 := hdef.ne_zero_right
    have hg_deg : g.degree = f.degree := (isPolyDeltaDeformation_iff.mp hdef).2.1.trans hf.symm
    refine isEpsAligned_iff.mpr ⟨hε, hf_ne, hg_deg, fun ζ hζ ↦ ?_⟩
    have hζ_eq : ζ = ζ₁ := Multiset.mem_singleton.mp (hroots ▸ hζ)
    rw [hζ_eq]
    have hmult : f.rootMultiplicity ζ₁ = 1 := by
      rw [← count_roots, hroots, Multiset.count_singleton_self]
    have hg_mul : g = (X - C ω₁) * (g /ₘ (X - C ω₁)) :=
      (mul_divByMonic_eq_iff_isRoot.mpr hω₁).symm
    have hω₁_ball : ω₁ ∈ Metric.ball ζ₁ ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hω₁_lt
    rw [hmult, countP_mem_ball_mul_X_sub_C hg_ne hg_mul]
    simp only [hω₁_ball, ↓reduceIte]
    exact Nat.le_add_left 1 _
  | succ m =>
    let ε' : ℝ := min ε ‖ζ₁‖
    have hζ₁_norm_pos : 0 < ‖ζ₁‖ := norm_pos_iff.mpr hζ₁_ne
    have hε'_pos : 0 < ε' := lt_min hε hζ₁_norm_pos
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    have hε'_le_norm : ε' ≤ ‖ζ₁‖ := min_le_right _ _
    let fHat : K[X] := f /ₘ (X - C ζ₁)
    obtain ⟨-, hf_mul, hfHat_deg⟩ := divByMonic_X_sub_C_degree hf hζ₁
    have hfHat_deg' : fHat.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      simpa using hfHat_deg
    obtain ⟨lam, hlam_pos, hih⟩ := ih hfHat_deg' hε'_pos
    obtain ⟨κ₀, hκ₀_pos, hkappa⟩ :=
      exists_kappa_divByMonic_isPolyDeltaDeformation hf hζ₁_ne hζ₁ hlam_pos
    let κ : ℝ := min κ₀ (ε' / 2)
    have hκ_pos : 0 < κ := lt_min hκ₀_pos (half_pos hε'_pos)
    have hκ_le_κ₀ : κ ≤ κ₀ := min_le_left _ _
    have hκ_lt_ε' : κ < ε' := (min_le_right _ _).trans_lt (half_lt_self hε'_pos)
    have hκ_le_half : κ ≤ ‖ζ₁‖ / 2 := by linarith [min_le_right κ₀ (ε' / 2)]
    obtain ⟨δ₁, hδ₁_pos, hroot⟩ :=
      exists_delta_forall_isRoot_exists_isRoot_norm_lt hf hκ_pos
    let δ : ℝ := min κ δ₁
    have hδ_pos : 0 < δ := lt_min hκ_pos hδ₁_pos
    refine ⟨δ, hδ_pos, fun g hdef ↦ ?_⟩
    obtain ⟨ω₁, hω₁, hω₁_lt⟩ := hroot g (hdef.mono (min_le_right κ δ₁)) ζ₁ hζ₁
    have hω₁_ne : ω₁ ≠ 0 := by
      have htri : ‖ζ₁‖ - ‖ω₁‖ ≤ ‖ω₁ - ζ₁‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le ζ₁ ω₁
      exact norm_pos_iff.mp (by linarith)
    have hg_deg : g.degree = ((m + 2 : ℕ) : WithBot ℕ) :=
      (isPolyDeltaDeformation_iff.mp hdef).2.1
    let gHat : K[X] := g /ₘ (X - C ω₁)
    have hgHat_def : IsPolyDeltaDeformation (m + 1) lam fHat gHat := by
      simpa [fHat, gHat] using
        hkappa g hg_deg ω₁ hω₁_ne hω₁
          (hdef.mono ((min_le_left κ δ₁).trans hκ_le_κ₀))
          (hω₁_lt.trans_le hκ_le_κ₀)
    have halHat : IsEpsAligned ε' fHat gHat := hih gHat hgHat_def
    have hg_mul : g = (X - C ω₁) * gHat := (mul_divByMonic_eq_iff_isRoot.mpr hω₁).symm
    have hf_ne : f ≠ 0 := hdef.ne_zero_left
    have hg_ne : g ≠ 0 := hdef.ne_zero_right
    have hfHat_ne : fHat ≠ 0 := halHat.ne_zero_left
    have hf_roots : f.roots = ζ₁ ::ₘ fHat.roots := by
      conv_lhs => rw [← hf_mul]
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero ζ₁) hfHat_ne), roots_X_sub_C,
        Multiset.singleton_add]
    have hal' : IsEpsAligned ε' f g := by
      refine isEpsAligned_iff.mpr ⟨hε'_pos, hf_ne, hg_deg.trans hf.symm, fun ζ hζ ↦ ?_⟩
      rw [countP_mem_ball_mul_X_sub_C hg_ne hg_mul]
      rw [← count_roots, hf_roots, Multiset.count_cons, count_roots]
      by_cases hζ_eq : ζ = ζ₁
      · rw [hζ_eq]
        have hω₁_ball : ω₁ ∈ Metric.ball ζ₁ ε' := by
          simpa [Metric.mem_ball, dist_eq_norm] using hω₁_lt.trans hκ_lt_ε'
        have hhat_le :
            fHat.rootMultiplicity ζ₁ ≤
              @Multiset.countP K (· ∈ Metric.ball ζ₁ ε')
                (fun _ ↦ Classical.propDecidable _) gHat.roots := by
          by_cases hmem : ζ₁ ∈ fHat.roots
          · exact (isEpsAligned_iff.mp halHat).2.2.2 ζ₁ hmem
          · have hrm0 : fHat.rootMultiplicity ζ₁ = 0 :=
              rootMultiplicity_eq_zero fun h ↦ hmem ((mem_roots hfHat_ne).mpr h)
            rw [hrm0]
            exact Nat.zero_le _
        simp only [↓reduceIte, hω₁_ball]
        omega
      · have hζ_hat : ζ ∈ fHat.roots := by
          rw [hf_roots, Multiset.mem_cons] at hζ
          exact hζ.resolve_left hζ_eq
        have hhat_le := (isEpsAligned_iff.mp halHat).2.2.2 ζ hζ_hat
        simp only [hζ_eq, ↓reduceIte, add_zero]
        exact hhat_le.trans (Nat.le_add_right _ _)
    exact hal'.mono hε'_le_ε

/-- For any degree-`n` polynomial `f` over an algebraically closed normed field and any `ε > 0`,
there exists `δ > 0` such that every degree-`n` `δ`-deformation `g` of `f` is `ε`-aligned
to `f`. -/
theorem exists_delta_isEpsAligned
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g → IsEpsAligned ε f g := by
  induction n generalizing f ε with
  | zero =>
    refine exists_delta_isEpsAligned_of_no_nonzero_root hf (fun ζ _ hζ ↦ ?_) hε
    have hf_nat : f.natDegree = 0 := natDegree_eq_of_degree_eq_some hf
    have hmem : ζ ∈ f.roots := (mem_roots (ne_zero_of_coe_le_degree hf.ge)).mpr hζ
    rw [IsAlgClosed.roots_eq_zero_iff_natDegree_eq_zero.mpr hf_nat] at hmem
    simp at hmem
  | succ k ih =>
    by_cases hnz : ∃ ζ₁ : K, ζ₁ ≠ 0 ∧ f.IsRoot ζ₁
    · exact exists_delta_isEpsAligned_succ_of_nonzero_root ih hf hnz hε
    · push Not at hnz
      exact exists_delta_isEpsAligned_of_no_nonzero_root hf hnz hε

/-- For any polynomial `f` of degree `n` (`1 ≤ n`) with a nonzero root over an algebraically
closed normed field and any `ε > 0`, there exists `δ > 0` such that every degree-`n`
`δ`-deformation `g` of `f` is `ε`-aligned to `f`. -/
theorem exists_delta_isEpsAligned_of_exists_nonzero_root
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ} (hn : 1 ≤ n)
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) (hnz : ∃ ζ : K, ζ ≠ 0 ∧ f.IsRoot ζ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g → IsEpsAligned ε f g := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  exact exists_delta_isEpsAligned_succ_of_nonzero_root exists_delta_isEpsAligned hf hnz hε

/-- Over `ℂ`, the polynomial `f = X * (X - 1)` has degree `2` and nonzero root `1`, yet its
deflated quotient `f /ₘ (X - C 1) = X` has only `0` as a root. -/
theorem not_nonzero_root_quotient_witness :
    let f : ℂ[X] := X * (X - 1)
    f.degree = (2 : WithBot ℕ) ∧ (1 : ℂ) ≠ 0 ∧ f.IsRoot 1 ∧
      ∀ ζ : ℂ, (f /ₘ (X - C 1)).IsRoot ζ → ζ = 0 := by
  let f : ℂ[X] := X * (X - 1)
  have hf_monic : f.Monic := monic_X.mul (monic_X_sub_C 1)
  have hf_nat : f.natDegree = 2 := by
    dsimp only [f]
    rw [show (1 : ℂ[X]) = C 1 from C_1.symm, monic_X.natDegree_mul (monic_X_sub_C (1 : ℂ)),
      natDegree_X, natDegree_X_sub_C]
  have hf_deg : f.degree = (2 : WithBot ℕ) := by
    rw [degree_eq_natDegree hf_monic.ne_zero, hf_nat]
    rfl
  have hdiv : f /ₘ (X - C 1) = X := by
    change (X * (X - C (1 : ℂ))) /ₘ (X - C 1) = X
    rw [mul_comm]
    exact mul_divByMonic_cancel_left X (monic_X_sub_C 1)
  refine ⟨hf_deg, one_ne_zero, ?_, fun ζ hζ ↦ ?_⟩
  · simp
  · rw [hdiv, IsRoot, eval_X] at hζ
    exact hζ

end Continuity

section Matchings

/-- For any degree-`n` polynomial `f` over an algebraically closed normed field and any `ε > 0`,
there exists `δ > 0` such that the root multisets of `f` and any degree-`n` `δ`-deformation `g`
are related by `Multiset.Rel (fun z w ↦ ‖z - w‖ < ε)`. -/
theorem exists_delta_rel_roots_norm_sub_lt
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g →
      f.roots.Rel (fun z w ↦ ‖z - w‖ < ε) g.roots := by
  obtain ⟨εsep, hεsep, hsep⟩ := exists_eps_ball_separated f
  let ε' : ℝ := min ε εsep
  have hε' : 0 < ε' := lt_min hε hεsep
  obtain ⟨δ, hδ, halign⟩ := exists_delta_isEpsAligned hf hε'
  refine ⟨δ, hδ, fun g hdef ↦ ?_⟩
  have hal : IsEpsAligned ε' f g := halign g hdef
  have hsep' : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε' ≤ ‖z - w‖ :=
    fun z hz w hw hzw ↦ by linarith [hsep z hz w hw hzw, min_le_right ε εsep]
  have hrel' : f.roots.Rel (fun z w ↦ ‖z - w‖ < ε') g.roots :=
    (isEpsAligned_iff_rel_roots_of_separated hε' hdef.ne_zero_left hal.degree_eq hsep').mp hal
  exact hrel'.mono fun z _ w _ hzw ↦ hzw.trans_le (min_le_left ε εsep)

/-- For any degree-`n` polynomial `f` over an algebraically closed normed field, root enumeration
`ζ` of `f`, and `ε > 0`, there exists `δ > 0` such that for any degree-`n` `δ`-deformation `g`
of `f` and any root enumeration `ω` of `g`, some permutation `σ` makes `ω ∘ σ` an
`ε`-deformation of `ζ`. -/
theorem exists_delta_perm_isSeqDeltaDeformation_roots
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ))
    {ζ : Fin n → K} (hζ : f.roots = Finset.univ.val.map ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g →
      ∀ ω : Fin n → K, g.roots = Finset.univ.val.map ω →
      ∃ σ : Equiv.Perm (Fin n), IsSeqDeltaDeformation ε ζ (ω ∘ σ) := by
  obtain ⟨εsep, hεsep, hsep⟩ := exists_eps_ball_separated f
  let ε' : ℝ := min ε εsep
  have hε' : 0 < ε' := lt_min hε hεsep
  obtain ⟨δ, hδ, halign⟩ := exists_delta_isEpsAligned hf hε'
  refine ⟨δ, hδ, fun g hdef ω hω ↦ ?_⟩
  have hg_deg : g.degree = (n : WithBot ℕ) := (isPolyDeltaDeformation_iff.mp hdef).2.1
  have hsep' : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε' ≤ ‖z - w‖ :=
    fun z hz w hw hzw ↦ by linarith [hsep z hz w hw hzw, min_le_right ε εsep]
  obtain ⟨σ, hσ⟩ :=
    (halign g hdef).exists_perm_isSeqDeltaDeformation_of_separated hf hg_deg hζ hω hsep'
  exact ⟨σ, hσ.mono (min_le_left ε εsep)⟩

end Matchings

section AbsoluteValueTransfer

private theorem isPolyDeltaDeformation_map_toAbs
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {n : ℕ} {δ : ℝ} {f g : K[X]}
    (hf : f.degree = (n : WithBot ℕ)) (hg : g.degree = (n : WithBot ℕ))
    (hδ : 0 < δ) (hcoeff : ∀ i ≤ n, v (g.coeff i - f.coeff i) < δ) :
    IsPolyDeltaDeformation n δ
      (f.map (WithAbs.equiv v).symm.toRingHom)
      (g.map (WithAbs.equiv v).symm.toRingHom) := by
  let e : K ≃+* WithAbs v := (WithAbs.equiv v).symm
  refine isPolyDeltaDeformation_iff.mpr ⟨?_, ?_, hδ, fun i ↦ ?_⟩
  · exact (degree_map f e.toRingHom).trans hf
  · exact (degree_map g e.toRingHom).trans hg
  · rw [coeff_map, coeff_map, ← map_sub]
    change ‖WithAbs.toAbs v (g.coeff i - f.coeff i)‖ < δ
    rw [WithAbs.norm_toAbs_eq]
    exact hcoeff i (Nat.le_of_lt_succ i.isLt)

/-- Unbundled real-absolute-value version of
`Papers.arxiv_2206_13013.exists_delta_isEpsAligned`: for a field `K` that is algebraically
closed and a real absolute value `v : AbsoluteValue K ℝ`, every sufficiently small coefficient
perturbation `g` of degree `n` has at least `f.rootMultiplicity ζ` roots within `v`-distance `ε`
of each root `ζ` of `f`. -/
theorem exists_delta_isEpsAligned_absVal
    {K : Type*} [Field K] [IsAlgClosed K] (v : AbsoluteValue K ℝ)
    {n : ℕ} {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], g.degree = (n : WithBot ℕ) →
      (∀ i ≤ n, v (g.coeff i - f.coeff i) < δ) →
      ∀ ζ ∈ f.roots,
        f.rootMultiplicity ζ ≤
          @Multiset.countP K (fun w ↦ v (w - ζ) < ε)
            (fun _ ↦ Classical.propDecidable _) g.roots := by
  classical
  have : IsAlgClosed (WithAbs v) := isAlgClosed_withAbs v
  let e : K ≃+* WithAbs v := (WithAbs.equiv v).symm
  let f' : (WithAbs v)[X] := f.map e.toRingHom
  have hf' : f'.degree = (n : WithBot ℕ) := (degree_map f e.toRingHom).trans hf
  obtain ⟨δ, hδ, halign⟩ := exists_delta_isEpsAligned hf' hε
  refine ⟨δ, hδ, fun g hg hcoeff ζ hζ ↦ ?_⟩
  let g' : (WithAbs v)[X] := g.map e.toRingHom
  have hg'_def : IsPolyDeltaDeformation n δ f' g' :=
    isPolyDeltaDeformation_map_toAbs v hf hg hδ hcoeff
  have hal := halign g' hg'_def
  have hf'_roots : f'.roots = f.roots.map e :=
    (roots_map_of_injective_of_card_eq_natDegree e.injective
      (IsAlgClosed.splits f).natDegree_eq_card_roots.symm).symm
  have hg'_roots : g'.roots = g.roots.map e :=
    (roots_map_of_injective_of_card_eq_natDegree e.injective
      (IsAlgClosed.splits g).natDegree_eq_card_roots.symm).symm
  have hmult : f.rootMultiplicity ζ = f'.rootMultiplicity (e ζ) :=
    eq_rootMultiplicity_map e.injective ζ
  have hζ' : e ζ ∈ f'.roots := hf'_roots ▸ Multiset.mem_map_of_mem e hζ
  have hbound := (isEpsAligned_iff.mp hal).2.2.2 (e ζ) hζ'
  rw [← hmult] at hbound
  refine hbound.trans_eq ?_
  rw [hg'_roots,
    @Multiset.countP_map K (WithAbs v) e g.roots (· ∈ Metric.ball (e ζ) ε)
      (fun _ ↦ Classical.propDecidable _),
    @Multiset.countP_eq_card_filter K (fun w ↦ v (w - ζ) < ε)
      (fun _ ↦ Classical.propDecidable _) g.roots]
  congr 1
  refine Multiset.filter_congr fun w _ ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  change ‖WithAbs.toAbs v (w - ζ)‖ < ε ↔ v (w - ζ) < ε
  rw [WithAbs.norm_toAbs_eq]

/-- Unbundled real-absolute-value version of
`Papers.arxiv_2206_13013.exists_delta_perm_isSeqDeltaDeformation_roots`: any root enumeration
`ω` of a sufficiently small `v`-coefficient perturbation `g` of `f` admits a permutation `σ`
satisfying `v (ω (σ i) - ζ i) < ε` for all `i : Fin n`. -/
theorem exists_delta_perm_roots_absVal
    {K : Type*} [Field K] [IsAlgClosed K] (v : AbsoluteValue K ℝ)
    {n : ℕ} {f : K[X]} (hf : f.degree = (n : WithBot ℕ))
    {ζ : Fin n → K} (hζ : f.roots = Finset.univ.val.map ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], g.degree = (n : WithBot ℕ) →
      (∀ i ≤ n, v (g.coeff i - f.coeff i) < δ) →
      ∀ ω : Fin n → K, g.roots = Finset.univ.val.map ω →
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, v (ω (σ i) - ζ i) < ε := by
  have : IsAlgClosed (WithAbs v) := isAlgClosed_withAbs v
  let e : K ≃+* WithAbs v := (WithAbs.equiv v).symm
  let f' : (WithAbs v)[X] := f.map e.toRingHom
  have hf' : f'.degree = (n : WithBot ℕ) := (degree_map f e.toRingHom).trans hf
  have hf'_roots : f'.roots = Finset.univ.val.map (e ∘ ζ) := by
    rw [← Multiset.map_map, ← hζ]
    exact (roots_map_of_injective_of_card_eq_natDegree e.injective
      (IsAlgClosed.splits f).natDegree_eq_card_roots.symm).symm
  obtain ⟨δ, hδ, hperm⟩ := exists_delta_perm_isSeqDeltaDeformation_roots hf' hf'_roots hε
  refine ⟨δ, hδ, fun g hg hcoeff ω hω ↦ ?_⟩
  let g' : (WithAbs v)[X] := g.map e.toRingHom
  have hg'_def : IsPolyDeltaDeformation n δ f' g' :=
    isPolyDeltaDeformation_map_toAbs v hf hg hδ hcoeff
  have hg'_roots : g'.roots = Finset.univ.val.map (e ∘ ω) := by
    rw [← Multiset.map_map, ← hω]
    exact (roots_map_of_injective_of_card_eq_natDegree e.injective
      (IsAlgClosed.splits g).natDegree_eq_card_roots.symm).symm
  obtain ⟨σ, hσ⟩ := hperm g' hg'_def (e ∘ ω) hg'_roots
  refine ⟨σ, fun i ↦ ?_⟩
  have hlt := hσ.norm_sub_lt i
  change ‖e (ω (σ i)) - e (ζ i)‖ < ε at hlt
  rw [← map_sub] at hlt
  change ‖WithAbs.toAbs v (ω (σ i) - ζ i)‖ < ε at hlt
  rwa [WithAbs.norm_toAbs_eq] at hlt

end AbsoluteValueTransfer

section Witnesses

/-- Intended-domain witness over `ℂ`: `f = (X - 1) ^ 2 * (X ^ 2 + 1)` has degree `4` and
satisfies both `(1 / 4)`-alignment and root-enumeration permutation matching. -/
theorem complex_continuity_of_roots_witness :
    let f : ℂ[X] := (X - 1) ^ 2 * (X ^ 2 + 1)
    f.degree = (4 : WithBot ℕ) ∧
      (∃ δ > 0, ∀ g : ℂ[X], IsPolyDeltaDeformation 4 δ f g → IsEpsAligned (1 / 4 : ℝ) f g) ∧
      (∃ ζ : Fin 4 → ℂ, f.roots = Finset.univ.val.map ζ ∧
        ∃ δ > 0, ∀ g : ℂ[X], IsPolyDeltaDeformation 4 δ f g →
          ∀ ω : Fin 4 → ℂ, g.roots = Finset.univ.val.map ω →
          ∃ σ : Equiv.Perm (Fin 4), IsSeqDeltaDeformation (1 / 4 : ℝ) ζ (ω ∘ σ)) := by
  let f : ℂ[X] := (X - 1) ^ 2 * (X ^ 2 + 1)
  have hf1_monic : ((X - 1 : ℂ[X]) ^ 2).Monic := (monic_X_sub_C (1 : ℂ)).pow 2
  have hf2_monic : (X ^ 2 + 1 : ℂ[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  have hf_monic : f.Monic := hf1_monic.mul hf2_monic
  have hf_nat : f.natDegree = 4 := by
    dsimp only [f]
    rw [hf1_monic.natDegree_mul hf2_monic, natDegree_pow,
      show (1 : ℂ[X]) = C 1 from C_1.symm, natDegree_X_sub_C, natDegree_X_pow_add_C]
  have hf_deg : f.degree = (4 : WithBot ℕ) := by
    rw [degree_eq_natDegree hf_monic.ne_zero, hf_nat]
    rfl
  obtain ⟨ζ, hζ⟩ := exists_isRootEnumeration_of_degree_eq hf_deg
  exact ⟨hf_deg, exists_delta_isEpsAligned hf_deg (by norm_num),
    ⟨ζ, hζ, exists_delta_perm_isSeqDeltaDeformation_roots hf_deg hζ (by norm_num)⟩⟩

/-- Intended-domain witness over the non-proper nonarchimedean field `PadicAlgCl 2`:
`f = (X - 2) ^ 2 * (X - 1)` has degree `3` and satisfies both `(1 / 4)`-alignment and
root-enumeration permutation matching. -/
theorem padicAlgCl_continuity_of_roots_witness :
    let f : (PadicAlgCl 2)[X] := (X - 2) ^ 2 * (X - 1)
    f.degree = (3 : WithBot ℕ) ∧
      (∃ δ > 0, ∀ g : (PadicAlgCl 2)[X], IsPolyDeltaDeformation 3 δ f g →
        IsEpsAligned (1 / 4 : ℝ) f g) ∧
      (∃ ζ : Fin 3 → PadicAlgCl 2, f.roots = Finset.univ.val.map ζ ∧
        ∃ δ > 0, ∀ g : (PadicAlgCl 2)[X], IsPolyDeltaDeformation 3 δ f g →
          ∀ ω : Fin 3 → PadicAlgCl 2, g.roots = Finset.univ.val.map ω →
          ∃ σ : Equiv.Perm (Fin 3), IsSeqDeltaDeformation (1 / 4 : ℝ) ζ (ω ∘ σ)) := by
  let f : (PadicAlgCl 2)[X] := (X - 2) ^ 2 * (X - 1)
  have hf1_monic : ((X - 2 : (PadicAlgCl 2)[X]) ^ 2).Monic :=
    (monic_X_sub_C (2 : PadicAlgCl 2)).pow 2
  have hf2_monic : (X - 1 : (PadicAlgCl 2)[X]).Monic := monic_X_sub_C (1 : PadicAlgCl 2)
  have hf_monic : f.Monic := hf1_monic.mul hf2_monic
  have hf_nat : f.natDegree = 3 := by
    have h1 : (X - 2 : (PadicAlgCl 2)[X]).natDegree = 1 := natDegree_X_sub_C (2 : PadicAlgCl 2)
    have h2 : (X - 1 : (PadicAlgCl 2)[X]).natDegree = 1 := natDegree_X_sub_C (1 : PadicAlgCl 2)
    rw [hf1_monic.natDegree_mul hf2_monic, natDegree_pow, h1, h2]
  have hf_deg : f.degree = (3 : WithBot ℕ) := by
    rw [degree_eq_natDegree hf_monic.ne_zero, hf_nat]
    rfl
  obtain ⟨ζ, hζ⟩ := exists_isRootEnumeration_of_degree_eq hf_deg
  exact ⟨hf_deg, exists_delta_isEpsAligned hf_deg (by norm_num),
    ⟨ζ, hζ, exists_delta_perm_isSeqDeltaDeformation_roots hf_deg hζ (by norm_num)⟩⟩

/-- Intended-domain witness over `ℂ_[2]`: `f = (X - 2) ^ 2 * (X - 1)` has degree `3` and
satisfies `(1 / 8)`-alignment. -/
theorem padicComplex_continuity_of_roots_witness :
    let f : ℂ_[2][X] := (X - 2) ^ 2 * (X - 1)
    f.degree = (3 : WithBot ℕ) ∧
      ∃ δ > 0, ∀ g : ℂ_[2][X], IsPolyDeltaDeformation 3 δ f g →
        IsEpsAligned (1 / 8 : ℝ) f g := by
  let f : ℂ_[2][X] := (X - 2) ^ 2 * (X - 1)
  have hf1_monic : ((X - 2 : ℂ_[2][X]) ^ 2).Monic := (monic_X_sub_C (2 : ℂ_[2])).pow 2
  have hf2_monic : (X - 1 : ℂ_[2][X]).Monic := monic_X_sub_C (1 : ℂ_[2])
  have hf_monic : f.Monic := hf1_monic.mul hf2_monic
  have hf_nat : f.natDegree = 3 := by
    have h1 : (X - 2 : ℂ_[2][X]).natDegree = 1 := natDegree_X_sub_C (2 : ℂ_[2])
    have h2 : (X - 1 : ℂ_[2][X]).natDegree = 1 := natDegree_X_sub_C (1 : ℂ_[2])
    rw [hf1_monic.natDegree_mul hf2_monic, natDegree_pow, h1, h2]
  have hf_deg : f.degree = (3 : WithBot ℕ) := by
    rw [degree_eq_natDegree hf_monic.ne_zero, hf_nat]
    rfl
  exact ⟨hf_deg, exists_delta_isEpsAligned hf_deg (by norm_num)⟩

/-- Intended-domain witness over `ℂ` for `ContRoot:theorem:AllRootsSimple`:
`f = (X - 1) * (X ^ 2 + 1)` has degree `3` and only simple roots (`f.Separable`), and
sufficiently small `δ`-deformations remain separable (`g.Separable` and `g.roots.Nodup`) with
every root of `f` approximated within `1 / 4`. -/
theorem complex_allRootsSimple_witness :
    let f : ℂ[X] := (X - 1) * (X ^ 2 + 1)
    f.degree = (3 : WithBot ℕ) ∧ f.Separable ∧
      ∃ δ > 0, ∀ g : ℂ[X], IsPolyDeltaDeformation 3 δ f g →
        g.Separable ∧ g.roots.Nodup ∧
          ∀ ζ : ℂ, f.IsRoot ζ → ∃ ω : ℂ, g.IsRoot ω ∧ ‖ω - ζ‖ < (1 / 4 : ℝ) := by
  let f : ℂ[X] := (X - 1) * (X ^ 2 + 1)
  have hf1_monic : (X - 1 : ℂ[X]).Monic := monic_X_sub_C (1 : ℂ)
  have hf2_monic : (X ^ 2 + 1 : ℂ[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  have hf_monic : f.Monic := hf1_monic.mul hf2_monic
  have hf_nat : f.natDegree = 3 := by
    dsimp only [f]
    rw [hf1_monic.natDegree_mul hf2_monic,
      show (1 : ℂ[X]) = C 1 from C_1.symm, natDegree_X_sub_C, natDegree_X_pow_add_C]
  have hf_deg : f.degree = (3 : WithBot ℕ) := by
    rw [degree_eq_natDegree hf_monic.ne_zero, hf_nat]
    rfl
  have hf_sep : f.Separable := by
    have hsep1 : (X - C (1 : ℂ)).Separable := separable_X_sub_C
    have hsep2 : (X ^ 2 + 1 : ℂ[X]).Separable := by
      simpa only [map_neg, map_one, sub_neg_eq_add] using
        separable_X_pow_sub_C (-1 : ℂ) (by norm_num) (by norm_num)
    have hcop : IsCoprime (X - C (1 : ℂ)) (X ^ 2 + 1) := by
      refine ⟨-C (2⁻¹ : ℂ) * (X + 1), C (2⁻¹ : ℂ), ?_⟩
      calc
        -C (2⁻¹ : ℂ) * (X + 1) * (X - C 1) + C (2⁻¹ : ℂ) * (X ^ 2 + 1)
            = C (2⁻¹ : ℂ) * (-(X + 1) * (X - 1) + (X ^ 2 + 1)) := by
              rw [C_1]; ring
        _ = C (2⁻¹ : ℂ) * C (2 : ℂ) := by
              rw [show (-(X + 1) * (X - 1) + (X ^ 2 + 1) : ℂ[X]) = 2 by ring, map_ofNat]
        _ = 1 := by
              rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    simpa only [f, C_1] using hsep1.mul hsep2 hcop
  obtain ⟨δ, hδ, hg⟩ :=
    exists_delta_separable_forall_isRoot_exists_isRoot_norm_lt
      hf_deg hf_sep (ε := (1 / 4 : ℝ)) (by norm_num)
  refine ⟨hf_deg, hf_sep, δ, hδ, fun g hdef ↦ ?_⟩
  obtain ⟨hg_sep, hroots⟩ := hg g hdef
  exact ⟨hg_sep, Polynomial.nodup_roots hg_sep, hroots⟩

end Witnesses

end Papers.arxiv_2206_13013
