module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, "Calculus rules for proximal
ε-subdifferentials and inexact proximity operators for weakly convex functions", arXiv:2211.14525v2
(2024-04-23), https://arxiv.org/abs/2211.14525. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.VariationalAnalysis.ProximalEpsSubdiff
public import Papers.arxiv_2211_14525.Paraconvexity

/-!
# Global Proximal $\varepsilon$-Subdifferentials, Weak Convexity, and Fermat's Rule

Formalization of the second half of Section 2 of
Bednarczuk–Bruccola–Scrivanti–Tran, *Calculus rules for proximal $\varepsilon$-subdifferentials and
inexact proximity operators for weakly convex functions* (`arXiv:2211.14525v2`), bridging the
paper's global proximal $\varepsilon$-subdifferentials, $\rho$-weak convexity, effective domain
theorem, $\varepsilon$-solutions, $\varepsilon$-$C$-critical points, the $2$-paraconvex example
$f(x) = ||x|^2 - 1|$, and Fermat's rule to the canonical `VariationalAnalysis` carriers
(`VariationalAnalysis.proxEpsSubdiff`, `VariationalAnalysis.IsWeaklyConvexEReal`,
`VariationalAnalysis.IsGammaRho`, `VariationalAnalysis.IsEpsSolution`, and
`VariationalAnalysis.IsEpsCritical`).

## Main declarations

* `Papers.arxiv_2211_14525.proxEpsSubdiff_mono`,
  `Papers.arxiv_2211_14525.nonneg_of_mem_proxEpsSubdiff`,
  `Papers.arxiv_2211_14525.proxEpsSubdiff_zero_modulus`,
  `Papers.arxiv_2211_14525.mem_proxEpsSubdiff_zero_iff_toDual_mem_globalGamma`:
  monotonicity, nonnegativity, convex specialization, and dual-space identification for
  `VariationalAnalysis.proxEpsSubdiff`.
* `Papers.arxiv_2211_14525.isWeaklyConvexEReal_zero_iff`,
  `Papers.arxiv_2211_14525.isWeaklyConvexEReal_iff_isGammaParaconvexWith`,
  `Papers.arxiv_2211_14525.dom_proxEpsSubdiff_eq_dom_of_pos`,
  `Papers.arxiv_2211_14525.dom_proxEpsSubdiff_eq_dom_of_isGammaRho`:
  weak convexity characterizations and the effective domain theorem on Hilbert spaces.
* `Papers.arxiv_2211_14525.mem_epsSolution_iff_of_isProper`,
  `Papers.arxiv_2211_14525.isEpsCritical_of_isEpsSolution`,
  `Papers.arxiv_2211_14525.epsSolution_subset_epsCritical`: $\varepsilon$-solutions,
  $\varepsilon$-$C$-critical points, and Fermat's rule.
* `Papers.arxiv_2211_14525.exampleTwoFun`,
  `Papers.arxiv_2211_14525.exampleTwoFun_def`,
  `Papers.arxiv_2211_14525.exampleTwoFun_apply`,
  `Papers.arxiv_2211_14525.exampleTwoFun_eq_max`,
  `Papers.arxiv_2211_14525.exampleTwoFun_isWeaklyConvexEReal`,
  `Papers.arxiv_2211_14525.exampleTwoFun_isGammaParaconvexWith`,
  `Papers.arxiv_2211_14525.exampleTwoFun_isGammaRho`,
  `Papers.arxiv_2211_14525.zero_mem_globalGammaSubdifferential_exampleTwoFun`,
  `Papers.arxiv_2211_14525.zero_mem_proxEpsSubdiff_exampleTwoFun`,
  `Papers.arxiv_2211_14525.zero_isEpsCritical_exampleTwoFun`:
  $2$-paraconvexity ($C = 1$), $2$-weak convexity, and $1$-criticality at $x_0 = 0$ for
  $f(x) = ||x|^2 - 1|$.

## Source correspondence

*  (`eccarx.tex` lines 324–332):
  `mem_proxEpsSubdiff_zero_iff_toDual_mem_globalGamma`, `proxEpsSubdiff_zero_zero`.
* , `\eqref{eq: mono}` (`eccarx.tex` lines 339–353):
  `VariationalAnalysis.proxEpsSubdiff`, `proxEpsSubdiff_mono`, `nonneg_of_mem_proxEpsSubdiff`,
  `proxEpsSubdiff_eq_empty_of_neg`, `proxEpsSubdiff_zero_modulus`.
* Weak convexity characterization (`eccarx.tex` lines 355–357):
  `VariationalAnalysis.IsWeaklyConvexEReal`, `isWeaklyConvexEReal_zero_iff`,
  `isWeaklyConvexEReal_iff_isGammaParaconvexWith`.
*  (`eccarx.tex` lines 369–405):
  `mem_proxEpsSubdiff_iff_add_smul_mem_epsSubdifferential`,
  `proxEpsSubdiff_eq_image_sub_smul`,
  `dom_proxEpsSubdiff_eq_dom_epsSubdifferential`,
  `dom_proxEpsSubdiff_subset_dom`,
  `dom_proxEpsSubdiff_eq_dom_of_pos`,
  `dom_proxEpsSubdiff_eq_dom_of_isGammaRho`.
* , , ,
   (`eccarx.tex` lines 408–468): `VariationalAnalysis.IsEpsSolution`,
  `mem_epsSolution_iff_of_isProper`, `VariationalAnalysis.IsEpsCritical`,
  `exampleTwoFun`, `exampleTwoFun_def`, `exampleTwoFun_apply`, `exampleTwoFun_eq_max`,
  `exampleTwoFun_isWeaklyConvexEReal`, `exampleTwoFun_isGammaParaconvexWith`,
  `exampleTwoFun_isGammaRho`, `zero_mem_globalGammaSubdifferential_exampleTwoFun`,
  `zero_mem_proxEpsSubdiff_exampleTwoFun`, `zero_isEpsCritical_exampleTwoFun`,
  `isEpsCritical_of_isEpsSolution`, `epsSolution_subset_epsCritical`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2211_14525

/-! ### Global proximal `ε`-subdifferentials -/

section ProximalEpsSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Monotonicity in `(ε, C)`** (`\eqref{eq: mono}`):
for `ε ≤ ε'` and `C ≤ C'`, `\partial^ε_{(2, C)} f(x₀) ⊆ \partial^{ε'}_{(2, C')} f(x₀)`. -/
@[gcongr]
theorem proxEpsSubdiff_mono {C C' ε ε' : ℝ} (hε : ε ≤ ε') (hC : C ≤ C') {f : H → EReal}
    {x₀ : H} :
    VariationalAnalysis.proxEpsSubdiff C ε f x₀ ⊆
      VariationalAnalysis.proxEpsSubdiff C' ε' f x₀ :=
  (VariationalAnalysis.proxEpsSubdiff_mono_eps hε).trans
    (VariationalAnalysis.proxEpsSubdiff_mono_const hC)

/-- If `VariationalAnalysis.proxEpsSubdiff C ε f x₀` is nonempty, then `0 ≤ ε`. -/
theorem nonneg_of_mem_proxEpsSubdiff {C ε : ℝ} {f : H → EReal} {x₀ v : H}
    (h : v ∈ VariationalAnalysis.proxEpsSubdiff C ε f x₀) : 0 ≤ ε := by
  have hself := h.2.2 x₀
  simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_sub] at hself
  rw [← EReal.coe_toReal h.2.1 h.1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hself
  linarith

/-- For `ε < 0`, `VariationalAnalysis.proxEpsSubdiff C ε f x₀` is empty. -/
theorem proxEpsSubdiff_eq_empty_of_neg {C ε : ℝ} (hε : ε < 0) (f : H → EReal) (x₀ : H) :
    VariationalAnalysis.proxEpsSubdiff C ε f x₀ = ∅ :=
  eq_empty_of_forall_notMem fun _ hy ↦
    (not_le_of_gt hε) (nonneg_of_mem_proxEpsSubdiff hy)

/-- Real-representative inequality characterization of `VariationalAnalysis.proxEpsSubdiff`. -/
theorem mem_proxEpsSubdiff_iff_forall_toReal_add_sub_le {C ε : ℝ} {f : H → EReal}
    (hbot : ∀ x : H, f x ≠ ⊥) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {v : H} :
    v ∈ VariationalAnalysis.proxEpsSubdiff C ε f x₀ ↔
      ∀ x : H, f x ≠ ⊤ →
        (f x₀).toReal + (⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε) ≤ (f x).toReal := by
  have key (x : H) (hx : f x ≠ ⊤) :
      f x₀ + ((⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ f x ↔
        (f x₀).toReal + (⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε) ≤ (f x).toReal := by
    conv_lhs => rw [← EReal.coe_toReal hx₀ (hbot x₀), ← EReal.coe_toReal hx (hbot x)]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [VariationalAnalysis.mem_proxEpsSubdiff_iff]
  refine ⟨fun h x hx ↦ (key x hx).1 (h.2.2 x), fun h ↦ ⟨hbot x₀, hx₀, fun x ↦ ?_⟩⟩
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · rw [hx]; exact le_top
  · exact (key x hx).2 (h x hx)

/-- Real-representative inequality from membership in `VariationalAnalysis.proxEpsSubdiff`. -/
theorem toReal_add_sub_le_toReal_of_mem_proxEpsSubdiff {C ε : ℝ} {f : H → EReal} {x₀ v : H}
    (h : v ∈ VariationalAnalysis.proxEpsSubdiff C ε f x₀) {x : H} (hx : f x ≠ ⊤) :
    (f x₀).toReal + (⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε) ≤ (f x).toReal :=
  (mem_proxEpsSubdiff_iff_forall_toReal_add_sub_le
    (VariationalAnalysis.apply_ne_bot_of_mem_proxEpsSubdiff h) h.2.1).1 h x hx

/-- At `C = 0`, `VariationalAnalysis.proxEpsSubdiff 0 ε f x₀` coincides with
`TauCeti.epsSubdifferential (innerₗ H) f ε x₀`. -/
@[simp, grind =]
theorem proxEpsSubdiff_zero_modulus (f : H → EReal) (ε : ℝ) (x₀ : H) :
    VariationalAnalysis.proxEpsSubdiff 0 ε f x₀ =
      TauCeti.epsSubdifferential (innerₗ H) f ε x₀ := by
  ext v
  simp only [VariationalAnalysis.mem_proxEpsSubdiff_iff, TauCeti.mem_epsSubdifferential_iff,
    zero_mul, sub_zero, innerₗ_apply_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [real_inner_comm (x - x₀) v]

/-- At `C = 0` and `ε = 0`, `VariationalAnalysis.proxEpsSubdiff 0 0 f x₀` equals
`TauCeti.subdifferential (innerₗ H) f x₀`. -/
theorem proxEpsSubdiff_zero_zero (f : H → EReal) (x₀ : H) :
    VariationalAnalysis.proxEpsSubdiff 0 0 f x₀ = TauCeti.subdifferential (innerₗ H) f x₀ := by
  rw [proxEpsSubdiff_zero_modulus, TauCeti.epsSubdifferential_zero]

/-- On a real Hilbert space `H`, `v ∈ VariationalAnalysis.proxEpsSubdiff C 0 f x₀` holds iff
`InnerProductSpace.toDual ℝ H v ∈ globalGammaSubdifferential 2 C f x₀`. -/
theorem mem_proxEpsSubdiff_zero_iff_toDual_mem_globalGamma [CompleteSpace H] {C : ℝ}
    {f : H → EReal} {x₀ v : H} :
    v ∈ VariationalAnalysis.proxEpsSubdiff C 0 f x₀ ↔
      InnerProductSpace.toDual ℝ H v ∈ globalGammaSubdifferential 2 C f x₀ := by
  simp [VariationalAnalysis.mem_proxEpsSubdiff_iff, mem_globalGammaSubdifferential_iff,
    InnerProductSpace.toDual_apply_apply]

end ProximalEpsSubdiff

/-! ### Weak convexity and domain theorem on Hilbert spaces -/

section WeaklyConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At `ρ = 0` with `∀ x, f x ≠ ⊥`, `VariationalAnalysis.IsWeaklyConvexEReal 0 f` is convexity
of the real epigraph of `f`. -/
theorem isWeaklyConvexEReal_zero_iff {f : H → EReal} (hbot : ∀ x : H, f x ≠ ⊥) :
    VariationalAnalysis.IsWeaklyConvexEReal 0 f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
  rw [VariationalAnalysis.isWeaklyConvexEReal_iff_convex_epigraph_add hbot]
  simp

/-- Equivalence between `VariationalAnalysis.IsWeaklyConvexEReal ρ f` (`0 < ρ`) and
`2`-paraconvexity with constant `ρ / 2`. -/
theorem isWeaklyConvexEReal_iff_isGammaParaconvexWith {ρ : ℝ} (hρ : 0 < ρ) {f : H → EReal} :
    VariationalAnalysis.IsWeaklyConvexEReal ρ f ↔ IsGammaParaconvexWith 2 (ρ / 2) f := by
  rw [VariationalAnalysis.isWeaklyConvexEReal_iff, isGammaParaconvexWith_iff]
  have hρ0 : 0 ≤ ρ := hρ.le
  have hhalf : 0 < ρ / 2 := half_pos hρ
  simp only [hρ0, true_and, (two_pos : (0 : ℝ) < 2), hhalf, Real.rpow_two]
  constructor
  · intro h x y lam hlam
    refine (h x y lam (1 - lam) hlam.1 (sub_nonneg.2 hlam.2) (add_sub_cancel lam 1)).trans_eq ?_
    rw [show lam * (1 - lam) * (ρ / 2) = ρ / 2 * lam * (1 - lam) by ring]
  · intro h x y a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    refine (h x y a ⟨ha, by linarith⟩).trans_eq ?_
    rw [show ρ / 2 * a * (1 - a) = a * (1 - a) * (ρ / 2) by ring]

end WeaklyConvex

/-! ### Effective domain of `∂^ε_{(2, ρ/2)} f` -/

section DomainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic shift equivalence (`\eqref{eq: subdiff_eq:2}` pointwise):
`v ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀` iff
`v + ρ • x₀ ∈ TauCeti.epsSubdifferential (innerₗ H) (f + (ρ/2)‖·‖²) ε x₀`. -/
theorem mem_proxEpsSubdiff_iff_add_smul_mem_epsSubdifferential
    (ρ : ℝ) (f : H → EReal) (ε : ℝ) (x₀ v : H) :
    v ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀ ↔
      v + ρ • x₀ ∈ TauCeti.epsSubdifferential (innerₗ H)
        (fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x₀ := by
  rw [VariationalAnalysis.mem_proxEpsSubdiff_iff, TauCeti.mem_epsSubdifferential_iff]
  rcases eq_or_ne (f x₀) ⊥ with hbot | hbot
  · simp [hbot]
  rcases eq_or_ne (f x₀) ⊤ with htop | htop
  · simp only [htop, ne_eq, not_true_eq_false, false_and, and_false, EReal.top_add_coe]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r := ⟨(f x₀).toReal, (EReal.coe_toReal htop hbot).symm⟩
  simp only [hr, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    ← EReal.coe_add, innerₗ_apply_apply]
  refine forall_congr' fun x ↦ ?_
  induction f x using EReal.rec with
  | bot =>
    simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top =>
    simp only [EReal.top_add_coe, le_top]
  | coe s =>
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq : ρ / 2 * ‖x‖ ^ 2 - ρ / 2 * ‖x₀‖ ^ 2 =
        ⟪x - x₀, ρ • x₀⟫ + ρ / 2 * ‖x - x₀‖ ^ 2 := by
      rw [real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
        norm_sub_sq_real]
      ring
    rw [inner_add_right, real_inner_comm v (x - x₀)]
    constructor <;> intro h <;> linarith

/-- Quadratic shift set identity (`\eqref{eq: subdiff_eq:2}`):
`VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀` equals
`(fun w ↦ w - ρ • x₀) '' TauCeti.epsSubdifferential (innerₗ H) (f + (ρ/2)‖·‖²) ε x₀`. -/
theorem proxEpsSubdiff_eq_image_sub_smul (ρ : ℝ) (f : H → EReal) (ε : ℝ) (x₀ : H) :
    VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀ =
      (fun w : H ↦ w - ρ • x₀) ''
        TauCeti.epsSubdifferential (innerₗ H)
          (fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x₀ := by
  ext v
  rw [mem_proxEpsSubdiff_iff_add_smul_mem_epsSubdifferential]
  exact ⟨fun hv ↦ ⟨v + ρ • x₀, hv, add_sub_cancel_right v _⟩,
    fun ⟨w, hw, hweq⟩ ↦ by simpa [← hweq] using hw⟩

/-- Effective-domain shift equality:
`\dom \partial^ε_{(2, ρ/2)} f = \dom \partial^ε_0 (f + (ρ/2)‖·‖²)`. -/
theorem dom_proxEpsSubdiff_eq_dom_epsSubdifferential (ρ : ℝ) (f : H → EReal) (ε : ℝ) :
    {x₀ : H | (VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀).Nonempty} =
      {x₀ : H | (TauCeti.epsSubdifferential (innerₗ H)
        (fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x₀).Nonempty} := by
  ext x₀
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, proxEpsSubdiff_eq_image_sub_smul]
  simp

/-- Effective-domain inclusion:
`\dom \partial^ε_{(2, C)} f ⊆ \dom f`. -/
theorem dom_proxEpsSubdiff_subset_dom (C : ℝ) (f : H → EReal) (ε : ℝ) :
    {x₀ : H | (VariationalAnalysis.proxEpsSubdiff C ε f x₀).Nonempty} ⊆ {x₀ : H | f x₀ ≠ ⊤} :=
  fun _ ⟨_, hv⟩ ↦ hv.2.1

/-- **Effective-domain theorem for proximal `ε`-subdifferentials**:
on a real Hilbert space `H`, if `f : H → EReal` is lower semicontinuous, never takes `⊥`, and
satisfies `VariationalAnalysis.IsWeaklyConvexEReal ρ f`, then for every `ε > 0`,
`\dom \partial^ε_{(2, ρ/2)} f = \dom f`. -/
theorem dom_proxEpsSubdiff_eq_dom_of_pos [CompleteSpace H] {ρ : ℝ} {f : H → EReal}
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x : H, f x ≠ ⊥)
    (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f) {ε : ℝ} (hε : 0 < ε) :
    {x₀ : H | (VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀).Nonempty} =
      {x₀ : H | f x₀ ≠ ⊤} := by
  refine Subset.antisymm (dom_proxEpsSubdiff_subset_dom (ρ / 2) f ε) ?_
  intro x₀ hx₀
  exact (VariationalAnalysis.proxEpsSubdiff_nonempty_iff_ne_top
    ⟨TauCeti.isProper_iff.2 ⟨hbot, x₀, hx₀⟩, hlsc, hf⟩ hε).2 hx₀

/-- **Effective-domain theorem for `Γ_ρ(H)` functionals**:
for `hh : VariationalAnalysis.IsGammaRho ρ f` and `ε > 0`,
`\dom \partial^ε_{(2, ρ/2)} f = \dom f`. -/
theorem dom_proxEpsSubdiff_eq_dom_of_isGammaRho [CompleteSpace H] {ρ : ℝ} {f : H → EReal}
    (hh : VariationalAnalysis.IsGammaRho ρ f) {ε : ℝ} (hε : 0 < ε) :
    {x₀ : H | (VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x₀).Nonempty} =
      {x₀ : H | f x₀ ≠ ⊤} :=
  VariationalAnalysis.setOf_proxEpsSubdiff_nonempty_eq hh hε

end DomainTheorem

/-! ### `ε`-solutions, `ε`-`C`-critical points, and Fermat's rule -/

section EpsSolutionAndCrit

/-- For a proper functional `f`, `VariationalAnalysis.IsEpsSolution ε f xε` holds iff
`∀ x : X, f xε ≤ f x + ε`. -/
theorem mem_epsSolution_iff_of_isProper {X : Type*} {f : X → EReal} (hf : TauCeti.IsProper f)
    {ε : ℝ} {xε : X} :
    VariationalAnalysis.IsEpsSolution ε f xε ↔ ∀ x : X, f xε ≤ f x + (ε : EReal) := by
  rw [VariationalAnalysis.isEpsSolution_iff]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hf.ne_bot xε, ?_, h⟩⟩
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  exact ne_top_of_le_ne_top (EReal.add_ne_top hx₀ (EReal.coe_ne_top ε)) (h x₀)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Fermat's rule**: every `ε`-solution of `f` is an `ε`-`C`-critical
point of `f` for every `C ≥ 0`. -/
theorem isEpsCritical_of_isEpsSolution {C : ℝ} (hC : 0 ≤ C) {f : H → EReal} {ε : ℝ} {xε : H}
    (hxε : VariationalAnalysis.IsEpsSolution ε f xε) :
    VariationalAnalysis.IsEpsCritical C ε f xε := by
  rcases hxε with ⟨hbot, htop, hmin⟩
  refine ⟨hbot, htop, fun x ↦ ?_⟩
  simp only [inner_zero_left, zero_sub]
  have hle : f xε + -(ε : EReal) ≤ f x := by
    simpa only [sub_eq_add_neg] using EReal.sub_le_of_le_add (hmin x)
  have hquad : ((-(C * ‖x - xε‖ ^ 2) - ε : ℝ) : EReal) ≤ (-(ε : EReal)) := by
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ C * ‖x - xε‖ ^ 2 := mul_nonneg hC (sq_nonneg _)
    linarith
  exact (add_le_add le_rfl hquad).trans hle

/-- Set-inclusion form of **Fermat's rule**: for `C ≥ 0`,
`{x | VariationalAnalysis.IsEpsSolution ε f x} ⊆ {x | VariationalAnalysis.IsEpsCritical C ε f x}`.
-/
theorem epsSolution_subset_epsCritical {C : ℝ} (hC : 0 ≤ C) (f : H → EReal) (ε : ℝ) :
    {x : H | VariationalAnalysis.IsEpsSolution ε f x} ⊆
      {x : H | VariationalAnalysis.IsEpsCritical C ε f x} :=
  fun _ hx ↦ isEpsCritical_of_isEpsSolution hC hx

end EpsSolutionAndCrit

/-! ### `2`-paraconvexity and criticality of `||x|^2 - 1|` -/

section ExampleTwo

/-- The `2`-paraconvex, `2`-weakly convex function `f(x) = ||x|^2 - 1|` on `ℝ`. -/
@[expose] def exampleTwoFun (x : ℝ) : EReal := ((|(|x| ^ 2 - 1)| : ℝ) : EReal)

/-- Definitional unfolding of `exampleTwoFun`. -/
theorem exampleTwoFun_def :
    exampleTwoFun = fun x : ℝ ↦ ((|(|x| ^ 2 - 1)| : ℝ) : EReal) := rfl

/-- Evaluation of `exampleTwoFun`. -/
@[simp, grind =]
theorem exampleTwoFun_apply (x : ℝ) :
    exampleTwoFun x = ((|(|x| ^ 2 - 1)| : ℝ) : EReal) := rfl

/-- Piecewise quadratic representation of `exampleTwoFun`:
`f(x) = max {x^2 - 1, -x^2 + 1}`. -/
theorem exampleTwoFun_eq_max (x : ℝ) :
    exampleTwoFun x = ((max (x ^ 2 - 1) (-x ^ 2 + 1) : ℝ) : EReal) := by
  rw [exampleTwoFun_apply, sq_abs, abs_eq_max_neg]
  congr 2
  ring

private lemma exampleTwoFun_eq_abs_mul_sub :
    exampleTwoFun = fun x : ℝ ↦ ((|(x - (-1)) * (x - 1)| : ℝ) : EReal) := by
  ext x
  rw [exampleTwoFun_apply, sq_abs]
  congr 2
  ring

/-- The function `f(x) = ||x|^2 - 1|` is `2`-weakly convex. -/
theorem exampleTwoFun_isWeaklyConvexEReal :
    VariationalAnalysis.IsWeaklyConvexEReal 2 exampleTwoFun := by
  rw [exampleTwoFun_eq_abs_mul_sub]
  exact (VariationalAnalysis.isGammaRho_abs_mul_sub (-1) 1).isWeaklyConvexEReal

/-- The function `f(x) = ||x|^2 - 1|` is `(2, 1)`-paraconvex. -/
theorem exampleTwoFun_isGammaParaconvexWith : IsGammaParaconvexWith 2 1 exampleTwoFun := by
  have h := (isWeaklyConvexEReal_iff_isGammaParaconvexWith (ρ := 2) two_pos
    (f := exampleTwoFun)).1 exampleTwoFun_isWeaklyConvexEReal
  rwa [div_self two_ne_zero] at h

/-- The function `f(x) = ||x|^2 - 1|` belongs to `Γ_2(ℝ)`. -/
theorem exampleTwoFun_isGammaRho : VariationalAnalysis.IsGammaRho 2 exampleTwoFun := by
  rw [exampleTwoFun_eq_abs_mul_sub]
  exact VariationalAnalysis.isGammaRho_abs_mul_sub (-1) 1

/-- At `x₀ = 0`, `0 ∈ ∂_{(2, 1)} f(0)` for `f(x) = ||x|^2 - 1|`. -/
theorem zero_mem_globalGammaSubdifferential_exampleTwoFun :
    (0 : StrongDual ℝ ℝ) ∈ globalGammaSubdifferential 2 1 exampleTwoFun 0 := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩
  rw [exampleTwoFun_apply 0, exampleTwoFun_eq_max x, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [zero_apply, sub_zero, Real.norm_eq_abs, Real.rpow_two, abs_zero, sq_abs,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, abs_neg, abs_one, one_mul]
  linarith [le_max_right (x ^ 2 - 1) (-x ^ 2 + 1)]

/-- At `x₀ = 0`, `0 ∈ ∂^0_{(2, 1)} f(0)` for `f(x) = ||x|^2 - 1|`. -/
theorem zero_mem_proxEpsSubdiff_exampleTwoFun :
    (0 : ℝ) ∈ VariationalAnalysis.proxEpsSubdiff 1 0 exampleTwoFun 0 := by
  rw [mem_proxEpsSubdiff_zero_iff_toDual_mem_globalGamma, map_zero]
  exact zero_mem_globalGammaSubdifferential_exampleTwoFun

/-- `x₀ = 0` is `1`-critical (`0 ∈ ∂^0_{(2, 1)} f(0)`) for `f(x) = ||x|^2 - 1|`. -/
theorem zero_isEpsCritical_exampleTwoFun :
    VariationalAnalysis.IsEpsCritical 1 0 exampleTwoFun 0 :=
  VariationalAnalysis.isEpsCritical_iff.2 zero_mem_proxEpsSubdiff_exampleTwoFun

end ExampleTwo

end Papers.arxiv_2211_14525

end

end
