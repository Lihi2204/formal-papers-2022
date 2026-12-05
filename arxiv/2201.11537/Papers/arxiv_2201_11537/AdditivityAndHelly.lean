module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Norm
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Regularity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Additivity, Failure of Quasi-Subadditivity, Maximal Operator Criterion, and Helly Selection

Formalizes Theorems 2.12–2.14, Lemma 2.2, Remark 2.3, the Hardy–Littlewood maximal operator
reformulation (`main.tex:455–471`), and the step-function example (`main.tex:472`) of Ani
Ozbetelashvili and Shalva Zviadadze, *"On the generalized Wiener bounded variation spaces with
$p$-variable"*, `arXiv:2201.11537v1` (CC0 1.0).

## Main declarations

- `Papers.arxiv_2201_11537.wbv_superadditive`: Theorem 2.12 (`main.tex:382–407`,
  ), superadditivity $V_a^c(p, f) + V_c^b(p, f) \le V_a^b(p, f)$.
- `Papers.arxiv_2201_11537.wbv_failure_of_quasi_subadditivity`: Theorem 2.13 (`main.tex:419–453`),
  failure of $V_a^b(p, f) \le C(V_a^x(p, f) + V_x^b(p, f))$ whenever
  $\bar{p}_-^x(a; b) < \max\{\bar{p}_-^x(a; x), \bar{p}_-^x(x; b)\}$.
- `Papers.arxiv_2201_11537.localHLMaximal`,
  `Papers.arxiv_2201_11537.localHLMaximalLeft`,
  `Papers.arxiv_2201_11537.localHLMaximalRight`,
  `Papers.arxiv_2201_11537.hardyLittlewoodMaximal_reformulation`: exact reformulation
  (`main.tex:455–471`) of the failure criterion in terms of the two-sided and one-sided
  Hardy–Littlewood maximal operators applied to $1/p$.
- `Papers.arxiv_2201_11537.step_exponent_satisfies_failure_cond`: verification (`main.tex:472`)
  that $p(t) = 10\,\chi_{[a, (a+b)/2]}(t) + 2\,\chi_{((a+b)/2, b]}(t)$ satisfies the failure
  criterion at $x = (a + b) / 2$.
- `Papers.arxiv_2201_11537.wbv_variation_monotone`: Lemma 2.2 and Remark 2.3
  (`main.tex:474–495`, ), monotonicity of
  $x \mapsto V_a^x(p, f)$ on $[a, b]$ for all functions $f$.
- `Papers.arxiv_2201_11537.wbv_helly_selection`: Theorem 2.14 (`main.tex:499–548`,
  ), Helly's principle of choice in $WBV_{p(\cdot)}[a, b]$.

## Source correspondence

- `main.tex:382–407` (Theorem 2.12): `wbv_superadditive`
- `main.tex:419–453` (Theorem 2.13): `wbv_failure_of_quasi_subadditivity`
- `main.tex:455–471`: `localHLMaximal`, `localHLMaximalLeft`, `localHLMaximalRight`,
  `hardyLittlewoodMaximal_reformulation`
- `main.tex:472`: `step_exponent_satisfies_failure_cond`
- `main.tex:474–495` (Lemma 2.2 & Remark 2.3): `wbv_variation_monotone`
- `main.tex:499–548` (Theorem 2.14): `wbv_helly_selection`
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory Set VariableWiener

namespace Papers.arxiv_2201_11537

/-- Theorem 2.12 (`main.tex:382–407`, ): for any point $c \in (a, b)$
and any function $f : \mathbb{R} \to \mathbb{R}$,
$V_a^c(p, f) + V_c^b(p, f) \le V_a^b(p, f)$. -/
theorem wbv_superadditive (p f : ℝ → ℝ) {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    eVarWBV p f a c + eVarWBV p f c b ≤ eVarWBV p f a b :=
  eVarWBV_add_le p f hac hcb

/-- Theorem 2.13 (`main.tex:419–453`, eq. `\eqref{cond_adiciurobis_uarkofistvis}`): if
$x \in (a, b)$ satisfies $\bar{p}_-^x(a; b) < \max\{\bar{p}_-^x(a; x), \bar{p}_-^x(x; b)\}$, then
for every $C \ge 1$ there exists $f$ with $f(a) = 0$ and finite $WBV_{p(\cdot)}$ variation on
$[a, b]$ such that $V_a^b(p, f) > C \cdot (V_a^x(p, f) + V_x^b(p, f))$. -/
theorem wbv_failure_of_quasi_subadditivity {a x b : ℝ} (hax : a < x) (hxb : x < b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hlt : pBarInf p x a b < max (pBarInf p x a x) (pBarInf p x x b))
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ f : ℝ → ℝ, f a = 0 ∧ HasFiniteVarWBV p f a b ∧
      C * (varWBV p f a x + varWBV p f x b) < varWBV p f a b :=
  exists_varWBV_gt_mul_add_of_pBarInf_lt hax hxb hp hp1 hlt hC

/-- Local two-sided Hardy–Littlewood maximal function of $g$ at $x \in [a, b]$
(`main.tex:462`): $M_{[a,b]}(g)(x) := \sup\bigl\{\frac{1}{d - c}\int_c^d g(t)\,dt \;\big|\;
x \in [c, d] \subseteq [a, b],\, c < d\bigr\}$. -/
def localHLMaximal (g : ℝ → ℝ) (x a b : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ c d : ℝ, a ≤ c ∧ c ≤ x ∧ x ≤ d ∧ d ≤ b ∧ c < d ∧
    r = (d - c)⁻¹ * ∫ t in c..d, g t}

/-- Local left-sided Hardy–Littlewood maximal function of $g$ at $x \in (a, b]$
(`main.tex:466`): $M^-_{[a,x]}(g)(x) := \sup\bigl\{\frac{1}{x - c}\int_c^x g(t)\,dt \;\big|\;
a \le c < x\bigr\}$. -/
def localHLMaximalLeft (g : ℝ → ℝ) (x a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℝ, a ≤ c ∧ c < x ∧ r = (x - c)⁻¹ * ∫ t in c..x, g t}

/-- Local right-sided Hardy–Littlewood maximal function of $g$ at $x \in [a, b)$
(`main.tex:466`): $M^+_{[x,b]}(g)(x) := \sup\bigl\{\frac{1}{d - x}\int_x^d g(t)\,dt \;\big|\;
x < d \le b\bigr\}$. -/
def localHLMaximalRight (g : ℝ → ℝ) (x b : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ d : ℝ, x < d ∧ d ≤ b ∧ r = (d - x)⁻¹ * ∫ t in x..d, g t}

private lemma average_inv_bounds {p : ℝ → ℝ} (hp : Measurable p)
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp1 : ∀ t ∈ Icc a b, 1 ≤ p t) :
    0 < (d - c)⁻¹ * ∫ t in c..d, (p t)⁻¹ ∧
    (d - c)⁻¹ * ∫ t in c..d, (p t)⁻¹ ≤ 1 := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hpos_t : ∀ t ∈ Icc c d, 0 < (p t)⁻¹ := fun t ht ↦
    inv_pos.mpr (zero_lt_one.trans_le (hp1 t ⟨hac.trans ht.1, ht.2.trans hdb⟩))
  have hle1_t : ∀ t ∈ Icc c d, (p t)⁻¹ ≤ 1 := fun t ht ↦
    inv_le_one_of_one_le₀ (hp1 t ⟨hac.trans ht.1, ht.2.trans hdb⟩)
  have hint_int : IntegrableOn (fun t ↦ (p t)⁻¹) (Ioc c d) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      hp.inv.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hpos_t t (Ioc_subset_Icc_self ht))]
        exact hle1_t t (Ioc_subset_Icc_self ht))
  have hint_pos : 0 < ∫ t in c..d, (p t)⁻¹ := by
    rw [intervalIntegral.integral_of_le hcd.le]
    have hsupp : Function.support (fun t ↦ (p t)⁻¹) ∩ Ioc c d = Ioc c d :=
      Set.inter_eq_right.mpr fun t ht ↦ (hpos_t t (Ioc_subset_Icc_self ht)).ne'
    have hmeas_pos : 0 < volume.restrict (Ioc c d) (Function.support fun t ↦ (p t)⁻¹) := by
      rw [Measure.restrict_apply' measurableSet_Ioc, hsupp, Real.volume_Ioc, ENNReal.ofReal_pos]
      exact hdc
    exact (integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        (hpos_t t (Ioc_subset_Icc_self ht)).le) hint_int).mpr hmeas_pos
  have hint_le : ∫ t in c..d, (p t)⁻¹ ≤ d - c := by
    calc ∫ t in c..d, (p t)⁻¹ ≤ ∫ _ in c..d, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hcd.le
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr hint_int)
            intervalIntegrable_const hle1_t
      _ = d - c := by simp
  refine ⟨mul_pos (inv_pos.mpr hdc) hint_pos, ?_⟩
  rw [inv_mul_le_iff₀ hdc]; linarith

private lemma sInf_inv_image_eq_inv_sSup {S : Set ℝ} (hne : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hbdd : ∃ B : ℝ, ∀ s ∈ S, s ≤ B) :
    sInf (Inv.inv '' S) = (sSup S)⁻¹ := by
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  have hB_pos : 0 < B := (hpos s₀ hs₀).trans_le (hB s₀ hs₀)
  have hsup_pos : 0 < sSup S := (hpos s₀ hs₀).trans_le (le_csSup ⟨B, hB⟩ hs₀)
  have hinv_ne : (Inv.inv '' S).Nonempty := ⟨s₀⁻¹, s₀, hs₀, rfl⟩
  have hinv_bdd : BddBelow (Inv.inv '' S) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (inv_pos.mpr (hpos s hs)).le⟩
  refine le_antisymm ?_ ?_
  · have hsinf_pos : 0 < sInf (Inv.inv '' S) := by
      refine lt_of_lt_of_le (inv_pos.mpr hB_pos) (le_csInf hinv_ne ?_)
      rintro _ ⟨s, hs, rfl⟩
      exact inv_anti₀ (hpos s hs) (hB s hs)
    rw [← inv_inv (sInf (Inv.inv '' S))]
    refine inv_anti₀ hsup_pos (csSup_le ⟨s₀, hs₀⟩ fun s hs ↦ ?_)
    have hle : sInf (Inv.inv '' S) ≤ s⁻¹ := csInf_le hinv_bdd ⟨s, hs, rfl⟩
    rw [← inv_inv s]
    exact inv_anti₀ hsinf_pos hle
  · refine le_csInf hinv_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact inv_anti₀ (hpos s hs) (le_csSup ⟨B, hB⟩ hs)

/-- Maximal-operator reformulation (`main.tex:455–471`): for $a < x < b$ and measurable $p$ with
$1 \le p(t)$ on $[a, b]$, the directional harmonic-mean infima satisfy
$\bar{p}_-^x(a; b) = (M(1/p)(x))^{-1}$, $\bar{p}_-^x(a; x) = (M^-(1/p)(x))^{-1}$,
$\bar{p}_-^x(x; b) = (M^+(1/p)(x))^{-1}$, and
$\bar{p}_-^x(a; b) < \max\{\bar{p}_-^x(a; x), \bar{p}_-^x(x; b)\} \iff
M(1/p)(x) > \min\{M^-(1/p)(x), M^+(1/p)(x)\}$. -/
theorem hardyLittlewoodMaximal_reformulation {a x b : ℝ} (hax : a < x) (hxb : x < b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ t ∈ Icc a b, 1 ≤ p t) :
    pBarInf p x a b = (localHLMaximal (fun t ↦ (p t)⁻¹) x a b)⁻¹ ∧
    pBarInf p x a x = (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)⁻¹ ∧
    pBarInf p x x b = (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b)⁻¹ ∧
    (pBarInf p x a b < max (pBarInf p x a x) (pBarInf p x x b) ↔
      min (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)
        (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b) <
      localHLMaximal (fun t ↦ (p t)⁻¹) x a b) := by
  let S : Set ℝ := {r : ℝ | ∃ c d : ℝ, a ≤ c ∧ c ≤ x ∧ x ≤ d ∧ d ≤ b ∧ c < d ∧
    r = (d - c)⁻¹ * ∫ t in c..d, (p t)⁻¹}
  let SL : Set ℝ := {r : ℝ | ∃ c : ℝ, a ≤ c ∧ c < x ∧
    r = (x - c)⁻¹ * ∫ t in c..x, (p t)⁻¹}
  let SR : Set ℝ := {r : ℝ | ∃ d : ℝ, x < d ∧ d ≤ b ∧
    r = (d - x)⁻¹ * ∫ t in x..d, (p t)⁻¹}
  have hS_ne : S.Nonempty := ⟨(b - a)⁻¹ * ∫ t in a..b, (p t)⁻¹,
    a, b, le_rfl, hax.le, hxb.le, le_rfl, hax.trans hxb, rfl⟩
  have hSL_ne : SL.Nonempty := ⟨(x - a)⁻¹ * ∫ t in a..x, (p t)⁻¹, a, le_rfl, hax, rfl⟩
  have hSR_ne : SR.Nonempty := ⟨(b - x)⁻¹ * ∫ t in x..b, (p t)⁻¹, b, hxb, le_rfl, rfl⟩
  have hS_bds : (∀ s ∈ S, 0 < s) ∧ ∃ B : ℝ, ∀ s ∈ S, s ≤ B := by
    refine ⟨?_, ⟨1, ?_⟩⟩
    · rintro _ ⟨c, d, hac, _, _, hdb, hcd, rfl⟩
      exact (average_inv_bounds hp hac hcd hdb hp1).1
    · rintro _ ⟨c, d, hac, _, _, hdb, hcd, rfl⟩
      exact (average_inv_bounds hp hac hcd hdb hp1).2
  have hSL_bds : (∀ s ∈ SL, 0 < s) ∧ ∃ B : ℝ, ∀ s ∈ SL, s ≤ B := by
    refine ⟨?_, ⟨1, ?_⟩⟩
    · rintro _ ⟨c, hac, hcx, rfl⟩
      exact (average_inv_bounds hp hac hcx hxb.le hp1).1
    · rintro _ ⟨c, hac, hcx, rfl⟩
      exact (average_inv_bounds hp hac hcx hxb.le hp1).2
  have hSR_bds : (∀ s ∈ SR, 0 < s) ∧ ∃ B : ℝ, ∀ s ∈ SR, s ≤ B := by
    refine ⟨?_, ⟨1, ?_⟩⟩
    · rintro _ ⟨d, hxd, hdb, rfl⟩
      exact (average_inv_bounds hp hax.le hxd hdb hp1).1
    · rintro _ ⟨d, hxd, hdb, rfl⟩
      exact (average_inv_bounds hp hax.le hxd hdb hp1).2
  have h_eq1 : pBarInf p x a b = (localHLMaximal (fun t ↦ (p t)⁻¹) x a b)⁻¹ := by
    rw [pBarInf_def, localHLMaximal, ← sInf_inv_image_eq_inv_sSup hS_ne hS_bds.1 hS_bds.2]
    congr 1; ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨c, d, hac, hcx, hxd, hdb, hcd, rfl⟩
      exact ⟨(d - c)⁻¹ * ∫ t in c..d, (p t)⁻¹, ⟨c, d, hac, hcx, hxd, hdb, hcd, rfl⟩,
        (harmonicMeanExp_def p c d).symm⟩
    · rintro ⟨_, ⟨c, d, hac, hcx, hxd, hdb, hcd, rfl⟩, rfl⟩
      exact ⟨c, d, hac, hcx, hxd, hdb, hcd, harmonicMeanExp_def p c d⟩
  have h_eq2 : pBarInf p x a x = (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)⁻¹ := by
    rw [pBarInf_def, localHLMaximalLeft, ← sInf_inv_image_eq_inv_sSup hSL_ne hSL_bds.1 hSL_bds.2]
    congr 1; ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨c, d, hac, hcx, hxd, hdx, hcd, rfl⟩
      have hdx_eq : d = x := le_antisymm hdx hxd
      subst hdx_eq
      exact ⟨(d - c)⁻¹ * ∫ t in c..d, (p t)⁻¹, ⟨c, hac, hcd, rfl⟩,
        (harmonicMeanExp_def p c d).symm⟩
    · rintro ⟨_, ⟨c, hac, hcx, rfl⟩, rfl⟩
      exact ⟨c, x, hac, hcx.le, le_rfl, le_rfl, hcx, harmonicMeanExp_def p c x⟩
  have h_eq3 : pBarInf p x x b = (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b)⁻¹ := by
    rw [pBarInf_def, localHLMaximalRight, ← sInf_inv_image_eq_inv_sSup hSR_ne hSR_bds.1 hSR_bds.2]
    congr 1; ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨c, d, hxc, hcx, hxd, hdb, hcd, rfl⟩
      have hcx_eq : c = x := le_antisymm hcx hxc
      subst hcx_eq
      exact ⟨(d - c)⁻¹ * ∫ t in c..d, (p t)⁻¹, ⟨d, hcd, hdb, rfl⟩,
        (harmonicMeanExp_def p c d).symm⟩
    · rintro ⟨_, ⟨d, hxd, hdb, rfl⟩, rfl⟩
      exact ⟨x, d, le_rfl, le_rfl, hxd.le, hdb, hxd, harmonicMeanExp_def p x d⟩
  refine ⟨h_eq1, h_eq2, h_eq3, ?_⟩
  rw [h_eq1, h_eq2, h_eq3]
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨sL₀, hsL₀⟩ := hSL_ne
  obtain ⟨sR₀, hsR₀⟩ := hSR_ne
  have hM_pos : 0 < localHLMaximal (fun t ↦ (p t)⁻¹) x a b :=
    (hS_bds.1 s₀ hs₀).trans_le (le_csSup hS_bds.2 hs₀)
  have hML_pos : 0 < localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a :=
    (hSL_bds.1 sL₀ hsL₀).trans_le (le_csSup hSL_bds.2 hsL₀)
  have hMR_pos : 0 < localHLMaximalRight (fun t ↦ (p t)⁻¹) x b :=
    (hSR_bds.1 sR₀ hsR₀).trans_le (le_csSup hSR_bds.2 hsR₀)
  rcases le_total (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)
      (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b) with hLR | hRL
  · have hmin : min (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)
        (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b) =
        localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a := min_eq_left hLR
    have hmax : max (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)⁻¹
        (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b)⁻¹ =
        (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)⁻¹ :=
      max_eq_left (inv_anti₀ hML_pos hLR)
    rw [hmin, hmax]
    exact ⟨fun h ↦ (inv_lt_inv₀ hM_pos hML_pos).mp h,
      fun h ↦ (inv_lt_inv₀ hM_pos hML_pos).mpr h⟩
  · have hmin : min (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)
        (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b) =
        localHLMaximalRight (fun t ↦ (p t)⁻¹) x b := min_eq_right hRL
    have hmax : max (localHLMaximalLeft (fun t ↦ (p t)⁻¹) x a)⁻¹
        (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b)⁻¹ =
        (localHLMaximalRight (fun t ↦ (p t)⁻¹) x b)⁻¹ :=
      max_eq_right (inv_anti₀ hMR_pos hRL)
    rw [hmin, hmax]
    exact ⟨fun h ↦ (inv_lt_inv₀ hM_pos hMR_pos).mp h,
      fun h ↦ (inv_lt_inv₀ hM_pos hMR_pos).mpr h⟩

/-- Explicit step-function example (`main.tex:472`): for $a < b$ and $x = (a + b) / 2$, the
piecewise-constant exponent $p(t) = 10\,\chi_{[a, x]}(t) + 2\,\chi_{(x, b]}(t)$ satisfies
$\bar{p}_-^x(a; b) < \max\{\bar{p}_-^x(a; x), \bar{p}_-^x(x; b)\}$, so quasi-subadditivity fails
at $x = (a + b) / 2$ for every $C \ge 1$. -/
theorem step_exponent_satisfies_failure_cond {a b : ℝ} (hab : a < b) :
    let x := (a + b) / 2
    let p : ℝ → ℝ := fun t ↦ if t ≤ x then 10 else 2
    Measurable p ∧ (∀ t, 1 ≤ p t) ∧
    pBarInf p x a b < max (pBarInf p x a x) (pBarInf p x x b) ∧
    ∀ C : ℝ, 1 ≤ C → ∃ f : ℝ → ℝ, f a = 0 ∧ HasFiniteVarWBV p f a b ∧
      C * (varWBV p f a x + varWBV p f x b) < varWBV p f a b := by
  intro x p
  have hax : a < x := by dsimp [x]; linarith
  have hxb : x < b := by dsimp [x]; linarith
  have hp_meas : Measurable p := measurable_const.ite measurableSet_Iic measurable_const
  have hp1 : ∀ t, 1 ≤ p t := fun t ↦ by dsimp [p]; split_ifs <;> norm_num
  have hp1_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ hp1 t
  have hmean_ab : harmonicMeanExp p a b = 10 / 3 := by
    rw [harmonicMeanExp_def]
    have hsplit : (∫ t in a..b, (p t)⁻¹) =
        (∫ t in a..x, (p t)⁻¹) + (∫ t in x..b, (p t)⁻¹) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mpr
          ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
            hp_meas.inv.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
              change |(p t)⁻¹| ≤ 1
              rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hp1 t)))]
              exact inv_le_one_of_one_le₀ (hp1 t))))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxb.le).mpr
          ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
            hp_meas.inv.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
              change |(p t)⁻¹| ≤ 1
              rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hp1 t)))]
              exact inv_le_one_of_one_le₀ (hp1 t))))).symm
    have hleft : (∫ t in a..x, (p t)⁻¹) = (x - a) * (10 : ℝ)⁻¹ := by
      have hcongr : ∫ t in a..x, (p t)⁻¹ = ∫ _ in a..x, (10 : ℝ)⁻¹ :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hax.le] at ht
          dsimp [p]; rw [ite_eq_left ht.2]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have hright : (∫ t in x..b, (p t)⁻¹) = (b - x) * (2 : ℝ)⁻¹ := by
      have hcongr : ∫ t in x..b, (p t)⁻¹ = ∫ _ in x..b, (2 : ℝ)⁻¹ := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ t ∂volume, t ≠ x := ae_iff.mpr (by simp)
        filter_upwards [hae] with t ht hmem
        rw [uIoc_of_le hxb.le] at hmem
        dsimp [p]; rw [ite_eq_right (not_le.mpr hmem.1)]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    rw [hsplit, hleft, hright]
    dsimp [x]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hsum : ((a + b) / 2 - a) * (10 : ℝ)⁻¹ + (b - (a + b) / 2) * (2 : ℝ)⁻¹ =
        (b - a) * (3 / 10) := by ring
    rw [hsum, mul_inv, inv_inv]
    field_simp [hba]
  have hmean_left : ∀ {c d : ℝ}, c < d → d ≤ x → harmonicMeanExp p c d = 10 := by
    intro c d hcd hdx
    rw [harmonicMeanExp_def]
    have hcongr : ∫ t in c..d, (p t)⁻¹ = ∫ _ in c..d, (10 : ℝ)⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hcd.le] at ht
        dsimp [p]; rw [ite_eq_left (ht.2.trans hdx)]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (sub_pos.mpr hcd).ne', one_mul, inv_inv]
  have h_pBar_ab : pBarInf p x a b ≤ 10 / 3 :=
    hmean_ab ▸ pBarInf_le_of_mem le_rfl le_rfl le_rfl hax.le hxb.le le_rfl hab hp_meas hp1_ae
  have hp1_ax : ∀ᵐ t ∂(volume.restrict (Icc a x)), 1 ≤ p t :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ hp1 t
  have h_pBar_ax : pBarInf p x a x = 10 := by
    refine le_antisymm
      (hmean_left hax le_rfl ▸
        pBarInf_le_of_mem le_rfl le_rfl le_rfl hax.le le_rfl le_rfl hax hp_meas hp1_ax) ?_
    rw [pBarInf_def]
    refine le_csInf ⟨10, a, x, le_rfl, hax.le, le_rfl, le_rfl, hax, (hmean_left hax le_rfl).symm⟩ ?_
    rintro _ ⟨c, d, _, _, hxd, hdx, hcd, rfl⟩
    exact (hmean_left hcd hdx).ge
  have hlt : pBarInf p x a b < max (pBarInf p x a x) (pBarInf p x x b) := by
    calc pBarInf p x a b ≤ 10 / 3 := h_pBar_ab
      _ < 10 := by norm_num
      _ = pBarInf p x a x := h_pBar_ax.symm
      _ ≤ max (pBarInf p x a x) (pBarInf p x x b) := le_max_left _ _
  exact ⟨hp_meas, hp1, hlt, fun C hC ↦
    wbv_failure_of_quasi_subadditivity hax hxb hp_meas hp1_ae hlt hC⟩

/-- Lemma 2.2 and Remark 2.3
(`main.tex:474–495`, ): for any exponent $p$
and ANY function $f : \mathbb{R} \to \mathbb{R}$ (not necessarily in $WBV_{p(\cdot)}[a, b]$), the
cumulative variation function $F(x) := V_a^x(p, f)$ is non-decreasing on $[a, b]$. -/
theorem wbv_variation_monotone (p f : ℝ → ℝ) {a : ℝ} :
    MonotoneOn (fun x ↦ eVarWBV p f a x) (Ici a) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx
  exact eVarWBV_mono_left p f hx hxy

/-- Theorem 2.14 (`main.tex:499–548`, ): Helly's principle of choice
in $WBV_{p(\cdot)}[a, b]$. If $p$ is essentially bounded on $[a, b]$ ($1 \le p(x) \le M$ a.e.) and
$\mathcal{F}$ is a uniformly bounded infinite family of functions with uniformly bounded
$WBV_{p(\cdot)}$ variations on $[a, b]$, then $\mathcal{F}$ admits a sequence converging pointwise
on $[a, b]$ to a function $f$ with finite $WBV_{p(\cdot)}$ variation on $[a, b]$. -/
theorem wbv_helly_selection {a b M : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {S : Set (ℝ → ℝ)} (hS_inf : S.Infinite)
    (hB : ∃ B : ℝ, ∀ f ∈ S, ∀ t ∈ Icc a b, |f t| ≤ B)
    {V : ℝ} (hV : ∀ f ∈ S, eVarWBV p f a b ≤ ENNReal.ofReal V) :
    ∃ (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, u n ∈ S) ∧ Function.Injective u ∧
      (∀ t ∈ Icc a b, Tendsto (fun n ↦ u n t) atTop (𝓝 (f t))) ∧
      HasFiniteVarWBV p f a b := by
  obtain ⟨u, f, huS, hu_inj, hf_var, _, htend⟩ :=
    helly_selection_varWBV hab hp hpM hS_inf hB hV
  exact ⟨u, f, huS, hu_inj, htend, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf_var⟩

end Papers.arxiv_2201_11537
