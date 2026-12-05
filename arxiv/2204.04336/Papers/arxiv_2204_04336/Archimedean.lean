module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04336.ArchimedeanFinite
public import Papers.arxiv_2204_04336.ArchimedeanStrict
public import Papers.arxiv_2204_04336.Properties
public import PaperLib.Probability.Copula.Archimedean.Basic
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace

import PaperLib.Probability.Copula.Multivariate.Calculus

/-!
# Archimedean Rigidity in `𝒞` (Corollary in Section 2.2)

This module formalizes the Corollary in Section 2.2 of Lalancette and Zimmerman
(`arXiv:2204.04336`, lines 183–191): for every dimension $d \ge 2$, the only Archimedean copula
belonging to the cyclic copula family $\mathcal{C} = \{C_f : f \in \mathcal{F}_{[0, 1]}\}$ is
the independence copula $\Pi$.

* For $d \ge 3$ and strict Laplace-type generators $\psi$, $(d - 1)$-independence
  (`Papers.arxiv_2204_04336.Properties`) yields Cauchy's logarithmic functional equation and
  forces $\psi(t) = e^{-t / c}$ and $C = \Pi_d$; finite Archimedean generators are similarly
  excluded via bivariate marginals.
* For $d = 2$, `Papers.arxiv_2204_04336.ArchimedeanStrict` proves strict-Laplace rigidity
  and `Papers.arxiv_2204_04336.ArchimedeanFinite` excludes finite Archimedean generators.
* Section 2 combines the $d = 2$ and $d \ge 3$ cases into unified theorems valid for every
  $d \ge 2$.

## Main declarations

* `Papers.arxiv_2204_04336.exists_pos_eq_exp_neg_div_of_ofStrictLaplace_eq_indep`:
  exponential rigidity $\psi(t) = e^{-t / c}$ when `Copula.ofStrictLaplace ψ hψ = Copula.indep`.
* `Papers.arxiv_2204_04336.ofFiniteArchimedean_ne_indep`: no finite Archimedean copula equals
  `Copula.indep`.
* `Papers.arxiv_2204_04336.eq_indep_of_mem_copulaFamily_of_marginal_eq_ofStrictLaplace`,
  `Papers.arxiv_2204_04336.eq_indep_of_mem_copulaFamily_of_strictLaplace`,
  `Papers.arxiv_2204_04336.not_mem_copulaFamily_of_marginal_eq_ofFiniteArchimedean`:
  Archimedean rigidity for $d \ge 3$ (strict and finite generators).
* `Papers.arxiv_2204_04336.eq_indep_of_mem_copulaFamily_all_of_strictLaplace`,
  `Papers.arxiv_2204_04336.not_mem_copulaFamily_all_of_finiteArchimedean`: unified
  Archimedean rigidity theorems for arbitrary $d \ge 2$.

## Source correspondence

Corresponds to `copula_density.tex`, Section 2.2, lines 183–191
(together with the standing convention $d \ge 2$ at line 103).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

/-! ### 1. Cauchy Functional Equation and `d ≥ 3` Archimedean Rigidity -/

private lemma eq_mul_one_of_add_eq_of_antitoneOn_Ioi {g : ℝ → ℝ}
    (hadd : ∀ {x y : ℝ}, 0 < x → 0 < y → g (x + y) = g x + g y)
    (hanti : AntitoneOn g (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    g x = x * g 1 := by
  have hnat : ∀ (n : ℕ) {y : ℝ}, 1 ≤ n → 0 < y → g ((n : ℝ) * y) = (n : ℝ) * g y := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ k ih =>
      intro y _ hy
      cases k with
      | zero => simp
      | succ k' =>
        have hk1 : 1 ≤ k' + 1 := by omega
        have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := (Nat.cast_pos (α := ℝ)).mpr (by omega)
        have hy' : (0 : ℝ) < y := hy
        have hpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) * y := mul_pos hk_pos hy'
        have hsplit : (((k' + 1 + 1 : ℕ) : ℝ) * y) = ((k' + 1 : ℕ) : ℝ) * y + y := by
          push_cast; ring
        rw [hsplit, hadd hpos hy, ih hk1 hy]; push_cast; ring
  have hrat : ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → g ((p : ℝ) / q) = ((p : ℝ) / q) * g 1 := by
    intro p q hp hq
    have hp_pos : (0 : ℝ) < (p : ℝ) := (Nat.cast_pos (α := ℝ)).mpr (by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := (Nat.cast_pos (α := ℝ)).mpr (by omega)
    have h1 := hnat q hq (div_pos hp_pos hq_pos)
    have hmul : (q : ℝ) * ((p : ℝ) / q) = (p : ℝ) * 1 := by field_simp
    rw [hmul, hnat p hp zero_lt_one] at h1
    field_simp at h1 ⊢; linarith
  have hg1_nonpos : g 1 ≤ 0 := by
    have h2 : g 2 = 2 * g 1 := by simpa using hnat 2 (by omega) zero_lt_one
    linarith [hanti zero_lt_one (by norm_num) (by norm_num : (1 : ℝ) ≤ 2)]
  have habs : ∀ n : ℕ, 1 ≤ n → 1 ≤ (n : ℝ) * x → |g x - x * g 1| ≤ |g 1| / n := by
    intro n hn hnx1
    have hn_pos : (0 : ℝ) < n := (Nat.cast_pos (α := ℝ)).mpr (by omega)
    let k : ℕ := ⌊(n : ℝ) * x⌋₊
    have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hnx1)
    have hk_le : (k : ℝ) ≤ (n : ℝ) * x := Nat.floor_le (mul_nonneg hn_pos.le hx.le)
    have hlt_k1 : (n : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hupper_x : x ≤ ((k + 1 : ℕ) : ℝ) / n := by rw [le_div_iff₀ hn_pos]; push_cast; linarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := (Nat.cast_pos (α := ℝ)).mpr (by omega)
    have hupper_val : g (((k + 1 : ℕ) : ℝ) / n) ≤ g x :=
      hanti hx (div_pos hk1_pos hn_pos) hupper_x
    rw [hrat (k + 1) n (by omega) hn] at hupper_val
    have hsub_upper : (x + 1 / (n : ℝ)) * g 1 ≤ g x := by
      have h1 : (((k + 1 : ℕ) : ℝ) / n) ≤ x + 1 / (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have : (x + 1 / (n : ℝ)) * n = (n : ℝ) * x + 1 := by field_simp
        push_cast; linarith
      exact (mul_le_mul_of_nonpos_right h1 hg1_nonpos).trans hupper_val
    have hsub_lower : g x ≤ (x - 1 / (n : ℝ)) * g 1 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) / n :=
        div_pos ((Nat.cast_pos (α := ℝ)).mpr (by omega)) hn_pos
      have hlower_val : g x ≤ g ((k : ℝ) / n) :=
        hanti hk_pos hx ((div_le_iff₀ hn_pos).mpr (by linarith))
      rw [hrat k n hk_ge1 hn] at hlower_val
      have h1 : x - 1 / (n : ℝ) ≤ (k : ℝ) / n := by
        rw [le_div_iff₀ hn_pos]
        have : (x - 1 / (n : ℝ)) * n = (n : ℝ) * x - 1 := by field_simp
        linarith
      exact hlower_val.trans (mul_le_mul_of_nonpos_right h1 hg1_nonpos)
    rw [abs_le, abs_of_nonpos hg1_nonpos]
    constructor <;>
      nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne', div_mul_cancel₀ (-g 1) hn_pos.ne']
  by_contra hne
  have hpos_diff : 0 < |g x - x * g 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN0⟩ := exists_nat_gt (max (|g 1| / |g x - x * g 1|) (1 / x))
  have hN : |g 1| / |g x - x * g 1| < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN0
  have hNx_gt : 1 / x < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN0
  have hNx1 : 1 ≤ ((N + 1 : ℕ) : ℝ) * x := by
    have h1 : 1 ≤ (N : ℝ) * x := ((div_lt_iff₀ hx).mp hNx_gt).le
    push_cast; nlinarith
  have hN_pos : (0 : ℝ) < (N + 1 : ℕ) := (Nat.cast_pos (α := ℝ)).mpr (by omega)
  have hbound := habs (N + 1) (by omega) hNx1
  rw [le_div_iff₀ hN_pos] at hbound
  rw [div_lt_iff₀ hpos_diff] at hN
  push_cast at hN hbound
  nlinarith [abs_nonneg (g 1)]

/-- If a strict Laplace Archimedean copula `Copula.ofStrictLaplace ψ hψ` equals `Copula.indep`,
then `ψ t = Real.exp (-t / c)` for some `c > 0` and all `t ≥ 0`. -/
theorem exists_pos_eq_exp_neg_div_of_ofStrictLaplace_eq_indep {ψ : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (heq : Copula.ofStrictLaplace ψ hψ = Copula.indep) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ψ t = Real.exp (-t / c) := by
  let g : ℝ → ℝ := fun x ↦ -strictLaplaceInv ψ (Real.exp (-x))
  have hadd : ∀ {x y : ℝ}, 0 < x → 0 < y → g (x + y) = g x + g y := by
    intro x y hx hy
    have hex : Real.exp (-x) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith : -x < 0)⟩
    have hey : Real.exp (-y) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith : -y < 0)⟩
    let ux : unitInterval := ⟨Real.exp (-x), ⟨hex.1.le, hex.2.le⟩⟩
    let uy : unitInterval := ⟨Real.exp (-y), ⟨hey.1.le, hey.2.le⟩⟩
    have hcop := congrFun (congrFun
      (congrArg (fun C : Copula ↦ (C : unitInterval → unitInterval → ℝ)) heq) ux) uy
    rw [Copula.ofStrictLaplace_apply_of_pos hψ hex.1 hey.1, Copula.indep_apply] at hcop
    have hexp_mul : Real.exp (-(x + y)) = (ux : ℝ) * (uy : ℝ) := by
      simp only [ux, uy, ← Real.exp_add]
      ring_nf
    have hsum_nonneg : 0 ≤ strictLaplaceInv ψ (ux : ℝ) + strictLaplaceInv ψ (uy : ℝ) :=
      add_nonneg (strictLaplaceInv_nonneg hψ hex.1) (strictLaplaceInv_nonneg hψ hey.1)
    have hinv := congrArg (strictLaplaceInv ψ) hcop
    rw [strictLaplaceInv_apply_self hψ hsum_nonneg, ← hexp_mul] at hinv
    simp only [g, ux, uy] at hinv ⊢; linarith
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    intro x (hx0 : 0 < x) y (hy0 : 0 < y) hxy
    have hex : Real.exp (-x) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, (Real.exp_lt_one_iff.mpr (by linarith : -x < 0)).le⟩
    have hey : Real.exp (-y) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, (Real.exp_lt_one_iff.mpr (by linarith : -y < 0)).le⟩
    simp only [g, neg_le_neg_iff]
    exact (strictAntiOn_strictLaplaceInv hψ).antitoneOn hey hex (Real.exp_le_exp.mpr (by linarith))
  let c : ℝ := strictLaplaceInv ψ (Real.exp (-1))
  have hc_pos : 0 < c :=
    strictLaplaceInv_pos hψ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hψ.map_zero]
  · have hlin := eq_mul_one_of_add_eq_of_antitoneOn_Ioi hadd hanti (div_pos ht_pos hc_pos)
    have hinv_eq : strictLaplaceInv ψ (Real.exp (-(t / c))) = t := by
      simp only [g, c] at hlin
      have h1 : strictLaplaceInv ψ (Real.exp (-(t / c))) = (t / c) * c := by linarith
      rw [h1, div_mul_cancel₀ t hc_pos.ne']
    have hexp_mem : Real.exp (-(t / c)) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, (Real.exp_lt_one_iff.mpr (div_pos ht_pos hc_pos |> neg_lt_zero.mpr)).le⟩
    have happ := congrArg ψ hinv_eq
    rw [apply_strictLaplaceInv hψ hexp_mem] at happ
    rw [← happ]; ring_nf

/-- No finite-generator Archimedean copula `Copula.ofFiniteArchimedean φ hφ` can equal the
bivariate independence copula `Copula.indep`. -/
theorem ofFiniteArchimedean_ne_indep {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanGenerator φ) :
    Copula.ofFiniteArchimedean φ hφ ≠ Copula.indep := by
  intro heq
  let z := archimedeanZeroDivisor φ hφ.isFiniteArchimedeanPreGenerator
  have hz := archimedeanZeroDivisor_mem_Ioo (φ := φ) hφ.isFiniteArchimedeanPreGenerator
  have hval := congrFun (congrFun
    (congrArg (fun C : Copula ↦ (C : unitInterval → unitInterval → ℝ)) heq) z) z
  rw [Copula.ofFiniteArchimedean_apply, archimedeanOp_archimedeanZeroDivisor,
    Copula.indep_apply] at hval
  linarith [mul_pos hz.1 hz.1]

private lemma copulaOfDensity_marginal_two_eq_indep {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (e : Fin 2 ↪ Fin d) :
    (copulaOfDensity d (by omega) f hf).marginal e = MultivariateCopula.indep 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  have hm : 2 ≤ m + 1 := by omega
  have hex_not_mem : ∃ i : Fin (m + 1), i ∉ Finset.univ.map e := by
    by_contra hall
    push Not at hall
    have hcard : Finset.card (Finset.univ : Finset (Fin (m + 1))) ≤
        Finset.card (Finset.univ.map e) :=
      Finset.card_le_card fun i _ ↦ hall i
    simp at hcard; omega
  obtain ⟨i, hi⟩ := hex_not_mem
  have hsub : ∀ k : Fin 2, e k ≠ i := fun k hk ↦ hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
  let e' : Fin 2 ↪ Fin m :=
    ⟨fun k ↦ (Fin.exists_succAbove_eq (hsub k)).choose, fun k₁ k₂ h ↦ by
      have h1 := (Fin.exists_succAbove_eq (hsub k₁)).choose_spec
      have h2 := (Fin.exists_succAbove_eq (hsub k₂)).choose_spec
      exact e.injective (by rw [← h1, ← h2]; exact congrArg i.succAbove h)⟩
  have he_comp : e'.trans (Fin.succAboveEmb i) = e := by
    ext k : 1
    exact (Fin.exists_succAbove_eq (hsub k)).choose_spec
  ext u
  rw [← he_comp, MultivariateCopula.marginal_apply (e'.trans (Fin.succAboveEmb i)),
    MultivariateCopula.indep_apply]
  have hstep : (copulaOfDensity (m + 1) hm f hf (fun r ↦
      if h : ∃ k : Fin 2, (e'.trans (Fin.succAboveEmb i)) k = r then u h.choose else 1)) =
      ((copulaOfDensity (m + 1) hm f hf).marginal (Fin.succAboveEmb i))
        (fun j : Fin m ↦ if h : ∃ k : Fin 2, e' k = j then u h.choose else 1) := by
    rw [MultivariateCopula.marginal_apply]
    congr 1; funext r
    by_cases hr : r = i
    · subst hr
      have hno1 : ¬∃ k : Fin 2, (e'.trans (Fin.succAboveEmb r)) k = r := fun ⟨k, hk⟩ ↦
        Fin.succAbove_ne r (e' k) hk
      have hno2 : ¬∃ j : Fin m, Fin.succAboveEmb r j = r := fun ⟨j, hj⟩ ↦
        Fin.succAbove_ne r j hj
      rw [dite_eq_right hno1, dite_eq_right hno2]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
      have hex2 : ∃ j' : Fin m, Fin.succAboveEmb i j' = i.succAbove j := ⟨j, rfl⟩
      rw [dite_eq_left hex2]
      have hj_eq : hex2.choose = j := Fin.succAbove_right_injective hex2.choose_spec
      rw [hj_eq]
      by_cases h : ∃ k : Fin 2, e' k = j
      · have h1 : ∃ k : Fin 2, (e'.trans (Fin.succAboveEmb i)) k = i.succAbove j := by
          obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩
        rw [dite_eq_left h1, dite_eq_left h]
        congr 1
        exact e'.injective ((Fin.succAbove_right_injective h1.choose_spec).trans h.choose_spec.symm)
      · have h1 : ¬∃ k : Fin 2, (e'.trans (Fin.succAboveEmb i)) k = i.succAbove j :=
          fun ⟨k, hk⟩ ↦ h ⟨k, Fin.succAbove_right_injective hk⟩
        rw [dite_eq_right h1, dite_eq_right h]
  rw [hstep, marginal_copulaOfDensity_succAbove hm hf i, ← MultivariateCopula.marginal_apply,
    MultivariateCopula.marginal_indep, MultivariateCopula.indep_apply]

/-- **Archimedean rigidity for `d ≥ 3` (strict Laplace generators)**: if `C ∈ copulaFamily d hd`
with `3 ≤ d` has any bivariate marginal `C.marginal e` equal to `Copula.ofStrictLaplace ψ hψ`,
then `Copula.ofStrictLaplace ψ hψ = Copula.indep` and `ψ t = Real.exp (-t / c)` for some `c > 0`. -/
theorem eq_indep_of_mem_copulaFamily_of_marginal_eq_ofStrictLaplace {d : ℕ} (hd : 3 ≤ d)
    {C : MultivariateCopula d} (hC : C ∈ copulaFamily d (by omega))
    (e : Fin 2 ↪ Fin d) {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : MultivariateCopula.equivBivariate (C.marginal e) = Copula.ofStrictLaplace ψ hψ) :
    Copula.ofStrictLaplace ψ hψ = Copula.indep ∧
      (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ψ t = Real.exp (-t / c)) := by
  obtain ⟨f, hf, rfl⟩ := mem_copulaFamily.mp hC
  have hbiv : Copula.ofStrictLaplace ψ hψ = Copula.indep := by
    rw [← harch, copulaOfDensity_marginal_two_eq_indep hd hf e,
      MultivariateCopula.equivBivariate_indep]
  exact ⟨hbiv, exists_pos_eq_exp_neg_div_of_ofStrictLaplace_eq_indep hψ hbiv⟩

/-- Full `d`-dimensional Archimedean rigidity for `d ≥ 3`: if `C ∈ copulaFamily d hd` (`3 ≤ d`)
is generated in all `d` coordinates by a strict Laplace generator `ψ`, then
`C = MultivariateCopula.indep d`. -/
theorem eq_indep_of_mem_copulaFamily_of_strictLaplace {d : ℕ} (hd : 3 ≤ d)
    {C : MultivariateCopula d} (hC : C ∈ copulaFamily d (by omega))
    {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : ∀ u : Fin d → unitInterval,
      C u = if ∃ i : Fin d, u i = 0 then 0 else ψ (∑ i : Fin d, strictLaplaceInv ψ (u i))) :
    C = MultivariateCopula.indep d := by
  let e : Fin 2 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hmarg : MultivariateCopula.equivBivariate (C.marginal e) = Copula.ofStrictLaplace ψ hψ := by
    ext u v
    rw [MultivariateCopula.equivBivariate_apply, MultivariateCopula.marginal_apply, harch,
      Copula.ofStrictLaplace_apply]
    by_cases huz : (u : ℝ) = 0 ∨ (v : ℝ) = 0
    · have hex0 : ∃ i : Fin d,
          (if h : ∃ k : Fin 2, e k = i then (![u, v] : Fin 2 → unitInterval) h.choose else 1) =
            0 := by
        rcases huz with hu0 | hv0
        · refine ⟨e 0, ?_⟩
          have hu_eq : u = 0 := Subtype.ext hu0
          simp [hu_eq]
        · refine ⟨e 1, ?_⟩
          have hv_eq : v = 0 := Subtype.ext hv0
          simp [hv_eq]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hex0 h, strictArchimedeanOp_def,
        ite_eq_left_iff.mpr fun h ↦ absurd huz h]
    · push Not at huz
      have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg u) (Ne.symm huz.1)
      have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne (unitInterval.nonneg v) (Ne.symm huz.2)
      have hno0 : ¬∃ i : Fin d,
          (if h : ∃ k : Fin 2, e k = i then (![u, v] : Fin 2 → unitInterval) h.choose else 1) =
            0 := by
        rintro ⟨i, hi⟩
        split_ifs at hi with hex
        · obtain ⟨k, rfl⟩ := hex
          fin_cases k <;> simp [Subtype.ext_iff, huz.1, huz.2] at hi
        · exact one_ne_zero hi
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno0, strictArchimedeanOp_of_pos ψ hu_pos hv_pos]
      congr 1
      have hsum : (∑ i : Fin d, strictLaplaceInv ψ
          ((if h : ∃ k : Fin 2, e k = i then (![u, v] : Fin 2 → unitInterval) h.choose else 1 :
            unitInterval) : ℝ)) =
          ∑ k : Fin 2, strictLaplaceInv ψ ((![u, v] : Fin 2 → unitInterval) k : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_, Finset.sum_map]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp
        · intro i _ hi
          have hno : ¬∃ k : Fin 2, e k = i := fun ⟨k, hk⟩ ↦
            hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
          simp [hno, strictLaplaceInv_one hψ]
      rw [hsum, Fin.sum_univ_two]; rfl
  obtain ⟨_, c, hc_pos, hψ_exp⟩ :=
    eq_indep_of_mem_copulaFamily_of_marginal_eq_ofStrictLaplace hd hC e hψ hmarg
  ext u
  rw [harch, MultivariateCopula.indep_apply]
  by_cases hzero : ∃ i : Fin d, u i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, hi⟩ h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzero]
    push Not at hzero
    have hpos : ∀ i : Fin d, 0 < (u i : ℝ) := fun i ↦
      lt_of_le_of_ne (unitInterval.nonneg (u i)) fun h ↦ hzero i (Subtype.ext h.symm)
    have hinv_log : ∀ i : Fin d, strictLaplaceInv ψ (u i : ℝ) = -c * Real.log (u i : ℝ) := by
      intro i
      have hnonneg : 0 ≤ -c * Real.log (u i : ℝ) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (Real.log_nonpos (hpos i).le (unitInterval.le_one (u i)))
      have happ : ψ (-c * Real.log (u i : ℝ)) = (u i : ℝ) := by
        rw [hψ_exp _ hnonneg]
        have hdiv : -(-c * Real.log (u i : ℝ)) / c = Real.log (u i : ℝ) := by field_simp
        rw [hdiv, Real.exp_log (hpos i)]
      have hinv_app := congrArg (strictLaplaceInv ψ) happ
      rw [strictLaplaceInv_apply_self hψ hnonneg] at hinv_app
      exact hinv_app.symm
    have hsum_nonneg : 0 ≤ ∑ i : Fin d, strictLaplaceInv ψ (u i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ strictLaplaceInv_nonneg hψ (hpos i)
    rw [hψ_exp _ hsum_nonneg]
    simp_rw [hinv_log]
    have hdiv_sum : -(∑ i : Fin d, -c * Real.log (u i : ℝ)) / c =
        ∑ i : Fin d, Real.log (u i : ℝ) := by
      have hmul_sum : (∑ i : Fin d, -c * Real.log (u i : ℝ)) =
          (-c) * ∑ i : Fin d, Real.log (u i : ℝ) :=
        (Finset.mul_sum Finset.univ (fun i ↦ Real.log (u i : ℝ)) (-c)).symm
      rw [hmul_sum, neg_mul_eq_neg_mul, neg_neg, mul_comm c,
        mul_div_cancel_right₀ _ hc_pos.ne']
    rw [hdiv_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hpos i)

/-- **Archimedean rigidity for `d ≥ 3` (finite generators)**: no copula `C ∈ copulaFamily d hd`
(`3 ≤ d`) can have a bivariate marginal equal to `Copula.ofFiniteArchimedean φ hφ`. -/
theorem not_mem_copulaFamily_of_marginal_eq_ofFiniteArchimedean {d : ℕ} (hd : 3 ≤ d)
    {C : MultivariateCopula d} (hC : C ∈ copulaFamily d (by omega))
    (e : Fin 2 ↪ Fin d) {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanGenerator φ) :
    MultivariateCopula.equivBivariate (C.marginal e) ≠ Copula.ofFiniteArchimedean φ hφ := by
  intro harch
  obtain ⟨f, hf, rfl⟩ := mem_copulaFamily.mp hC
  have hbiv : Copula.ofFiniteArchimedean φ hφ = Copula.indep := by
    rw [← harch, copulaOfDensity_marginal_two_eq_indep hd hf e,
      MultivariateCopula.equivBivariate_indep]
  exact ofFiniteArchimedean_ne_indep hφ hbiv

/-! ### 2. Unified `d ≥ 2` Archimedean Rigidity -/

private lemma equivBivariate_marginal_eq_ofStrictLaplace {d : ℕ} (hd : 2 ≤ d)
    (C : MultivariateCopula d) {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : ∀ u : Fin d → unitInterval,
      C u = if ∃ i : Fin d, u i = 0 then 0 else ψ (∑ i : Fin d, strictLaplaceInv ψ (u i))) :
    let e : Fin 2 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
    MultivariateCopula.equivBivariate (C.marginal e) = Copula.ofStrictLaplace ψ hψ := by
  intro e
  ext u v
  rw [MultivariateCopula.equivBivariate_apply, MultivariateCopula.marginal_apply, harch,
    Copula.ofStrictLaplace_apply]
  by_cases huz : (u : ℝ) = 0 ∨ (v : ℝ) = 0
  · have hex0 : ∃ i : Fin d,
        (if h : ∃ k : Fin 2, e k = i then (![u, v] : Fin 2 → unitInterval) h.choose else 1) =
          0 := by
      rcases huz with hu0 | hv0
      · refine ⟨e 0, ?_⟩
        have hu_eq : u = 0 := Subtype.ext hu0
        simp [hu_eq]
      · refine ⟨e 1, ?_⟩
        have hv_eq : v = 0 := Subtype.ext hv0
        simp [hv_eq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hex0 h, strictArchimedeanOp_def,
      ite_eq_left_iff.mpr fun h ↦ absurd huz h]
  · push Not at huz
    have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg u) (Ne.symm huz.1)
    have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne (unitInterval.nonneg v) (Ne.symm huz.2)
    have hno0 : ¬∃ i : Fin d,
        (if h : ∃ k : Fin 2, e k = i then (![u, v] : Fin 2 → unitInterval) h.choose else 1) =
          0 := by
      rintro ⟨i, hi⟩
      split_ifs at hi with hex
      · obtain ⟨k, rfl⟩ := hex
        fin_cases k <;> simp [Subtype.ext_iff, huz.1, huz.2] at hi
      · exact one_ne_zero hi
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno0, strictArchimedeanOp_of_pos ψ hu_pos hv_pos]
    congr 1
    have hsum : (∑ i : Fin d, strictLaplaceInv ψ
        ((if h : ∃ k : Fin 2, e k = i then (![u, v] : Fin 2 → unitInterval) h.choose else 1 :
          unitInterval) : ℝ)) =
        ∑ k : Fin 2, strictLaplaceInv ψ ((![u, v] : Fin 2 → unitInterval) k : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_, Finset.sum_map]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      · intro i _ hi
        have hno : ¬∃ k : Fin 2, e k = i := fun ⟨k, hk⟩ ↦
          hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
        simp [hno, strictLaplaceInv_one hψ]
    rw [hsum, Fin.sum_univ_two]; rfl

/-- **Archimedean rigidity for every `d ≥ 2` (strict Laplace generators)**: if
`C ∈ copulaFamily d hd` (`2 ≤ d`) has strict Laplace Archimedean representation
`C u = if ∃ i, u i = 0 then 0 else ψ (∑ i, strictLaplaceInv ψ (u i))`, then
`C = MultivariateCopula.indep d` and `ψ t = Real.exp (-t / c)` for some `c > 0`. -/
theorem eq_indep_of_mem_copulaFamily_all_of_strictLaplace {d : ℕ} (hd : 2 ≤ d)
    {C : MultivariateCopula d} (hC : C ∈ copulaFamily d hd)
    {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : ∀ u : Fin d → unitInterval,
      C u = if ∃ i : Fin d, u i = 0 then 0 else ψ (∑ i : Fin d, strictLaplaceInv ψ (u i))) :
    C = MultivariateCopula.indep d ∧
      (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ψ t = Real.exp (-t / c)) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hbiv : MultivariateCopula.equivBivariate C = Copula.ofStrictLaplace ψ hψ := by
      ext u v
      rw [MultivariateCopula.equivBivariate_apply, harch ![u, v], Copula.ofStrictLaplace_apply]
      by_cases huz : (u : ℝ) = 0 ∨ (v : ℝ) = 0
      · have hex0 : ∃ i : Fin 2, (![u, v] : Fin 2 → unitInterval) i = 0 := by
          rcases huz with hu0 | hv0
          · exact ⟨0, Subtype.ext hu0⟩
          · exact ⟨1, Subtype.ext hv0⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hex0 h, strictArchimedeanOp_def,
          ite_eq_left_iff.mpr fun h ↦ absurd huz h]
      · push Not at huz
        have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg u) (Ne.symm huz.1)
        have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne (unitInterval.nonneg v) (Ne.symm huz.2)
        have hno0 : ¬∃ i : Fin 2, (![u, v] : Fin 2 → unitInterval) i = 0 := by
          rintro ⟨i, hi⟩
          fin_cases i <;> simp [Subtype.ext_iff, huz.1, huz.2] at hi
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno0, strictArchimedeanOp_of_pos ψ hu_pos hv_pos]
        congr 1
        rw [Fin.sum_univ_two]; rfl
    have hC_indep :=
      eq_indep_of_mem_copulaFamily_two_of_equivBivariate_eq_ofStrictLaplace hC hψ hbiv
    have hlap : Copula.ofStrictLaplace ψ hψ = Copula.indep := by
      rw [← hbiv, hC_indep, MultivariateCopula.equivBivariate_indep]
    exact ⟨hC_indep, exists_pos_eq_exp_neg_div_of_ofStrictLaplace_eq_indep hψ hlap⟩
  · have hC_indep := eq_indep_of_mem_copulaFamily_of_strictLaplace hd3 hC hψ harch
    let e : Fin 2 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hmarg := equivBivariate_marginal_eq_ofStrictLaplace hd C hψ harch
    obtain ⟨_, c, hc, hψ_eq⟩ :=
      eq_indep_of_mem_copulaFamily_of_marginal_eq_ofStrictLaplace hd3 hC e hψ hmarg
    exact ⟨hC_indep, c, hc, hψ_eq⟩

/-- **Archimedean rigidity for every `d ≥ 2` (finite generators)**: no copula
`C ∈ copulaFamily d hd` (`2 ≤ d`) can be represented in all `d` coordinates by a finite
Archimedean generator `φ` (`IsFiniteArchimedeanGenerator φ`). -/
theorem not_mem_copulaFamily_all_of_finiteArchimedean {d : ℕ} (hd : 2 ≤ d)
    {C : MultivariateCopula d} (hC : C ∈ copulaFamily d hd)
    {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanGenerator φ) :
    ¬ (∀ u : Fin d → unitInterval,
      C u = archimedeanPseudoInv φ (∑ i : Fin d, φ (u i))) := by
  intro harch
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hbiv : MultivariateCopula.equivBivariate C = Copula.ofFiniteArchimedean φ hφ := by
      ext u v
      rw [MultivariateCopula.equivBivariate_apply, harch ![u, v], Copula.ofFiniteArchimedean_apply,
        archimedeanOp_def, Fin.sum_univ_two]
      rfl
    exact not_mem_copulaFamily_two_of_equivBivariate_eq_ofFiniteArchimedean hC hφ hbiv
  · let e : Fin 2 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hmarg : MultivariateCopula.equivBivariate (C.marginal e) =
        Copula.ofFiniteArchimedean φ hφ := by
      ext u v
      rw [MultivariateCopula.equivBivariate_apply, MultivariateCopula.marginal_apply, harch,
        Copula.ofFiniteArchimedean_apply, archimedeanOp_def]
      congr 1
      have hsum : (∑ i : Fin d, φ ((if h : ∃ k : Fin 2, e k = i then
          (![u, v] : Fin 2 → unitInterval) h.choose else 1 : unitInterval) : ℝ)) =
          ∑ k : Fin 2, φ ((![u, v] : Fin 2 → unitInterval) k : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_, Finset.sum_map]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp
        · intro i _ hi
          have hno : ¬∃ k : Fin 2, e k = i := fun ⟨k, hk⟩ ↦
            hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
          simp [hno, hφ.isFiniteArchimedeanPreGenerator.map_one]
      rw [hsum, Fin.sum_univ_two]; rfl
    exact not_mem_copulaFamily_of_marginal_eq_ofFiniteArchimedean hd3 hC e hφ hmarg

end Papers.arxiv_2204_04336
