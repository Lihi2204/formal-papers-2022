module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.RationalBlocks

/-!
# General Polynomial-Stiffness Generating Series Recursion

This module formalizes Section 4 (`\label{sec:gen_series}`, Eqs. 23–31) of Gowdridge, Dervilis,
and Worden (`arXiv:2209.05169v1`):

- `factoredLinearDenom_mul_inv`, `resolvent_pow_succ_decomp`, `polyStiffnessGenTerm_zero`,
  `polyStiffnessGenTerm_succ`, `polyStiffnessGen_linear_exact`,
  `polyStiffnessGenTerm_mem_filtration`, and `polyStiffnessGenSeries_solves_eq24`: the general
  polynomial-stiffness generating series equation (Eq. 24 `\label{eq:cgen_poly}`), factored
  linear denominator (Eq. 25), recursive nonlinear series $g_{k+1}$ (Eq. 28 `\label{eq:gen_rec}`),
  multiple-pole reduction identity (Eq. 31 `\label{eq:red_exp}`), and full filtration-adic proof
  that $g = \sum_{k=0}^\infty g_k$ solves Eq. 24.
- `erratum_eq26_sign`: explicit witness in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ for
  the nonlinear sign discrepancy in Eq. 26 (`\label{eq:gen_form}`).
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators
open scoped TauCeti.WordSeries
open scoped Papers.arxiv_2209_05169

/-! ### 1. General polynomial-stiffness generating series recursion (Section 4, Eqs. 24–31) -/

section PolynomialStiffness

variable {R X : Type*}

private lemma commute_one_sub_resolvent [CommRing R] (x₀ : X) (a r : R) :
    Commute ((1 : TauCeti.WordSeries X R) - a • TauCeti.WordSeries.X x₀) (resolvent r x₀) := by
  have hAB :
      ((1 : TauCeti.WordSeries X R) - a • TauCeti.WordSeries.X x₀) *
          ((1 : TauCeti.WordSeries X R) - r • TauCeti.WordSeries.X x₀) =
        ((1 : TauCeti.WordSeries X R) - r • TauCeti.WordSeries.X x₀) *
          ((1 : TauCeti.WordSeries X R) - a • TauCeti.WordSeries.X x₀) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, mul_comm a r]
    abel
  change ((1 : TauCeti.WordSeries X R) - a • TauCeti.WordSeries.X x₀) * resolvent r x₀ =
    resolvent r x₀ * ((1 : TauCeti.WordSeries X R) - a • TauCeti.WordSeries.X x₀)
  calc
    (1 - a • TauCeti.WordSeries.X x₀) * resolvent r x₀
      = (resolvent r x₀ * (1 - r • TauCeti.WordSeries.X x₀)) *
          ((1 - a • TauCeti.WordSeries.X x₀) * resolvent r x₀) := by
        rw [resolvent_mul_one_sub, one_mul]
    _ = resolvent r x₀ *
          (((1 - r • TauCeti.WordSeries.X x₀) * (1 - a • TauCeti.WordSeries.X x₀)) *
            resolvent r x₀) := by simp only [mul_assoc]
    _ = resolvent r x₀ *
          (((1 - a • TauCeti.WordSeries.X x₀) * (1 - r • TauCeti.WordSeries.X x₀)) *
            resolvent r x₀) := by rw [hAB]
    _ = resolvent r x₀ * (1 - a • TauCeti.WordSeries.X x₀) := by
        rw [mul_assoc (1 - a • TauCeti.WordSeries.X x₀), one_sub_mul_resolvent, mul_one]

/-- Two-sided inverse identity $\prod_i (1 - a_i x_0)^{\alpha_i} \prod_i (1 - a_i x_0)^{-\alpha_i}
= 1$ for the factored linear differential operator polynomial (Section 4, Eqs. 25–28). -/
theorem factoredLinearDenom_mul_inv [CommRing R] (x₀ : X) (roots : List (R × ℕ)) :
    factoredLinearDenom x₀ roots * factoredLinearInv x₀ roots = 1 := by
  have hd_comm : ∀ (a : R) (α : ℕ) (rs : List (R × ℕ)),
      Commute (factoredLinearDenom x₀ rs) ((resolvent a x₀) ^ α) := by
    intro a α rs
    rw [factoredLinearDenom_def]
    induction rs with
    | nil => simp [Commute.one_left]
    | cons q rest ih =>
      rcases q with ⟨r, k⟩
      simp only [List.map_cons, List.prod_cons]
      exact ((commute_one_sub_resolvent x₀ r a).pow_pow k α).mul_left ih
  induction roots with
  | nil => simp [factoredLinearDenom_def, factoredLinearInv_def]
  | cons p rest ih =>
    rcases p with ⟨a, α⟩
    simp only [factoredLinearDenom_def, factoredLinearInv_def, List.map_cons, List.prod_cons]
    calc
      (1 - a • TauCeti.WordSeries.X x₀) ^ α * factoredLinearDenom x₀ rest *
          ((resolvent a x₀) ^ α * factoredLinearInv x₀ rest)
        = (1 - a • TauCeti.WordSeries.X x₀) ^ α *
            (factoredLinearDenom x₀ rest * (resolvent a x₀) ^ α) *
            factoredLinearInv x₀ rest := by simp only [mul_assoc]
      _ = (1 - a • TauCeti.WordSeries.X x₀) ^ α *
            ((resolvent a x₀) ^ α * factoredLinearDenom x₀ rest) *
            factoredLinearInv x₀ rest := by rw [(hd_comm a α rest).eq]
      _ = ((1 - a • TauCeti.WordSeries.X x₀) * resolvent a x₀) ^ α *
            (factoredLinearDenom x₀ rest * factoredLinearInv x₀ rest) := by
          rw [← mul_assoc ((1 - a • TauCeti.WordSeries.X x₀) ^ α),
            ← (commute_one_sub_resolvent x₀ a a).mul_pow α, mul_assoc]
      _ = 1 := by rw [one_sub_mul_resolvent, one_pow, ih, mul_one]

/-- Multiple-pole partial-fraction reduction identity (Section 4, Eq. 31 `\label{eq:red_exp}`):
$(1 - a x_0)^{-(\alpha + 1)} = (1 - a x_0)^{-\alpha} + a x_0 (1 - a x_0)^{-(\alpha + 1)}$. -/
theorem resolvent_pow_succ_decomp [Ring R] (a : R) (x₀ : X) (α : ℕ) :
    (resolvent a x₀) ^ (α + 1) =
      (resolvent a x₀) ^ α + a • (TauCeti.WordSeries.X x₀ * (resolvent a x₀) ^ (α + 1)) :=
  resolvent_pow_succ_eq a x₀ α

/-- Base term $g_0$ of the recursive generating series expansion (Section 4, Eq. 27
`\label{eq:def_g0}`). -/
theorem polyStiffnessGenTerm_zero [CommRing R] (x₀ x₁ : X) (n m : ℕ)
    (roots : List (R × ℕ)) (ε : ℕ → R) :
    polyStiffnessGenTerm x₀ x₁ n m roots ε 0 =
      factoredLinearInv x₀ roots *
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1 := by
  rw [polyStiffnessGenTerm_def]
  simp

/-- Inductive step $g_{k+1}$ of the recursive generating series expansion (Section 4, Eq. 28
`\label{eq:gen_rec}`). -/
theorem polyStiffnessGenTerm_succ [CommRing R] (x₀ x₁ : X) (n m : ℕ)
    (roots : List (R × ℕ)) (ε : ℕ → R) (k : ℕ) :
    polyStiffnessGenTerm x₀ x₁ n m roots ε (k + 1) =
      -(factoredLinearInv x₀ roots * TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
        ∑ j ∈ Finset.Icc 2 m,
          ε j • ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.Iic k)).attach,
            if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k then
              shuffleTuple fun r : Fin j ↦
                polyStiffnessGenTerm x₀ x₁ n m roots ε (ν.1 r (Finset.mem_univ r))
            else 0) := by
  rw [polyStiffnessGenTerm_def]
  simp

/-- Exact linear-limit solution (Section 4, Eqs. 24 & 27): when all nonlinear stiffness
coefficients vanish ($\varepsilon_j = 0$ for $2 \le j \le m$), $g_{k+1} = 0$ for all $k \ge 0$ and
$g_0$ solves $(1 + \sum l_j x_0^{n-j}) g_0 = x_0^{n-1} x_1$. -/
theorem polyStiffnessGen_linear_exact [CommRing R] (x₀ x₁ : X) (n m : ℕ)
    (roots : List (R × ℕ)) :
    (∀ k : ℕ, polyStiffnessGenTerm x₀ x₁ n m roots (fun _ ↦ 0) (k + 1) = 0) ∧
      factoredLinearDenom x₀ roots *
        polyStiffnessGenTerm x₀ x₁ n m roots (fun _ ↦ 0) 0 =
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1 := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [polyStiffnessGenTerm_succ]
    simp
  · rw [polyStiffnessGenTerm_zero, ← mul_assoc, factoredLinearDenom_mul_inv, one_mul]

private lemma monomial_mem_filtration_of_length_ge [Semiring R] {u : FreeMonoid X} {d : ℕ}
    (hd : d ≤ u.toList.length) (r : R) :
    TauCeti.WordSeries.monomial u r ∈ TauCeti.WordSeries.filtration d := by
  rw [TauCeti.WordSeries.mem_filtration]
  intro w hw
  have hne : w ≠ u := fun h ↦ by subst h; omega
  rw [TauCeti.WordSeries.coeff_monomial, ite_eq_right hne]

private lemma shuffleTuple_mem_filtration [CommSemiring R] :
    ∀ {j : ℕ} {f : Fin j → TauCeti.WordSeries X R} {d : Fin j → ℕ},
      (∀ r : Fin j, f r ∈ TauCeti.WordSeries.filtration (d r)) →
      shuffleTuple f ∈ TauCeti.WordSeries.filtration (∑ r : Fin j, d r)
  | 0, _, _, _ => by
    simp [TauCeti.WordSeries.filtration_zero]
  | j + 1, f, d, hf => by
    rw [shuffleTuple_succ, Fin.sum_univ_succ]
    exact TauCeti.WordSeries.shuffleMul_mem_filtration (hf 0)
      (shuffleTuple_mem_filtration fun r ↦ hf r.succ)

/-- Filtration valuation bound on the recursive terms $g_k$: for $n \ge 1$, every word in $g_k$
has length at least $(k + 1) n$. -/
theorem polyStiffnessGenTerm_mem_filtration [CommRing R] (x₀ x₁ : X) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (roots : List (R × ℕ)) (ε : ℕ → R) :
    ∀ k : ℕ,
      polyStiffnessGenTerm x₀ x₁ n m roots ε k ∈ TauCeti.WordSeries.filtration ((k + 1) * n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [polyStiffnessGenTerm_zero, zero_add, one_mul]
      refine Ideal.mul_mem_left _ _ (monomial_mem_filtration_of_length_ge ?_ 1)
      rw [FreeMonoid.toList_mul, toList_of_pow, FreeMonoid.toList_of, List.length_append,
        List.length_replicate, List.length_singleton]
      omega
    | succ k' =>
      rw [polyStiffnessGenTerm_succ, mul_assoc]
      refine Submodule.neg_mem _ (Ideal.mul_mem_left _ _ ?_)
      have hxn : TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) (1 : R) ∈
          TauCeti.WordSeries.filtration n := by
        refine monomial_mem_filtration_of_length_ge ?_ 1
        rw [toList_of_pow, List.length_replicate]
      have hidx : n + (k' + 1) * n = (k' + 1 + 1) * n := by ring
      rw [← hidx]
      refine TauCeti.WordSeries.mul_mem_filtration hxn (Submodule.sum_mem _ fun j hj ↦ ?_)
      rw [← smul_one_mul]
      refine Ideal.mul_mem_left _ _ (Submodule.sum_mem _ fun ν _ ↦ ?_)
      split_ifs with hsum
      · have hmem := shuffleTuple_mem_filtration fun r : Fin j ↦
          ih (ν.1 r (Finset.mem_univ r)) (by
            have hle := Finset.mem_Iic.mp (Finset.mem_pi.mp ν.2 r (Finset.mem_univ r))
            omega)
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hdeg : (k' + 1) * n ≤ ∑ r : Fin j, (ν.1 r (Finset.mem_univ r) + 1) * n := by
          have hsum' : (∑ r : Fin j, (ν.1 r (Finset.mem_univ r) + 1) * n) =
              ((∑ r : Fin j, ν.1 r (Finset.mem_univ r)) + j) * n := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]
          rw [hsum', hsum]
          exact Nat.mul_le_mul_right n (by omega)
        exact TauCeti.WordSeries.filtration_antitone hdeg hmem
      · exact Ideal.zero_mem _

private lemma shuffleMul_mem_filtration_left [CommSemiring R] {f g : TauCeti.WordSeries X R}
    {d : ℕ} (hf : f ∈ TauCeti.WordSeries.filtration d) :
    f ⧢ g ∈ TauCeti.WordSeries.filtration d := by
  have hg : g ∈ TauCeti.WordSeries.filtration 0 := by simp [TauCeti.WordSeries.filtration_zero]
  simpa only [add_zero] using TauCeti.WordSeries.shuffleMul_mem_filtration hf hg

private lemma shufflePow_sub_mem_filtration [CommRing R] {f₁ f₂ : TauCeti.WordSeries X R}
    {d : ℕ} (h : f₁ - f₂ ∈ TauCeti.WordSeries.filtration d) :
    ∀ j : ℕ,
      TauCeti.WordSeries.shufflePow f₁ j - TauCeti.WordSeries.shufflePow f₂ j ∈
        TauCeti.WordSeries.filtration d
  | 0 => by simp [TauCeti.WordSeries.shufflePow_zero]
  | j + 1 => by
    rw [TauCeti.WordSeries.shufflePow_succ, TauCeti.WordSeries.shufflePow_succ]
    have hsplit :
        (TauCeti.WordSeries.shufflePow f₁ j ⧢ f₁) -
            (TauCeti.WordSeries.shufflePow f₂ j ⧢ f₂) =
          ((TauCeti.WordSeries.shufflePow f₁ j - TauCeti.WordSeries.shufflePow f₂ j) ⧢ f₁) +
            ((f₁ - f₂) ⧢ TauCeti.WordSeries.shufflePow f₂ j) := by
      rw [TauCeti.WordSeries.sub_shuffleMul, TauCeti.WordSeries.sub_shuffleMul,
        TauCeti.WordSeries.shuffleMul_comm f₁, TauCeti.WordSeries.shuffleMul_comm f₂]
      abel
    rw [hsplit]
    exact Ideal.add_mem _
      (shuffleMul_mem_filtration_left (shufflePow_sub_mem_filtration h j))
      (shuffleMul_mem_filtration_left h)

private lemma ofShuffle_prod_fin [CommSemiring R] :
    ∀ {j : ℕ} (f : Fin j → TauCeti.WordSeries X R),
      (∏ r : Fin j, TauCeti.WordSeries.toShuffle (f r)).ofShuffle = shuffleTuple f
  | 0, _ => by simp [TauCeti.WordSeries.ofShuffle_one]
  | j + 1, f => by
    rw [Fin.prod_univ_succ, TauCeti.WordSeries.ofShuffle_mul,
      TauCeti.WordSeries.ofShuffle_toShuffle, ofShuffle_prod_fin, shuffleTuple_succ]

private lemma ofShuffle_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.WordSeries.ShuffleWordSeries X R) :
    (∑ i ∈ s, f i).ofShuffle = ∑ i ∈ s, (f i).ofShuffle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.WordSeries.ofShuffle_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, TauCeti.WordSeries.ofShuffle_add, ih, Finset.sum_insert ha]

private lemma shufflePow_sum_range_decomp [CommRing R] (x₀ x₁ : X) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (roots : List (R × ℕ)) (ε : ℕ → R) (N j : ℕ) :
    TauCeti.WordSeries.shufflePow
        (∑ k ∈ Finset.range (N + 1), polyStiffnessGenTerm x₀ x₁ n m roots ε k) j -
      ∑ k' ∈ Finset.range (N + 1),
        ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.Iic k')).attach,
          (if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
            shuffleTuple fun r : Fin j ↦
              polyStiffnessGenTerm x₀ x₁ n m roots ε (ν.1 r (Finset.mem_univ r))
          else 0) ∈ TauCeti.WordSeries.filtration (N + 1) := by
  let gTerm := polyStiffnessGenTerm x₀ x₁ n m roots ε
  have hpow :
      TauCeti.WordSeries.shufflePow (∑ k ∈ Finset.range (N + 1), gTerm k) j =
        ∑ ν ∈ (Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.range (N + 1)),
          shuffleTuple fun r : Fin j ↦ gTerm (ν r (Finset.mem_univ r)) := by
    rw [TauCeti.WordSeries.shufflePow_def, map_sum,
      show (∑ k ∈ Finset.range (N + 1), TauCeti.WordSeries.toShuffle (gTerm k)) ^ j =
          ∏ _ : Fin j, ∑ k ∈ Finset.range (N + 1), TauCeti.WordSeries.toShuffle (gTerm k) by
        simp,
      Finset.prod_sum, ofShuffle_sum (R := R)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.prod_attach (Finset.univ : Finset (Fin j))
      (fun r ↦ TauCeti.WordSeries.toShuffle (gTerm (ν r (Finset.mem_univ r))))]
    exact ofShuffle_prod_fin _
  rw [hpow]
  have hinner : ∀ k' ∈ Finset.range (N + 1),
      (∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.Iic k')).attach,
        if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
          shuffleTuple fun r : Fin j ↦ gTerm (ν.1 r (Finset.mem_univ r))
        else 0) =
      ∑ ν ∈ (Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.range (N + 1)),
        if (∑ r : Fin j, ν r (Finset.mem_univ r)) = k' then
          shuffleTuple fun r : Fin j ↦ gTerm (ν r (Finset.mem_univ r))
        else 0 := by
    intro k' hk'
    rw [Finset.sum_attach ((Finset.univ : Finset (Fin j)).pi fun _ : Fin j ↦ Finset.Iic k')
      (fun ν ↦ if (∑ r : Fin j, ν r (Finset.mem_univ r)) = k' then
        shuffleTuple fun r : Fin j ↦ gTerm (ν r (Finset.mem_univ r)) else 0)]
    refine Finset.sum_subset_zero_on_sdiff
      (fun ν hν ↦ Finset.mem_pi.mpr fun r hr ↦ Finset.mem_range.mpr (by
        have := Finset.mem_Iic.mp (Finset.mem_pi.mp hν r hr)
        have := Finset.mem_range.mp hk'
        omega))
      (fun ν hν ↦ ?_) (fun _ _ ↦ rfl)
    have hnot := (Finset.mem_sdiff.mp hν).2
    split_ifs with hsum
    · exfalso; apply hnot; rw [Finset.mem_pi]; intro r hr
      rw [Finset.mem_Iic, ← hsum]
      exact Finset.single_le_sum (f := fun r ↦ ν r (Finset.mem_univ r))
        (fun _ _ ↦ Nat.zero_le _) hr
    · rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun ν _ ↦ ?_
  by_cases hle : (∑ r : Fin j, ν r (Finset.mem_univ r)) ≤ N
  · have hpick :
        (∑ k' ∈ Finset.range (N + 1),
          if (∑ r : Fin j, ν r (Finset.mem_univ r)) = k' then
            shuffleTuple fun r : Fin j ↦ gTerm (ν r (Finset.mem_univ r))
          else 0) =
        shuffleTuple fun r : Fin j ↦ gTerm (ν r (Finset.mem_univ r)) := by
      rw [Finset.sum_eq_single (∑ r : Fin j, ν r (Finset.mem_univ r))]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [hpick, sub_self]
    exact Ideal.zero_mem _
  · have hzero :
        (∑ k' ∈ Finset.range (N + 1),
          if (∑ r : Fin j, ν r (Finset.mem_univ r)) = k' then
            shuffleTuple fun r : Fin j ↦ gTerm (ν r (Finset.mem_univ r))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun k' hk' ↦ ?_
      have hklt := Finset.mem_range.mp hk'
      rw [ite_eq_right (by omega)]
    rw [hzero, sub_zero]
    have hmem := shuffleTuple_mem_filtration fun r : Fin j ↦
      polyStiffnessGenTerm_mem_filtration x₀ x₁ hn m roots ε (ν r (Finset.mem_univ r))
    have hdeg : N + 1 ≤ ∑ r : Fin j, (ν r (Finset.mem_univ r) + 1) * n := by
      have hsum' : (∑ r : Fin j, (ν r (Finset.mem_univ r) + 1) * n) =
          ((∑ r : Fin j, ν r (Finset.mem_univ r)) + j) * n := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hsum']
      have h1 : N + 1 ≤ (∑ r : Fin j, ν r (Finset.mem_univ r)) + j := by omega
      exact le_trans h1 (Nat.le_mul_of_pos_right _ hn)
    exact TauCeti.WordSeries.filtration_antitone hdeg hmem

private lemma coeff_sum_ws [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (w : FreeMonoid X) (f : ι → TauCeti.WordSeries X R) :
    TauCeti.WordSeries.coeff w (∑ i ∈ s, f i) = ∑ i ∈ s, TauCeti.WordSeries.coeff w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.WordSeries.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, TauCeti.WordSeries.coeff_add, ih, Finset.sum_insert ha]

/-- Full nonlinear polynomial-stiffness generating series theorem (Section 4, Eq. 24
`\label{eq:cgen_poly}`): for $n \ge 1$, the formal series $g = \sum_{k=0}^\infty g_k$
(`polyStiffnessGenSeries`) solves
$\bigl(\prod_i (1 - a_i x_0)^{\alpha_i}\bigr) g + x_0^n \sum_{j=2}^m \varepsilon_j g^{\shuffle j} =
x_0^{n-1} x_1$. -/
theorem polyStiffnessGenSeries_solves_eq24 [CommRing R] (x₀ x₁ : X) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (roots : List (R × ℕ)) (ε : ℕ → R) :
    let g := polyStiffnessGenSeries x₀ x₁ n m roots ε;
    factoredLinearDenom x₀ roots * g +
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
          ∑ j ∈ Finset.Icc 2 m, ε j • TauCeti.WordSeries.shufflePow g j =
      TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1 := by
  dsimp only
  let g := polyStiffnessGenSeries x₀ x₁ n m roots ε
  let gTerm := polyStiffnessGenTerm x₀ x₁ n m roots ε
  let S : ℕ → TauCeti.WordSeries X R := fun N ↦ ∑ k ∈ Finset.range (N + 1), gTerm k
  have hg_sub : ∀ N : ℕ, g - S N ∈ TauCeti.WordSeries.filtration (N + 1) := by
    intro N
    rw [TauCeti.WordSeries.mem_filtration]
    intro w hw
    rw [sub_eq_add_neg, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_neg,
      ← sub_eq_add_neg, sub_eq_zero]
    dsimp only [g, S]
    rw [polyStiffnessGenSeries_def, TauCeti.WordSeries.coeff_mk, coeff_sum_ws]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
    have hkge : w.toList.length + 1 ≤ k := by
      simp only [Finset.mem_range, not_lt] at hnot
      exact hnot
    have hlt : w.toList.length < (k + 1) * n := by
      have h1 : w.toList.length < k + 1 := by omega
      exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ hn)
    exact (TauCeti.WordSeries.mem_filtration _ _).mp
      (polyStiffnessGenTerm_mem_filtration x₀ x₁ hn m roots ε k) w hlt
  have hS_rec : ∀ N : ℕ,
      factoredLinearDenom x₀ roots * S (N + 1) +
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
          ∑ j ∈ Finset.Icc 2 m, ε j •
            ∑ k' ∈ Finset.range (N + 1),
              ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.Iic k')).attach,
                (if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
                  shuffleTuple fun r : Fin j ↦ gTerm (ν.1 r (Finset.mem_univ r))
                else 0) =
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1 := by
    intro N
    have hsplit : S (N + 1) = gTerm 0 + ∑ k' ∈ Finset.range (N + 1), gTerm (k' + 1) := by
      simp only [S, Finset.sum_range_succ']
      rw [add_comm]
    rw [hsplit, mul_add, Finset.mul_sum]
    have h0 : factoredLinearDenom x₀ roots * gTerm 0 =
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1 := by
      dsimp only [gTerm]
      rw [polyStiffnessGenTerm_zero, ← mul_assoc, factoredLinearDenom_mul_inv, one_mul]
    have hsucc : ∀ k' ∈ Finset.range (N + 1),
        factoredLinearDenom x₀ roots * gTerm (k' + 1) =
          -(TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
            ∑ j ∈ Finset.Icc 2 m,
              ε j • ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi
                  (fun _ : Fin j ↦ Finset.Iic k')).attach,
                if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
                  shuffleTuple fun r : Fin j ↦ gTerm (ν.1 r (Finset.mem_univ r))
                else 0) := by
      intro k' _
      dsimp only [gTerm]
      rw [polyStiffnessGenTerm_succ, mul_neg, ← mul_assoc, ← mul_assoc,
        factoredLinearDenom_mul_inv, one_mul]
    rw [h0, Finset.sum_congr rfl hsucc, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    abel
  ext w
  set N := w.toList.length
  have hdiff :
      (factoredLinearDenom x₀ roots * g +
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
          ∑ j ∈ Finset.Icc 2 m, ε j • TauCeti.WordSeries.shufflePow g j) -
      TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1 ∈
        TauCeti.WordSeries.filtration (N + 1) := by
    rw [← hS_rec N]
    have h1 : factoredLinearDenom x₀ roots * (g - S (N + 1)) ∈
        TauCeti.WordSeries.filtration (N + 1) := by
      have hsub1 : g - S (N + 1) = (g - S N) - gTerm (N + 1) := by
        simp only [S, Finset.sum_range_succ]
        abel
      rw [hsub1]
      refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (hg_sub N) ?_)
      exact TauCeti.WordSeries.filtration_antitone
        (le_trans (by omega) (Nat.le_mul_of_pos_right (N + 2) hn))
        (polyStiffnessGenTerm_mem_filtration x₀ x₁ hn m roots ε (N + 1))
    have h2 :
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
          ∑ j ∈ Finset.Icc 2 m, ε j •
            (TauCeti.WordSeries.shufflePow g j -
              ∑ k' ∈ Finset.range (N + 1),
                ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi
                    (fun _ : Fin j ↦ Finset.Iic k')).attach,
                  if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
                    shuffleTuple fun r : Fin j ↦ gTerm (ν.1 r (Finset.mem_univ r))
                  else 0) ∈ TauCeti.WordSeries.filtration (N + 1) := by
      refine Ideal.mul_mem_left _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
      rw [← smul_one_mul]
      refine Ideal.mul_mem_left _ _ ?_
      have hsp := sub_add_sub_cancel
        (TauCeti.WordSeries.shufflePow g j) (TauCeti.WordSeries.shufflePow (S N) j)
        (∑ k' ∈ Finset.range (N + 1),
          ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.Iic k')).attach,
            if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
              shuffleTuple fun r : Fin j ↦ gTerm (ν.1 r (Finset.mem_univ r))
            else 0)
      rw [← hsp]
      exact Ideal.add_mem _ (shufflePow_sub_mem_filtration (hg_sub N) j)
        (shufflePow_sum_range_decomp x₀ x₁ hn m roots ε N j)
    have hsum_eq :
        (factoredLinearDenom x₀ roots * g +
          TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
            ∑ j ∈ Finset.Icc 2 m, ε j • TauCeti.WordSeries.shufflePow g j) -
        (factoredLinearDenom x₀ roots * S (N + 1) +
          TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
            ∑ j ∈ Finset.Icc 2 m, ε j •
              ∑ k' ∈ Finset.range (N + 1),
                ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi
                    (fun _ : Fin j ↦ Finset.Iic k')).attach,
                  if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
                    shuffleTuple fun r : Fin j ↦ gTerm (ν.1 r (Finset.mem_univ r))
                  else 0) =
        factoredLinearDenom x₀ roots * (g - S (N + 1)) +
          TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
            ∑ j ∈ Finset.Icc 2 m, ε j •
              (TauCeti.WordSeries.shufflePow g j -
                ∑ k' ∈ Finset.range (N + 1),
                  ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi
                      (fun _ : Fin j ↦ Finset.Iic k')).attach,
                    if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
                      shuffleTuple fun r : Fin j ↦ gTerm (ν.1 r (Finset.mem_univ r))
                    else 0) := by
      simp only [mul_sub, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hsum_eq]
    exact Ideal.add_mem _ h1 h2
  have hw0 := (TauCeti.WordSeries.mem_filtration _ _).mp hdiff w (Nat.lt_succ_self N)
  rw [sub_eq_add_neg, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_neg,
    ← sub_eq_add_neg, sub_eq_zero] at hw0
  exact hw0

end PolynomialStiffness

/-! ### 2. Section 4 Sign Witness in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ -/

section Eq26Witness

/-- Counterexample in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ witnessing the sign
discrepancy in Eq. 26 (`\label{eq:gen_form}`, line 508): Eq. 26 writes
$g = g_0 + x_0^n \sum_{i=2}^m \varepsilon_i g^{\shuffle i} / \prod_i (1 - a_i x_0)^{\alpha_i}$
with a `+` sign, whose one-step iterate $g^+ = x_1 + x_0 (x_1 \shuffle x_1)$ fails Eq. 24
(`\label{eq:cgen_poly}`, $g + x_0 (g \shuffle g) = x_1$) on the word $x_0 x_1^2$ (giving
coefficient $4 \ne 0$), whereas the `-` sign in Eq. 28 (`polyStiffnessGenSeries`) solves
Eq. 24 identically. -/
theorem erratum_eq26_sign :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let roots : List (ℚ × ℕ) := []
    let ε : ℕ → ℚ := fun _ ↦ 1
    let gPlus1 : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      TauCeti.WordSeries.X x₁ +
        TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)
    let gMinus := polyStiffnessGenSeries x₀ x₁ 1 2 roots ε
    let w : FreeMonoid MultipleZeta.HoffmanLetter :=
      FreeMonoid.of x₀ * FreeMonoid.of x₁ * FreeMonoid.of x₁
    (TauCeti.WordSeries.coeff w
        (factoredLinearDenom x₀ roots * gPlus1 +
          TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ 1) 1 *
            ∑ j ∈ Finset.Icc 2 2, ε j • TauCeti.WordSeries.shufflePow gPlus1 j) ≠
      TauCeti.WordSeries.coeff w
        (TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (1 - 1) * FreeMonoid.of x₁) 1)) ∧
    (TauCeti.WordSeries.coeff w
        (factoredLinearDenom x₀ roots * gMinus +
          TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ 1) 1 *
            ∑ j ∈ Finset.Icc 2 2, ε j • TauCeti.WordSeries.shufflePow gMinus j) =
      TauCeti.WordSeries.coeff w
        (TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (1 - 1) * FreeMonoid.of x₁) 1)) := by
  dsimp only
  set x₀ : MultipleZeta.HoffmanLetter := .x
  set x₁ : MultipleZeta.HoffmanLetter := .y
  set w : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.of x₀ * FreeMonoid.of x₁ * FreeMonoid.of x₁
  refine ⟨?_, ?_⟩
  · have hdenom : factoredLinearDenom x₀ ([] : List (ℚ × ℕ)) = 1 := by
      simp [factoredLinearDenom_def]
    have hmon1 : TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ 1) (1 : ℚ) =
        TauCeti.WordSeries.X x₀ := by
      have h := monomial_of_pow_one (R := ℚ) x₀ 1
      simpa using h
    have hmonR : TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (1 - 1) * FreeMonoid.of x₁)
        (1 : ℚ) = TauCeti.WordSeries.X x₁ := by
      have h0 : (FreeMonoid.of x₀) ^ (1 - 1) = (1 : FreeMonoid MultipleZeta.HoffmanLetter) := by
        rw [Nat.sub_self, pow_zero]
      have h1 := monomial_of_pow_one (R := ℚ) x₁ 1
      rw [h0, one_mul]
      simpa using h1
    rw [hdenom, hmon1, hmonR, Finset.Icc_self, Finset.sum_singleton, one_mul, one_smul]
    have hw_ne : w ≠ FreeMonoid.of x₁ := by
      intro h; have hl :=
        congrArg (fun u : FreeMonoid MultipleZeta.HoffmanLetter ↦ u.toList.length) h
      simp [w, FreeMonoid.toList_mul] at hl
    rw [TauCeti.WordSeries.coeff_X, ite_eq_right hw_ne]
    have hsh11 : (TauCeti.WordSeries.X x₁ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) ⧢
        TauCeti.WordSeries.X x₁ =
          (2 : ℚ) • (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁) := by
      have h := of_pow_shuffleMul_of_pow (R := ℚ) x₁ (k := 1) (n := 2) (by decide)
      have hx1 : TauCeti.WordSeries.monomial (FreeMonoid.of x₁ ^ 1) (1 : ℚ) =
          TauCeti.WordSeries.X x₁ := by
        simpa using monomial_of_pow_one (R := ℚ) x₁ 1
      have hx2 : TauCeti.WordSeries.monomial (FreeMonoid.of x₁ ^ 2) (1 : ℚ) =
          TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁ := by
        simpa [sq] using monomial_of_pow_one (R := ℚ) x₁ 2
      rw [show (2 : ℕ) - 1 = 1 from rfl, hx1, hx2, show Nat.choose 2 1 = 2 from rfl] at h
      exact h
    have hcoeff_w : TauCeti.WordSeries.coeff w
        (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁)) =
          (1 : ℚ) := by
      rw [coeff_X_mul (R := ℚ)]
      simp [w, FreeMonoid.toList_mul, coeff_X_mul (R := ℚ), TauCeti.WordSeries.coeff_X]
    have hsp2 : TauCeti.WordSeries.shufflePow
        ((TauCeti.WordSeries.X x₁ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) +
          TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)) 2 =
        (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁) +
          (2 : ℚ) • (TauCeti.WordSeries.X x₁ ⧢
            (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁))) +
          ((TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)) ⧢
            (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁))) := by
      rw [TauCeti.WordSeries.shufflePow_succ, TauCeti.WordSeries.shufflePow_one,
        TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.shuffleMul_add,
        TauCeti.WordSeries.shuffleMul_add,
        TauCeti.WordSeries.shuffleMul_comm
          (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁))
          (TauCeti.WordSeries.X x₁), two_smul]
      abel
    have hfil3 :
        ((TauCeti.WordSeries.X x₀ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) *
              (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)) ⧢
            (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)) ∈
          TauCeti.WordSeries.filtration 6 := by
      have hf : ((TauCeti.WordSeries.X x₀ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) *
            (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)) ∈
          TauCeti.WordSeries.filtration 3 := by
        rw [hsh11, mul_smul_comm]
        rw [← smul_one_mul]
        refine Ideal.mul_mem_left _ _ ?_
        have h1 : (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) ∈
            TauCeti.WordSeries.filtration 1 := by
          rw [TauCeti.WordSeries.mem_filtration]; intro u hu
          rw [TauCeti.WordSeries.coeff_X, ite_eq_right (fun h ↦ by subst h; simp at hu)]
        have h2 : (TauCeti.WordSeries.X x₁ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) ∈
            TauCeti.WordSeries.filtration 1 := by
          rw [TauCeti.WordSeries.mem_filtration]; intro u hu
          rw [TauCeti.WordSeries.coeff_X, ite_eq_right (fun h ↦ by subst h; simp at hu)]
        simpa using TauCeti.WordSeries.mul_mem_filtration h1
          (TauCeti.WordSeries.mul_mem_filtration h2 h2)
      simpa using TauCeti.WordSeries.shuffleMul_mem_filtration hf hf
    have hcoeff_fil : TauCeti.WordSeries.coeff w
        ((TauCeti.WordSeries.X x₀ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) *
          ((TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)) ⧢
            (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ ⧢ TauCeti.WordSeries.X x₁)))) =
              0 := by
      refine (TauCeti.WordSeries.mem_filtration _ 6).mp
        (Ideal.mul_mem_left _ (TauCeti.WordSeries.X x₀) hfil3) w ?_
      simp [w, FreeMonoid.toList_mul]
    have hsh_x1 : (TauCeti.WordSeries.X x₁ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) ⧢
        (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁)) =
        TauCeti.WordSeries.X x₁ *
          (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁)) +
        TauCeti.WordSeries.X x₀ *
          (TauCeti.WordSeries.X x₁ ⧢ (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁)) := by
      have h := of_mul_shuffleMul_of_mul (R := ℚ) x₁ x₀ 1
        (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁)
      simpa only [mul_one, one_shuffleMul_eq] using h
    rw [hsp2]
    simp only [mul_add, TauCeti.WordSeries.coeff_add, hcoeff_fil, add_zero]
    rw [hsh11]
    simp only [mul_add, TauCeti.WordSeries.shuffleMul_smul,
      mul_smul_comm, smul_smul, hsh_x1, TauCeti.WordSeries.coeff_add,
      TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_X, ite_eq_right hw_ne, zero_add,
      smul_eq_mul, hcoeff_w, mul_one]
    have hc_x0x1 : TauCeti.WordSeries.coeff w
        ((TauCeti.WordSeries.X x₀ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) *
          (TauCeti.WordSeries.X x₁ *
            (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁)))) =
            0 := by
      rw [coeff_X_mul (R := ℚ)]; simp [w, FreeMonoid.toList_mul, coeff_X_mul (R := ℚ)]
    have hc_x0x0 : TauCeti.WordSeries.coeff w
        ((TauCeti.WordSeries.X x₀ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) *
          (TauCeti.WordSeries.X x₀ *
            (TauCeti.WordSeries.X x₁ ⧢ (TauCeti.WordSeries.X x₁ * TauCeti.WordSeries.X x₁)))) =
            0 := by
      rw [coeff_X_mul (R := ℚ)]; simp [w, FreeMonoid.toList_mul, coeff_X_mul (R := ℚ)]
    rw [hc_x0x1, hc_x0x0]
    norm_num
  · exact congrArg (TauCeti.WordSeries.coeff w)
      (polyStiffnessGenSeries_solves_eq24 x₀ x₁ (le_refl 1) 2 [] (fun _ ↦ 1))

end Eq26Witness

end Papers.arxiv_2209_05169
