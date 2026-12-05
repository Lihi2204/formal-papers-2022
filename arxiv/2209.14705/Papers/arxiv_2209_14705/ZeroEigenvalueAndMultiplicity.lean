module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2209_14705.PureMatrixHyperbolicity
public import Papers.arxiv_2209_14705.Setting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Topology.Algebra.Polynomial

/-!
# Zero Eigenvalues, Algebraic Multiplicity One, and SN-Pair Root Constructions

Formalizes Sections 5 and 6 (with Section 10 proofs) of Nicola Vassena, *"Structural conditions
for saddle-node bifurcations in chemical reaction networks"*, `arXiv:2209.14705` (SIAM J. Appl.
Dyn. Syst. 22(3), 1639–1672, 2023), under standard Lean axioms.

## Source correspondence (`VassenSN_revised.tex`)
- Lemma `\ref{Lemma2}` (L795–810): `cs_exists_diff_of_isMinimalDistance`.
- Lemma `\ref{mindistsol}` (L358–364, L814–822): `epsRescale`, `behaviorPoly_epsRescale`.
- Lemma `\ref{mainlemma}` (L368–373, L826–833): `exists_opposite_cs_iff_isMinimalDistance`.
- Theorem `\ref{det0}` (L172–179, L307–311, L836–850): `exists_pos_root_behaviorPoly_iff`,
  `exists_pos_root_behaviorPoly_iff_on_reactants`.
- Proposition `\eqref{snsyst}` (L382–390): `HasSimpleZeroEigenvalue`,
  `hasSimpleZeroEigenvalue_iff_det_eq_zero_and_adjTrace_ne_zero`.
- Lemma `\ref{simple0}` (L410–412, L861–891): `exists_eps_zero_simple_root`,
  `exists_tendsto_simple_root_of_eps_zero`, `exists_pos_root_snsyst_of_isSNPair`.
-/

public section

namespace Papers.arxiv_2209_14705

open Filter Matrix Polynomial Topology

section MinimalDistanceAndRescaling

variable {M E : Type*}

/-- Minimal-distance separation: if `J₁` and `J₂` are nonzero Child Selections at minimal
distance, every other nonzero Child Selection `J₃` differs from both at some species `mStar`. -/
theorem cs_exists_diff_of_isMinimalDistance
    [Fintype M] [DecidableEq M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ J₃ : ChildSelection Γ}
    (hmin : IsMinimalDistance J₁ J₂) (h31 : J₃ ≠ J₁) (h32 : J₃ ≠ J₂)
    (h3nz : IsNonzeroCS J₃) :
    ∃ mStar : M, J₃ mStar ≠ J₁ mStar ∧ J₃ mStar ≠ J₂ mStar := by
  classical
  by_contra hnot; push Not at hnot
  have hchoice : ∀ m : M, J₃ m = J₁ m ∨ J₃ m = J₂ m := fun m ↦
    if h1 : J₃ m = J₁ m then Or.inl h1 else Or.inr (hnot m h1)
  let D : Finset M := Finset.univ.filter fun m : M ↦ J₁ m ≠ J₂ m
  have hsub : ∀ J' ∈ ({J₁, J₂} : Finset (ChildSelection Γ)),
      (Finset.univ.filter fun m : M ↦ J' m ≠ J₃ m) ⊆ D := by
    intro J' hJ' m hm; rw [Finset.mem_filter] at hm ⊢
    refine ⟨Finset.mem_univ m, fun heq ↦ hm.2 ?_⟩
    rcases Finset.mem_insert.mp hJ' with rfl | hJ'2
    · rcases hchoice m with h | h <;> simp [h, heq]
    · rw [Finset.mem_singleton.mp hJ'2]; rcases hchoice m with h | h <;> simp [h, heq]
  obtain ⟨m₂, hm2⟩ : ∃ m₂ : M, J₃ m₂ ≠ J₂ m₂ := by
    by_contra h; push Not at h; exact h32 (DFunLike.ext _ _ h)
  have hm2_eq : J₃ m₂ = J₁ m₂ := (hchoice m₂).resolve_right hm2
  have hd13 : csDist J₁ J₃ < csDist J₁ J₂ := by
    rw [csDist_def, csDist_def]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (hsub J₁ (Finset.mem_insert_self _ _))).mpr ⟨m₂,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hm2 (hm2_eq.trans heq)⟩,
      by rw [Finset.mem_filter, not_and, not_not]; exact fun _ ↦ hm2_eq.symm⟩)
  obtain ⟨m₁, hm1⟩ : ∃ m₁ : M, J₃ m₁ ≠ J₁ m₁ := by
    by_contra h; push Not at h; exact h31 (DFunLike.ext _ _ h)
  have hm1_eq : J₃ m₁ = J₂ m₁ := (hchoice m₁).resolve_left hm1
  have hd23 : csDist J₂ J₃ < csDist J₁ J₂ := by
    rw [csDist_def, csDist_def]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (hsub J₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).mpr ⟨m₁,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hm1 (hm1_eq.trans heq.symm)⟩,
      by rw [Finset.mem_filter, not_and, not_not]; exact fun _ ↦ hm1_eq.symm⟩)
  exact h3nz (hmin.2.2.2 J₃ hd13 hd23)

/-- The $\varepsilon$-rescaling of derivative coordinates relative to `J₁, J₂`: keeps `r' j m` on
entries appearing in `J₁` or `J₂` and scales all other entries to `ε * rbar j m`. -/
@[expose]
def epsRescale [DecidableEq E] {Γ : ChemicalNetwork M E}
    (J₁ J₂ : ChildSelection Γ) (r' rbar : E → M → ℝ) (ε : ℝ) (j : E) (m : M) : ℝ :=
  if j = J₁ m ∨ j = J₂ m then r' j m else ε * rbar j m

theorem epsRescale_def [DecidableEq E] {Γ : ChemicalNetwork M E}
    (J₁ J₂ : ChildSelection Γ) (r' rbar : E → M → ℝ) (ε : ℝ) :
    epsRescale J₁ J₂ r' rbar ε =
      fun j m ↦ if j = J₁ m ∨ j = J₂ m then r' j m else ε * rbar j m := rfl

@[simp, grind =] theorem epsRescale_apply [DecidableEq E] {Γ : ChemicalNetwork M E}
    (J₁ J₂ : ChildSelection Γ) (r' rbar : E → M → ℝ) (ε : ℝ) (j : E) (m : M) :
    epsRescale J₁ J₂ r' rbar ε j m =
      if j = J₁ m ∨ j = J₂ m then r' j m else ε * rbar j m := rfl

theorem epsRescale_pos [DecidableEq E] {Γ : ChemicalNetwork M E}
    (J₁ J₂ : ChildSelection Γ) {r' rbar : E → M → ℝ} {ε : ℝ}
    (hr' : ∀ j m, 0 < r' j m) (hrbar : ∀ j m, 0 < rbar j m) (hε : 0 < ε) :
    ∀ j m, 0 < epsRescale J₁ J₂ r' rbar ε j m := fun j m ↦ by
  rw [epsRescale_apply]; split_ifs <;> [exact hr' j m; exact mul_pos hε (hrbar j m)]

theorem epsRescale_pos_on_reactants [DecidableEq E] {Γ : ChemicalNetwork M E}
    (J₁ J₂ : ChildSelection Γ) {r' rbar : E → M → ℝ} {ε : ℝ}
    (hr' : ∀ j m, Γ.IsReactant j m → 0 < r' j m)
    (hrbar : ∀ j m, Γ.IsReactant j m → 0 < rbar j m) (hε : 0 < ε) :
    ∀ j m, Γ.IsReactant j m → 0 < epsRescale J₁ J₂ r' rbar ε j m := fun j m hrm ↦ by
  rw [epsRescale_apply]; split_ifs <;> [exact hr' j m hrm; exact mul_pos hε (hrbar j m hrm)]

/-- Single-entry update of a symbolic derivative array `r'` at `(j₀, m₀)` to `ρ`. -/
@[expose]
def updateEntry [DecidableEq E] [DecidableEq M]
    (r' : E → M → ℝ) (j₀ : E) (m₀ : M) (ρ : ℝ) (j : E) (m : M) : ℝ :=
  if j = j₀ ∧ m = m₀ then ρ else r' j m

theorem updateEntry_def [DecidableEq E] [DecidableEq M]
    (r' : E → M → ℝ) (j₀ : E) (m₀ : M) (ρ : ℝ) :
    updateEntry r' j₀ m₀ ρ = fun j m ↦ if j = j₀ ∧ m = m₀ then ρ else r' j m := rfl

@[simp, grind =] theorem updateEntry_apply [DecidableEq E] [DecidableEq M]
    (r' : E → M → ℝ) (j₀ : E) (m₀ : M) (ρ : ℝ) (j : E) (m : M) :
    updateEntry r' j₀ m₀ ρ j m = if j = j₀ ∧ m = m₀ then ρ else r' j m := rfl

theorem updateEntry_of_ne [DecidableEq E] [DecidableEq M]
    (r' : E → M → ℝ) (j₀ : E) (m₀ : M) (ρ : ℝ) {j : E} {m : M} (hne : j ≠ j₀ ∨ m ≠ m₀) :
    updateEntry r' j₀ m₀ ρ j m = r' j m := by
  rw [updateEntry_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩
  exact False.elim (hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl))

theorem updateEntry_self_eq [DecidableEq E] [DecidableEq M]
    (r' : E → M → ℝ) (j₀ : E) (m₀ : M) :
    updateEntry r' j₀ m₀ (r' j₀ m₀) = r' := by
  ext j m; rw [updateEntry_apply]; split_ifs with h <;> simp [h]

theorem updateEntry_pos [DecidableEq E] [DecidableEq M]
    {r' : E → M → ℝ} (hr' : ∀ j m, 0 < r' j m) (j₀ : E) (m₀ : M) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ j m, 0 < updateEntry r' j₀ m₀ ρ j m := fun j m ↦ by
  rw [updateEntry_apply]; split_ifs <;> [exact hρ; exact hr' j m]

theorem epsRescale_updateEntry_left [DecidableEq E] [DecidableEq M]
    {Γ : ChemicalNetwork M E} (J₁ J₂ : ChildSelection Γ) (r' rbar : E → M → ℝ)
    (mStar : M) (ρ ε : ℝ) :
    epsRescale J₁ J₂ (updateEntry r' (J₁ mStar) mStar ρ) rbar ε =
      updateEntry (epsRescale J₁ J₂ r' rbar ε) (J₁ mStar) mStar ρ := by
  ext j m; by_cases hj : j = J₁ mStar <;> by_cases hm : m = mStar <;> simp [hj, hm]

theorem behaviorMonomial_updateEntry_of_eq [Fintype M] [DecidableEq M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J : ChildSelection Γ} {mStar : M} {j₀ : E}
    (hm : J mStar = j₀) (r' : E → M → ℝ) (ρ : ℝ) :
    behaviorMonomial J (updateEntry r' j₀ mStar ρ) =
      ρ * ∏ m ∈ Finset.univ.erase mStar, r' (J m) m := by
  rw [behaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar)]
  exact congrArg₂ (· * ·) (by simp [hm]) (Finset.prod_congr rfl fun m hm_er ↦
    updateEntry_of_ne r' j₀ mStar ρ (Or.inr (Finset.ne_of_mem_erase hm_er)))

theorem behaviorMonomial_updateEntry_of_ne [Fintype M] [DecidableEq M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J : ChildSelection Γ} {mStar : M} {j₀ : E}
    (hm : J mStar ≠ j₀) (r' : E → M → ℝ) (ρ : ℝ) :
    behaviorMonomial J (updateEntry r' j₀ mStar ρ) = behaviorMonomial J r' := by
  rw [behaviorMonomial_def, behaviorMonomial_def]
  exact Finset.prod_congr rfl fun m _ ↦ if heq : m = mStar then
    heq ▸ updateEntry_of_ne r' j₀ mStar ρ (Or.inl (heq ▸ hm))
  else updateEntry_of_ne r' j₀ mStar ρ (Or.inr heq)

private lemma prod_epsRescale_eq_mul_pow {M E : Type*} [DecidableEq E]
    {Γ : ChemicalNetwork M E} (J₁ J₂ J : ChildSelection Γ)
    (r' rbar : E → M → ℝ) (ε : ℝ) (s : Finset M) :
    (∏ m ∈ s, epsRescale J₁ J₂ r' rbar ε (J m) m) =
      ((∏ m ∈ s.filter (fun m : M ↦ J m = J₁ m ∨ J m = J₂ m), r' (J m) m) *
       (∏ m ∈ s.filter (fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m)), rbar (J m) m)) *
        ε ^ (s.filter (fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m))).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun m : M ↦ J m = J₁ m ∨ J m = J₂ m)
    (fun m ↦ epsRescale J₁ J₂ r' rbar ε (J m) m)]
  have h1 : ∏ m ∈ s.filter (fun m : M ↦ J m = J₁ m ∨ J m = J₂ m),
      epsRescale J₁ J₂ r' rbar ε (J m) m =
      ∏ m ∈ s.filter (fun m : M ↦ J m = J₁ m ∨ J m = J₂ m), r' (J m) m :=
    Finset.prod_congr rfl fun m hm ↦ by
      rw [epsRescale_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hm).2 h]
  have h2 : ∏ m ∈ s.filter (fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m)),
      epsRescale J₁ J₂ r' rbar ε (J m) m =
      ε ^ (s.filter (fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m))).card *
        ∏ m ∈ s.filter (fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m)), rbar (J m) m := by
    calc ∏ m ∈ s.filter (fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m)),
          epsRescale J₁ J₂ r' rbar ε (J m) m
      _ = ∏ m ∈ s.filter (fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m)), (ε * rbar (J m) m) :=
          Finset.prod_congr rfl fun m hm ↦ by
            rw [epsRescale_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hm).2]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [h1, h2]; ring

/-- Single-variable $\varepsilon$-rescaling expansion: varying `ρ = r'_{J₁ mStar, mStar}` (with
`J₁ mStar ≠ J₂ mStar`) expresses `Γ.behaviorPoly` as `a.eval ε * ρ + b.eval ε` for polynomials
`a, b : Polynomial ℝ`. -/
theorem behaviorPoly_epsRescale_update
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ} (hmin : IsMinimalDistance J₁ J₂)
    {mStar : M} (hmStar : J₁ mStar ≠ J₂ mStar) (r' rbar : E → M → ℝ) :
    ∃ a b : Polynomial ℝ,
      a.eval 0 = behaviorCoeff J₁ * ∏ m ∈ Finset.univ.erase mStar, r' (J₁ m) m ∧
      b.eval 0 = behaviorCoeff J₂ * behaviorMonomial J₂ r' ∧
      ∀ ρ ε : ℝ,
        Γ.behaviorPoly (epsRescale J₁ J₂ (updateEntry r' (J₁ mStar) mStar ρ) rbar ε) =
          a.eval ε * ρ + b.eval ε := by
  classical
  let Srest := Finset.univ \ ({J₁, J₂} : Finset (ChildSelection Γ))
  let offS : Finset M → ChildSelection Γ → Finset M :=
    fun s J ↦ s.filter fun m : M ↦ ¬ (J m = J₁ m ∨ J m = J₂ m)
  let onS : Finset M → ChildSelection Γ → Finset M :=
    fun s J ↦ s.filter fun m : M ↦ J m = J₁ m ∨ J m = J₂ m
  let mkTerm : Finset M → ChildSelection Γ → Polynomial ℝ := fun s J ↦
    Polynomial.C (behaviorCoeff J *
      ((∏ m ∈ onS s J, r' (J m) m) * (∏ m ∈ offS s J, rbar (J m) m))) *
      Polynomial.X ^ (offS s J).card
  let aTail := ∑ J ∈ Srest.filter (fun J ↦ J mStar = J₁ mStar),
    mkTerm (Finset.univ.erase mStar) J
  let bTail := ∑ J ∈ Srest.filter (fun J ↦ J mStar ≠ J₁ mStar), mkTerm Finset.univ J
  let a := Polynomial.C (behaviorCoeff J₁ * ∏ m ∈ Finset.univ.erase mStar, r' (J₁ m) m) + aTail
  let b := Polynomial.C (behaviorCoeff J₂ * behaviorMonomial J₂ r') + bTail
  have htail0 : ∀ {s : Finset M} (T : Finset (ChildSelection Γ)),
      (∀ J ∈ T, J ∈ Srest) → (∀ J ∈ T, behaviorCoeff J ≠ 0 → ∃ m' ∈ s,
        J m' ≠ J₁ m' ∧ J m' ≠ J₂ m') → (∑ J ∈ T, mkTerm s J).eval 0 = 0 := by
    intro s T _ hmem; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    by_cases hnz : behaviorCoeff J = 0
    · simp [mkTerm, hnz]
    · obtain ⟨m', hm', hm1, hm2⟩ := hmem J hJ hnz
      have hpos : 0 < (offS s J).card :=
        Finset.card_pos.mpr ⟨m', Finset.mem_filter.mpr ⟨hm', not_or.mpr ⟨hm1, hm2⟩⟩⟩
      simp [mkTerm, zero_pow hpos.ne']
  have hdiff : ∀ J ∈ Srest, behaviorCoeff J ≠ 0 → ∃ m' : M, J m' ≠ J₁ m' ∧ J m' ≠ J₂ m' := by
    intro J hJ hnz; have hmem := Finset.mem_sdiff.mp hJ
    exact cs_exists_diff_of_isMinimalDistance hmin
      (fun h ↦ hmem.2 (by simp [h])) (fun h ↦ hmem.2 (by simp [h])) hnz
  have haTail0 : aTail.eval 0 = 0 := htail0 _ (fun _ hJ ↦ (Finset.mem_filter.mp hJ).1)
    fun J hJ hnz ↦ let ⟨m', hm1, hm2⟩ := hdiff J (Finset.mem_filter.mp hJ).1 hnz
      ⟨m', Finset.mem_erase.mpr ⟨fun h ↦ hm1 (h ▸ (Finset.mem_filter.mp hJ).2),
        Finset.mem_univ _⟩, hm1, hm2⟩
  have hbTail0 : bTail.eval 0 = 0 := htail0 _ (fun _ hJ ↦ (Finset.mem_filter.mp hJ).1)
    fun J hJ hnz ↦ let ⟨m', hm1, hm2⟩ := hdiff J (Finset.mem_filter.mp hJ).1 hnz
      ⟨m', Finset.mem_univ _, hm1, hm2⟩
  refine ⟨a, b, by simp only [a, Polynomial.eval_add, Polynomial.eval_C, haTail0, add_zero],
    by simp only [b, Polynomial.eval_add, Polynomial.eval_C, hbTail0, add_zero], fun ρ ε ↦ ?_⟩
  rw [ChemicalNetwork.behaviorPoly_eq_sum,
    ← Finset.sum_sdiff (s₁ := ({J₁, J₂} : Finset (ChildSelection Γ))) (Finset.subset_univ _),
    add_comm]
  have hlead : ∑ J ∈ ({J₁, J₂} : Finset (ChildSelection Γ)),
      behaviorCoeff J * behaviorMonomial J
        (epsRescale J₁ J₂ (updateEntry r' (J₁ mStar) mStar ρ) rbar ε) =
      (behaviorCoeff J₁ * ∏ m ∈ Finset.univ.erase mStar, r' (J₁ m) m) * ρ +
        behaviorCoeff J₂ * behaviorMonomial J₂ r' := by
    rw [Finset.sum_pair hmin.1, epsRescale_updateEntry_left,
      behaviorMonomial_updateEntry_of_eq rfl, behaviorMonomial_updateEntry_of_ne hmStar.symm]
    simp only [behaviorMonomial_def, epsRescale_apply, true_or, or_true, ↓reduceIte]; ring
  have ha_term : ∑ J ∈ Srest.filter (fun J ↦ J mStar = J₁ mStar),
      behaviorCoeff J * behaviorMonomial J
        (epsRescale J₁ J₂ (updateEntry r' (J₁ mStar) mStar ρ) rbar ε) = aTail.eval ε * ρ := by
    simp only [aTail, mkTerm, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [epsRescale_updateEntry_left,
      behaviorMonomial_updateEntry_of_eq (Finset.mem_filter.mp hJ).2,
      prod_epsRescale_eq_mul_pow]; dsimp only [onS, offS]; ring
  have hb_term : ∑ J ∈ Srest.filter (fun J ↦ J mStar ≠ J₁ mStar),
      behaviorCoeff J * behaviorMonomial J
        (epsRescale J₁ J₂ (updateEntry r' (J₁ mStar) mStar ρ) rbar ε) = bTail.eval ε := by
    simp only [bTail, mkTerm, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [epsRescale_updateEntry_left,
      behaviorMonomial_updateEntry_of_ne (Finset.mem_filter.mp hJ).2,
      behaviorMonomial_def, prod_epsRescale_eq_mul_pow]; dsimp only [onS, offS]; ring
  rw [hlead, ← Finset.sum_filter_add_sum_filter_not Srest (fun J ↦ J mStar = J₁ mStar),
    ha_term, hb_term]
  simp only [a, b, Polynomial.eval_add, Polynomial.eval_C]; ring

/-- Polynomial $\varepsilon$-rescaling expansion: when `J₁, J₂` are at minimal distance,
$\det G(\mathbf{r}'(\varepsilon))$ equals
$\alpha_{\mathbf{J}_1} \mathbf{r}'[\mathbf{J}_1] + \alpha_{\mathbf{J}_2} \mathbf{r}'[\mathbf{J}_2]
+ q(\varepsilon)$ for a univariate polynomial $q$ with $q(0) = 0$. -/
theorem behaviorPoly_epsRescale [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ} (hmin : IsMinimalDistance J₁ J₂)
    (r' rbar : E → M → ℝ) :
    ∃ q : Polynomial ℝ, q.coeff 0 = 0 ∧ ∀ ε : ℝ,
      Γ.behaviorPoly (epsRescale J₁ J₂ r' rbar ε) =
        behaviorCoeff J₁ * behaviorMonomial J₁ r' +
          behaviorCoeff J₂ * behaviorMonomial J₂ r' + q.eval ε := by
  obtain ⟨mStar, hmStar⟩ : ∃ mStar : M, J₁ mStar ≠ J₂ mStar := by
    by_contra h; push Not at h; exact hmin.1 (DFunLike.ext _ _ h)
  obtain ⟨a, b, ha0, hb0, hab⟩ := behaviorPoly_epsRescale_update hmin hmStar r' rbar
  let ρ := r' (J₁ mStar) mStar
  let lead := behaviorCoeff J₁ * behaviorMonomial J₁ r' +
    behaviorCoeff J₂ * behaviorMonomial J₂ r'
  refine ⟨a * Polynomial.C ρ + b - Polynomial.C lead, ?_, fun ε ↦ ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      ha0, hb0, lead]
    have hm1 : behaviorMonomial J₁ r' = ρ * ∏ m ∈ Finset.univ.erase mStar, r' (J₁ m) m := by
      rw [behaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar)]
    rw [hm1]; ring
  · have h := hab ρ ε
    rw [show updateEntry r' (J₁ mStar) mStar ρ = r' from updateEntry_self_eq _ _ _] at h
    simp only [h, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    ring

@[simp] theorem behaviorPoly_epsRescale_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ} (hmin : IsMinimalDistance J₁ J₂)
    (r' rbar : E → M → ℝ) :
    Γ.behaviorPoly (epsRescale J₁ J₂ r' rbar 0) =
      behaviorCoeff J₁ * behaviorMonomial J₁ r' + behaviorCoeff J₂ * behaviorMonomial J₂ r' := by
  obtain ⟨q, hq0, hq⟩ := behaviorPoly_epsRescale hmin r' rbar
  rw [hq 0, ← Polynomial.coeff_zero_eq_eval_zero, hq0, add_zero]

theorem hasDerivAt_behaviorPoly_epsRescale_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ} (hmin : IsMinimalDistance J₁ J₂)
    {mStar : M} (hmStar : J₁ mStar ≠ J₂ mStar) (r' rbar : E → M → ℝ) (ρ : ℝ) :
    HasDerivAt
      (fun t ↦ Γ.behaviorPoly (epsRescale J₁ J₂ (updateEntry r' (J₁ mStar) mStar t) rbar 0))
      (behaviorCoeff J₁ * ∏ m ∈ Finset.univ.erase mStar, r' (J₁ m) m) ρ := by
  obtain ⟨a, b, ha0, _, hab⟩ := behaviorPoly_epsRescale_update hmin hmStar r' rbar
  have hfun : (fun t ↦ Γ.behaviorPoly
      (epsRescale J₁ J₂ (updateEntry r' (J₁ mStar) mStar t) rbar 0)) =
      fun t ↦ a.eval 0 * t + b.eval 0 := by ext t; exact hab t 0
  rw [hfun, ← ha0]
  simpa using ((hasDerivAt_id ρ).const_mul (a.eval 0)).add_const (b.eval 0)

end MinimalDistanceAndRescaling

section OppositePairsAndDetZero

variable {M E : Type*}

/-- Existence of two Child Selections with opposite-sign behavior coefficients is equivalent to
existence of two Child Selections at minimal distance with opposite-sign behavior coefficients. -/
theorem exists_opposite_cs_iff_isMinimalDistance
    [Fintype M] [DecidableEq M] [Finite E] [DecidableEq E] {Γ : ChemicalNetwork M E} :
    (∃ J₁ J₂ : ChildSelection Γ, behaviorCoeff J₁ * behaviorCoeff J₂ < 0) ↔
      (∃ J₃ J₄ : ChildSelection Γ,
        IsMinimalDistance J₃ J₄ ∧ behaviorCoeff J₃ * behaviorCoeff J₄ < 0) := by
  have := Fintype.ofFinite E
  constructor
  · rintro ⟨J₁, J₂, h12⟩
    let negSet : Finset (ChildSelection Γ) := Finset.univ.filter fun J ↦ behaviorCoeff J < 0
    let posSet : Finset (ChildSelection Γ) := Finset.univ.filter fun J ↦ 0 < behaviorCoeff J
    have hne_pair : (negSet ×ˢ posSet).Nonempty := by
      rcases mul_neg_iff.mp h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(J₂, J₁), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩⟩
      · exact ⟨(J₁, J₂), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩
    obtain ⟨⟨J₃, J₄⟩, hmem, hmin_dist⟩ :=
      Finset.exists_min_image (negSet ×ˢ posSet) (fun p ↦ csDist p.1 p.2) hne_pair
    obtain ⟨h3_mem, h4_mem⟩ := Finset.mem_product.mp hmem
    have h3neg : behaviorCoeff J₃ < 0 := (Finset.mem_filter.mp h3_mem).2
    have h4pos : 0 < behaviorCoeff J₄ := (Finset.mem_filter.mp h4_mem).2
    refine ⟨J₃, J₄, ⟨fun heq ↦ by linarith [heq ▸ h3neg], h3neg.ne, h4pos.ne', ?_⟩,
      mul_neg_of_neg_of_pos h3neg h4pos⟩
    intro J₅ h35 h45; by_contra h5nz
    rcases lt_or_gt_of_ne h5nz with h5neg | h5pos
    · have hle := hmin_dist (J₅, J₄) (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5neg⟩, h4_mem⟩)
      rw [csDist_comm J₅ J₄] at hle; exact absurd hle (not_le_of_gt h45)
    · have hle := hmin_dist (J₃, J₅) (Finset.mem_product.mpr
        ⟨h3_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5pos⟩⟩)
      exact absurd hle (not_le_of_gt h35)
  · rintro ⟨J₃, J₄, _, h⟩; exact ⟨J₃, J₄, h⟩

private theorem exists_tendsto_affine_root
    (a b : Polynomial ℝ) (ρStar : ℝ)
    (ha0 : a.eval 0 ≠ 0) (hroot : a.eval 0 * ρStar + b.eval 0 = 0) :
    ∃ ρFun : ℝ → ℝ, ρFun 0 = ρStar ∧ Tendsto ρFun (𝓝 0) (𝓝 ρStar) ∧
      ∀ᶠ ε in 𝓝 0, a.eval ε * ρFun ε + b.eval ε = 0 := by
  let pt : ℝ × ℝ := ((0 : ℝ), ρStar)
  let f : ℝ × ℝ → ℝ := fun p ↦ a.eval p.1 * p.2 + b.eval p.1
  have hfa := (a.hasStrictDerivAt pt.1).hasStrictFDerivAt.comp pt hasStrictFDerivAt_fst
  have hfb := (b.hasStrictDerivAt pt.1).hasStrictFDerivAt.comp pt hasStrictFDerivAt_fst
  let f' := (a.eval 0 • ContinuousLinearMap.snd ℝ ℝ ℝ +
    ρStar • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (a.derivative.eval 0)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b.derivative.eval 0)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hf : HasStrictFDerivAt f f' pt := (hfa.mul hasStrictFDerivAt_snd).add hfb
  let gInv : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (a.eval 0)⁻¹
  have hinv : (f' ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (g := gInv)
      (by ext; simp [f', gInv, mul_inv_cancel₀ ha0])
      (by ext; simp [f', gInv, mul_inv_cancel₀ ha0])
  let ρFun : ℝ → ℝ := hf.implicitFunctionOfProdDomain hinv
  have hρ0 : ρFun 0 = ρStar :=
    (hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hev : ∀ᶠ ε in 𝓝 0, a.eval ε * ρFun ε + b.eval ε = 0 := by
    filter_upwards [hf.eventually_apply_implicitFunctionOfProdDomain hinv] with ε hε
    change f (ε, ρFun ε) = f pt at hε; simpa [f, pt, hroot] using hε
  exact ⟨ρFun, hρ0, hf.tendsto_implicitFunctionOfProdDomain hinv, hev⟩

private theorem exists_opposite_cs_of_pos_root_on_reactants
    [Fintype M] [DecidableEq M] [Fintype E]
    {Γ : ChemicalNetwork M E} (hnz : ∃ J : ChildSelection Γ, IsNonzeroCS J)
    {r' : E → M → ℝ} (hr : ∀ j m, Γ.IsReactant j m → 0 < r' j m)
    (hP : Γ.behaviorPoly r' = 0) :
    ∃ J₁ J₂ : ChildSelection Γ, behaviorCoeff J₁ * behaviorCoeff J₂ < 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨J₀, hJ0⟩ := hnz
  rcases lt_or_gt_of_ne hJ0 with hneg | hpos
  · have hle : ∀ J : ChildSelection Γ, behaviorCoeff J ≤ 0 := fun J ↦ by
      by_contra hgt; push Not at hgt
      exact absurd (hnot J J₀) (not_le_of_gt (mul_neg_of_pos_of_neg hgt hneg))
    have hsum_neg : 0 < -Γ.behaviorPoly r' := by
      rw [ChemicalNetwork.behaviorPoly_eq_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_pos' (fun J _ ↦ neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (hle J) (behaviorMonomial_pos J hr).le))
        ⟨J₀, Finset.mem_univ J₀,
          neg_pos.mpr (mul_neg_of_neg_of_pos hneg (behaviorMonomial_pos J₀ hr))⟩
    exact hsum_neg.ne' (by rw [hP, neg_zero])
  · have hge : ∀ J : ChildSelection Γ, 0 ≤ behaviorCoeff J := fun J ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (hnot J J₀) (not_le_of_gt (mul_neg_of_neg_of_pos hlt hpos))
    have hsum_pos : 0 < Γ.behaviorPoly r' := by
      rw [ChemicalNetwork.behaviorPoly_eq_sum]
      exact Finset.sum_pos' (fun J _ ↦ mul_nonneg (hge J) (behaviorMonomial_pos J hr).le)
        ⟨J₀, Finset.mem_univ J₀, mul_pos hpos (behaviorMonomial_pos J₀ hr)⟩
    exact hsum_pos.ne' hP

/-- Characterization of networks admitting a positive singular Jacobian (`Theorem \ref{det0}`):
under the standing non-triviality assumption `∃ J, IsNonzeroCS J` ($P \not\equiv 0$),
`P(r') = 0` has a strictly positive root `r' > 0` iff there exist two Child Selections
with opposite-sign behavior coefficients. -/
theorem exists_pos_root_behaviorPoly_iff
    [Fintype M] [DecidableEq M] [Fintype E]
    {Γ : ChemicalNetwork M E} (hnz : ∃ J : ChildSelection Γ, IsNonzeroCS J) :
    (∃ r' : E → M → ℝ, (∀ j m, 0 < r' j m) ∧ Γ.behaviorPoly r' = 0) ↔
      (∃ J₁ J₂ : ChildSelection Γ, behaviorCoeff J₁ * behaviorCoeff J₂ < 0) := by
  classical
  refine ⟨fun ⟨_, hr, hP⟩ ↦
      exists_opposite_cs_of_pos_root_on_reactants hnz (fun j m _ ↦ hr j m) hP,
    fun hex ↦ ?_⟩
  obtain ⟨J₃, J₄, hmin, h34⟩ := exists_opposite_cs_iff_isMinimalDistance.mp hex
  obtain ⟨mStar, hmStar⟩ : ∃ mStar : M, J₃ mStar ≠ J₄ mStar := by
    by_contra h; push Not at h; exact hmin.1 (DFunLike.ext _ _ h)
  let r'₀ : E → M → ℝ := fun _ _ ↦ 1
  let rbar : E → M → ℝ := fun _ _ ↦ 1
  obtain ⟨a, b, ha0, hb0, hab⟩ := behaviorPoly_epsRescale_update hmin hmStar r'₀ rbar
  have ha0_eq : a.eval 0 = behaviorCoeff J₃ := by simpa [r'₀] using ha0
  have hb0_eq : b.eval 0 = behaviorCoeff J₄ := by simpa [r'₀, behaviorMonomial_def] using hb0
  let ρStar : ℝ := -(b.eval 0) / (a.eval 0)
  have ha0_ne : a.eval 0 ≠ 0 := by rw [ha0_eq]; exact hmin.2.1
  have hρStar_pos : 0 < ρStar := by
    dsimp [ρStar]; rw [ha0_eq, hb0_eq]
    rcases mul_neg_iff.mp h34 with ⟨h3p, h4n⟩ | ⟨h3n, h4p⟩
    · exact div_pos (neg_pos.mpr h4n) h3p
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h4p) h3n
  have hroot : a.eval 0 * ρStar + b.eval 0 = 0 := by
    dsimp [ρStar]; rw [mul_div_cancel₀ _ ha0_ne]; ring
  obtain ⟨ρFun, _, htend, hev⟩ := exists_tendsto_affine_root a b ρStar ha0_ne hroot
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp ((htend.eventually (Ioi_mem_nhds hρStar_pos)).and hev)
  obtain ⟨hρ_pos, hP_zero⟩ := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith : dist (δ / 2) 0 < δ)
  exact ⟨epsRescale J₃ J₄ (updateEntry r'₀ (J₃ mStar) mStar (ρFun (δ / 2))) rbar (δ / 2),
    epsRescale_pos J₃ J₄ (updateEntry_pos (fun _ _ ↦ one_pos) _ _ hρ_pos)
      (fun _ _ ↦ one_pos) (half_pos hδ_pos), by rw [hab]; exact hP_zero⟩

/-- Reactant-restricted variant of `exists_pos_root_behaviorPoly_iff`: positivity is required
only on reactant pairs `(j, m)` with `Γ.IsReactant j m`. -/
theorem exists_pos_root_behaviorPoly_iff_on_reactants
    [Fintype M] [DecidableEq M] [Fintype E]
    {Γ : ChemicalNetwork M E} (hnz : ∃ J : ChildSelection Γ, IsNonzeroCS J) :
    (∃ r' : E → M → ℝ,
        (∀ j m, Γ.IsReactant j m → 0 < r' j m) ∧ Γ.behaviorPoly r' = 0) ↔
      (∃ J₁ J₂ : ChildSelection Γ, behaviorCoeff J₁ * behaviorCoeff J₂ < 0) :=
  ⟨fun ⟨_, hr, hP⟩ ↦ exists_opposite_cs_of_pos_root_on_reactants hnz hr hP,
   fun hex ↦ let ⟨r', hr, hP⟩ := (exists_pos_root_behaviorPoly_iff hnz).mpr hex
     ⟨r', fun j m _ ↦ hr j m, hP⟩⟩

end OppositePairsAndDetZero

section SimpleZeroEigenvalueAndSNPairs

variable {M E : Type*}

/-- A square matrix `A` has an algebraically simple eigenvalue zero when `0` is a root of
multiplicity `1` in its characteristic polynomial. -/
@[expose]
def HasSimpleZeroEigenvalue {R M : Type*} [CommRing R] [Fintype M] [DecidableEq M]
    (A : Matrix M M R) : Prop :=
  A.charpoly.rootMultiplicity 0 = 1

theorem hasSimpleZeroEigenvalue_def {R M : Type*} [CommRing R] [Fintype M] [DecidableEq M]
    (A : Matrix M M R) :
    HasSimpleZeroEigenvalue A = (A.charpoly.rootMultiplicity 0 = 1) := rfl

@[simp, grind =] theorem hasSimpleZeroEigenvalue_iff {R M : Type*} [CommRing R] [Fintype M]
    [DecidableEq M] {A : Matrix M M R} :
    HasSimpleZeroEigenvalue A ↔ A.charpoly.rootMultiplicity 0 = 1 := Iff.rfl

theorem hasSimpleZeroEigenvalue_iff_det_eq_zero_and_adjugate_trace_ne_zero
    {R M : Type*} [CommRing R] [Nontrivial R] [Fintype M] [DecidableEq M]
    (A : Matrix M M R) :
    HasSimpleZeroEigenvalue A ↔ A.det = 0 ∧ A.adjugate.trace ≠ 0 :=
  charpoly_rootMultiplicity_zero_eq_one_iff A

/-- Characterization of an algebraically simple zero eigenvalue of the symbolic Jacobian
`G(r')` as `P(r') = 0 ∧ A(r') ≠ 0` (`\eqref{snsyst}`). -/
theorem hasSimpleZeroEigenvalue_iff_det_eq_zero_and_adjTrace_ne_zero
    [Fintype M] [DecidableEq M] [Fintype E]
    {Γ : ChemicalNetwork M E} (r' : E → M → ℝ) :
    HasSimpleZeroEigenvalue (Γ.symbolicJacobian r') ↔
      Γ.behaviorPoly r' = 0 ∧ Γ.adjTracePoly r' ≠ 0 := by
  rw [hasSimpleZeroEigenvalue_iff, charpoly_rootMultiplicity_zero_eq_one_iff,
    ChemicalNetwork.behaviorPoly_def, ChemicalNetwork.adjTracePoly_def]

private lemma continuous_adjTracePoly [Fintype M] [DecidableEq M] [Fintype E]
    (Γ : ChemicalNetwork M E) : Continuous (Γ.adjTracePoly : (E → M → ℝ) → ℝ) := by
  have hfun : (Γ.adjTracePoly : (E → M → ℝ) → ℝ) = fun r' ↦
      ∑ m : M, ∑ J : PartialChildSelection Γ m,
        partialBehaviorCoeff J * ∏ n : {n : M // n ≠ m}, r' (J n) n.1 := by
    ext r'; simp [ChemicalNetwork.adjTracePoly_eq_sum, partialBehaviorMonomial_def]
  rw [hfun]
  exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun J _ ↦
    continuous_const.mul (continuous_finsetProd _ fun n _ ↦
      (continuous_apply n.1).comp (continuous_apply (J n)))

private lemma adjugate_diag_epsRescale_zero_ne_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} (J₁ J₂ : ChildSelection Γ) {mTilde : M}
    (Jp : PartialChildSelection Γ mTilde) (hbeta : partialBehaviorCoeff Jp ≠ 0)
    (hchoice : ∀ n : {n : M // n ≠ mTilde}, Jp n = J₁ n.1 ∨ Jp n = J₂ n.1) :
    ∃ (x₀ : E → M → ℝ), (∀ j m, 0 < x₀ j m) ∧
      (∀ (r' rbar : E → M → ℝ), (∀ m ≠ mTilde, ∀ j, r' j m = x₀ j m) →
        (Γ.symbolicJacobian (epsRescale J₁ J₂ r' rbar 0)).adjugate mTilde mTilde =
          (Γ.symbolicJacobian (epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0)).adjugate mTilde mTilde) ∧
      (Γ.symbolicJacobian (epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0)).adjugate mTilde mTilde ≠ 0 := by
  classical
  let B : ℝ := ∑ J ∈ Finset.univ.erase Jp, |partialBehaviorCoeff J|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := min 1 (|partialBehaviorCoeff Jp| / (2 * (B + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (abs_pos.mpr hbeta) (by linarith))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  let x₀ : E → M → ℝ := fun j m ↦
    if hm : m = mTilde then 1 else if j = Jp ⟨m, hm⟩ then 1 else δ
  have hx₀_pos : ∀ j m, 0 < x₀ j m := fun j m ↦ by
    dsimp [x₀]; split_ifs <;> [exact one_pos; exact one_pos; exact hδ_pos]
  have hx₀_le_one : ∀ j m, x₀ j m ≤ 1 := fun j m ↦ by
    dsimp [x₀]; split_ifs <;> [exact le_rfl; exact le_rfl; exact hδ_le_one]
  refine ⟨x₀, hx₀_pos, fun r' rbar hr_eq ↦ ?_, ?_⟩
  · rw [Γ.adjugate_diag_symbolicJacobian_eq_sum, Γ.adjugate_diag_symbolicJacobian_eq_sum]
    refine Finset.sum_congr rfl fun J _ ↦ congrArg _ ?_
    rw [partialBehaviorMonomial_def, partialBehaviorMonomial_def]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    by_cases hc : J n = J₁ n.1 ∨ J n = J₂ n.1 <;> simp [epsRescale_apply, hc, hr_eq n.1 n.2]
  · rw [Γ.adjugate_diag_symbolicJacobian_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Jp)]
    have hJp_val : partialBehaviorMonomial Jp (epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0) = 1 := by
      rw [partialBehaviorMonomial_def]
      refine Finset.prod_eq_one fun n _ ↦ ?_
      rw [epsRescale_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (hchoice n) h)]
      dsimp [x₀]; simp [n.2]
    have hrest_le :
        |∑ J ∈ Finset.univ.erase Jp,
          partialBehaviorCoeff J *
            partialBehaviorMonomial J (epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0)| ≤ δ * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun J hJ ↦ ?_
      obtain ⟨n₁, hn1⟩ : ∃ n₁ : {n : M // n ≠ mTilde}, J n₁ ≠ Jp n₁ := by
        by_contra h; push Not at h; exact Finset.ne_of_mem_erase hJ (DFunLike.ext _ _ h)
      have hfac0 : ∀ n : {n : M // n ≠ mTilde},
          0 ≤ epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0 (J n) n.1 := fun n ↦ by
        rw [epsRescale_apply]; split_ifs <;> [exact (hx₀_pos _ _).le; norm_num]
      have hfac1 : ∀ n : {n : M // n ≠ mTilde},
          epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0 (J n) n.1 ≤ 1 := fun n ↦ by
        rw [epsRescale_apply]; split_ifs <;> [exact hx₀_le_one _ _; norm_num]
      have hn1_le : epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0 (J n₁) n₁.1 ≤ δ := by
        rw [epsRescale_apply]; split_ifs
        · dsimp [x₀]; simp [n₁.2, hn1]
        · simp [hδ_pos.le]
      have hmon_abs : |partialBehaviorMonomial J (epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0)| ≤ δ := by
        rw [partialBehaviorMonomial_def, abs_of_nonneg (Finset.prod_nonneg fun n _ ↦ hfac0 n),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n₁)]
        calc epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0 (J n₁) n₁.1 *
              ∏ n ∈ Finset.univ.erase n₁, epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0 (J n) n.1
          _ ≤ δ * 1 := mul_le_mul hn1_le (Finset.prod_le_one₀ (fun n _ ↦ hfac0 n)
              (fun n _ ↦ hfac1 n)) (Finset.prod_nonneg fun n _ ↦ hfac0 n) hδ_pos.le
          _ = δ := mul_one δ
      rw [abs_mul, mul_comm δ]; exact mul_le_mul_of_nonneg_left hmon_abs (abs_nonneg _)
    have hδB_lt : δ * B < |partialBehaviorCoeff Jp| := by
      have h1 : δ * B ≤ (|partialBehaviorCoeff Jp| / (2 * (B + 1))) * B :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hB_nonneg
      have h2 : (|partialBehaviorCoeff Jp| / (2 * (B + 1))) * B < |partialBehaviorCoeff Jp| := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith [abs_pos.mpr hbeta]
      exact h1.trans_lt h2
    rw [hJp_val, mul_one]; intro heq
    have hneg_eq : partialBehaviorCoeff Jp = -(∑ J ∈ Finset.univ.erase Jp,
        partialBehaviorCoeff J *
          partialBehaviorMonomial J (epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0)) := by linarith
    exact absurd (hneg_eq ▸ (abs_neg _).trans_le hrest_le) (not_le_of_gt hδB_lt)

/-- Limit $\varepsilon = 0$ simple-zero root construction for an SN-pair `(J₁, J₂)`: constructs a
strictly positive vector `r'₀ > 0` satisfying the balance equation
$\alpha_{\mathbf{J}_1} \mathbf{r}'_0[\mathbf{J}_1] + \alpha_{\mathbf{J}_2}
\mathbf{r}'_0[\mathbf{J}_2] = 0$ and making `Γ.symbolicJacobian (epsRescale J₁ J₂ r'₀ rbar 0)`
have an algebraically simple zero eigenvalue (`P = 0 ∧ A ≠ 0`) for every `rbar`. -/
theorem exists_eps_zero_simple_root [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ} (hSN : IsSNPair J₁ J₂) :
    ∃ r'₀ : E → M → ℝ, (∀ j m, 0 < r'₀ j m) ∧
      behaviorCoeff J₁ * behaviorMonomial J₁ r'₀ +
        behaviorCoeff J₂ * behaviorMonomial J₂ r'₀ = 0 ∧
      ∀ rbar : E → M → ℝ,
        Γ.behaviorPoly (epsRescale J₁ J₂ r'₀ rbar 0) = 0 ∧
        Γ.adjTracePoly (epsRescale J₁ J₂ r'₀ rbar 0) ≠ 0 ∧
        HasSimpleZeroEigenvalue (Γ.symbolicJacobian (epsRescale J₁ J₂ r'₀ rbar 0)) := by
  classical
  rcases hSN with ⟨hmin, h12, mTilde, Jp, hmT_ne, hbeta, hchoice⟩
  obtain ⟨x₀, hx₀_pos, hC₀_eq, hC₀_ne⟩ :=
    adjugate_diag_epsRescale_zero_ne_zero J₁ J₂ Jp hbeta hchoice
  let P₁ : ℝ := ∏ m ∈ Finset.univ.erase mTilde, x₀ (J₁ m) m
  let P₂ : ℝ := ∏ m ∈ Finset.univ.erase mTilde, x₀ (J₂ m) m
  have hP1_pos : 0 < P₁ := Finset.prod_pos fun m _ ↦ hx₀_pos _ _
  have hP2_pos : 0 < P₂ := Finset.prod_pos fun m _ ↦ hx₀_pos _ _
  let c : ℝ := -(behaviorCoeff J₂ * P₂) / (behaviorCoeff J₁ * P₁)
  have hc_pos : 0 < c := by
    dsimp [c]; rcases mul_neg_iff.mp h12 with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
    · exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos h2n hP2_pos)) (mul_pos h1p hP1_pos)
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos h2p hP2_pos))
        (mul_neg_of_neg_of_pos h1n hP1_pos)
  let r'y : ℝ → E → M → ℝ :=
    fun y ↦ updateEntry (updateEntry x₀ (J₂ mTilde) mTilde y) (J₁ mTilde) mTilde (c * y)
  have hr'y_off : ∀ (y : ℝ) {m : M}, m ≠ mTilde → ∀ j, r'y y j m = x₀ j m := fun y m hm j ↦ by
    change updateEntry (updateEntry x₀ (J₂ mTilde) mTilde y) (J₁ mTilde) mTilde (c * y) j m =
      x₀ j m
    rw [updateEntry_of_ne _ _ _ _ (Or.inr hm), updateEntry_of_ne _ _ _ _ (Or.inr hm)]
  have hr'y_bal : ∀ y : ℝ,
      behaviorCoeff J₁ * behaviorMonomial J₁ (r'y y) +
        behaviorCoeff J₂ * behaviorMonomial J₂ (r'y y) = 0 := fun y ↦ by
    have hm1 : behaviorMonomial J₁ (r'y y) = (c * y) * P₁ := by
      rw [behaviorMonomial_updateEntry_of_eq rfl]
      exact congrArg ((c * y) * ·) (Finset.prod_congr rfl fun m hm_er ↦
        updateEntry_of_ne _ _ _ _ (Or.inr (Finset.ne_of_mem_erase hm_er)))
    have hm2 : behaviorMonomial J₂ (r'y y) = y * P₂ := by
      rw [behaviorMonomial_updateEntry_of_ne hmT_ne.symm, behaviorMonomial_updateEntry_of_eq rfl]
    rw [hm1, hm2]
    calc behaviorCoeff J₁ * (c * y * P₁) + behaviorCoeff J₂ * (y * P₂)
      _ = (behaviorCoeff J₁ * P₁ * c + behaviorCoeff J₂ * P₂) * y := by ring
      _ = 0 := by dsimp [c]; rw [mul_div_cancel₀ _ (mul_ne_zero hmin.2.1 hP1_pos.ne')]; ring
  let C₀ := (Γ.symbolicJacobian (epsRescale J₁ J₂ x₀ (fun _ _ ↦ 0) 0)).adjugate mTilde mTilde
  let C₁ : ℝ := ∑ m ∈ Finset.univ.erase mTilde,
    (Γ.symbolicJacobian (epsRescale J₁ J₂ (r'y 1) (fun _ _ ↦ 0) 0)).adjugate m m
  have hC1_eq : ∀ (y : ℝ) (rbar : E → M → ℝ),
      (∑ m ∈ Finset.univ.erase mTilde,
        (Γ.symbolicJacobian (epsRescale J₁ J₂ (r'y y) rbar 0)).adjugate m m) = y * C₁ := by
    intro y rbar; simp only [C₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Γ.adjugate_diag_symbolicJacobian_eq_sum, Γ.adjugate_diag_symbolicJacobian_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    let n₀ : {n : M // n ≠ m} := ⟨mTilde, (Finset.ne_of_mem_erase hm).symm⟩
    have hsplit : ∀ (z : ℝ) (rb : E → M → ℝ),
        partialBehaviorMonomial J (epsRescale J₁ J₂ (r'y z) rb 0) =
          epsRescale J₁ J₂ (r'y z) rb 0 (J n₀) mTilde *
            ∏ n ∈ Finset.univ.erase n₀, epsRescale J₁ J₂ (r'y z) rb 0 (J n) n.1 := fun z rb ↦ by
      rw [partialBehaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n₀)]
    have hrest : (∏ n ∈ Finset.univ.erase n₀, epsRescale J₁ J₂ (r'y y) rbar 0 (J n) n.1) =
        ∏ n ∈ Finset.univ.erase n₀, epsRescale J₁ J₂ (r'y 1) (fun _ _ ↦ 0) 0 (J n) n.1 :=
      Finset.prod_congr rfl fun n hn ↦ by
        have hn_ne : n.1 ≠ mTilde := fun h ↦ Finset.ne_of_mem_erase hn (Subtype.ext h)
        by_cases hc : J n = J₁ n.1 ∨ J n = J₂ n.1 <;>
          simp [epsRescale_apply, hc, hr'y_off y hn_ne, hr'y_off 1 hn_ne]
    have hlead : epsRescale J₁ J₂ (r'y y) rbar 0 (J n₀) mTilde =
        y * epsRescale J₁ J₂ (r'y 1) (fun _ _ ↦ 0) 0 (J n₀) mTilde := by
      by_cases h1 : J n₀ = J₁ mTilde
      · simp [epsRescale_apply, h1, r'y]; ring
      · by_cases h2 : J n₀ = J₂ mTilde
        · simp [epsRescale_apply, h2, r'y, hmT_ne.symm]
        · simp [epsRescale_apply, h1, h2]
    rw [hsplit y rbar, hsplit 1 (fun _ _ ↦ 0), hrest, hlead]; ring
  have htrace_eq : ∀ (y : ℝ) (rbar : E → M → ℝ),
      Γ.adjTracePoly (epsRescale J₁ J₂ (r'y y) rbar 0) = C₀ + y * C₁ := fun y rbar ↦ by
    rw [ChemicalNetwork.adjTracePoly_def, Matrix.trace,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mTilde)]
    simp only [Matrix.diag_apply]
    rw [hC₀_eq (r'y y) rbar (fun m hm ↦ hr'y_off y hm), hC1_eq y rbar]
  obtain ⟨y, hy_pos, hy_ne⟩ : ∃ y : ℝ, 0 < y ∧ C₀ + y * C₁ ≠ 0 := by
    by_cases h1 : C₀ + 1 * C₁ ≠ 0
    · exact ⟨1, one_pos, h1⟩
    · exact ⟨2, two_pos, fun h2 ↦
        hC₀_ne (by have h1' : C₀ + 1 * C₁ = 0 := not_not.mp h1; linarith)⟩
  refine ⟨r'y y, updateEntry_pos (updateEntry_pos hx₀_pos _ _ hy_pos) _ _ (mul_pos hc_pos hy_pos),
    hr'y_bal y, fun rbar ↦ ?_⟩
  have hP0 : Γ.behaviorPoly (epsRescale J₁ J₂ (r'y y) rbar 0) = 0 := by
    rw [behaviorPoly_epsRescale_zero hmin]; exact hr'y_bal y
  have hA0 : Γ.adjTracePoly (epsRescale J₁ J₂ (r'y y) rbar 0) ≠ 0 := by
    rw [htrace_eq y rbar]; exact hy_ne
  exact ⟨hP0, hA0,
    (hasSimpleZeroEigenvalue_iff_det_eq_zero_and_adjTrace_ne_zero _).mpr ⟨hP0, hA0⟩⟩

/-- Perturbs an $\varepsilon = 0$ simple-zero root `r'₀` along any differing species `mStar`
(`J₁ mStar ≠ J₂ mStar`) into a continuous family `r'Fun ε → epsRescale J₁ J₂ r'₀ rbar 0`
satisfying `P = 0`, `A ≠ 0`, and `HasSimpleZeroEigenvalue` for all small `ε`, and strictly
positive for all small `ε > 0`. -/
theorem exists_tendsto_simple_root_of_eps_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hmin : IsMinimalDistance J₁ J₂) {mStar : M} (hmStar : J₁ mStar ≠ J₂ mStar)
    {r'₀ rbar : E → M → ℝ}
    (hr'₀ : ∀ j m, 0 < r'₀ j m) (hrbar : ∀ j m, 0 < rbar j m)
    (hbal : behaviorCoeff J₁ * behaviorMonomial J₁ r'₀ +
      behaviorCoeff J₂ * behaviorMonomial J₂ r'₀ = 0)
    (hA : Γ.adjTracePoly (epsRescale J₁ J₂ r'₀ rbar 0) ≠ 0) :
    ∃ r'Fun : ℝ → E → M → ℝ,
      r'Fun 0 = epsRescale J₁ J₂ r'₀ rbar 0 ∧
      Tendsto r'Fun (𝓝 0) (𝓝 (epsRescale J₁ J₂ r'₀ rbar 0)) ∧
      ∀ᶠ ε in 𝓝 0,
        (0 < ε → ∀ j m, 0 < r'Fun ε j m) ∧
        Γ.behaviorPoly (r'Fun ε) = 0 ∧
        Γ.adjTracePoly (r'Fun ε) ≠ 0 ∧
        HasSimpleZeroEigenvalue (Γ.symbolicJacobian (r'Fun ε)) := by
  obtain ⟨a, b, ha0, hb0, hab⟩ := behaviorPoly_epsRescale_update hmin hmStar r'₀ rbar
  let P₁ : ℝ := ∏ m ∈ Finset.univ.erase mStar, r'₀ (J₁ m) m
  have ha0_ne : a.eval 0 ≠ 0 := by
    rw [ha0]; exact mul_ne_zero hmin.2.1 (Finset.prod_pos fun m _ ↦ hr'₀ _ _).ne'
  let ρStar : ℝ := r'₀ (J₁ mStar) mStar
  have hroot : a.eval 0 * ρStar + b.eval 0 = 0 := by
    rw [ha0, hb0]
    have hm1 : behaviorMonomial J₁ r'₀ = ρStar * P₁ := by
      rw [behaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar)]
    calc behaviorCoeff J₁ * P₁ * ρStar + behaviorCoeff J₂ * behaviorMonomial J₂ r'₀
      _ = behaviorCoeff J₁ * behaviorMonomial J₁ r'₀ +
            behaviorCoeff J₂ * behaviorMonomial J₂ r'₀ := by rw [hm1]; ring
      _ = 0 := hbal
  obtain ⟨ρFun, hρ0, htend_ρ, hev_ρ⟩ := exists_tendsto_affine_root a b ρStar ha0_ne hroot
  let r'Fun : ℝ → E → M → ℝ :=
    fun ε ↦ epsRescale J₁ J₂ (updateEntry r'₀ (J₁ mStar) mStar (ρFun ε)) rbar ε
  have htend_r' : Tendsto r'Fun (𝓝 0) (𝓝 (epsRescale J₁ J₂ r'₀ rbar 0)) := by
    rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro m
    by_cases hj : j = J₁ mStar ∧ m = mStar
    · have hfun : (fun ε ↦ r'Fun ε j m) = ρFun := by ext ε; simp [r'Fun, hj.1, hj.2]
      rw [hfun, hj.1, hj.2]; simpa [epsRescale_apply, ρStar] using htend_ρ
    · by_cases hJ : j = J₁ m ∨ j = J₂ m
      · have hconst : (fun ε ↦ r'Fun ε j m) = fun _ ↦ epsRescale J₁ J₂ r'₀ rbar 0 j m := by
          ext ε; simp only [r'Fun, epsRescale_apply, ite_eq_left_iff.mpr fun h ↦ absurd hJ h]
          exact updateEntry_of_ne r'₀ (J₁ mStar) mStar (ρFun ε) (not_and_or.mp hj)
        rw [hconst]; exact tendsto_const_nhds
      · have hlin : (fun ε ↦ r'Fun ε j m) = fun ε ↦ ε * rbar j m := by
          ext ε; simp [r'Fun, epsRescale_apply, hJ]
        rw [hlin, show epsRescale J₁ J₂ r'₀ rbar 0 j m = 0 * rbar j m by simp [hJ]]
        exact tendsto_id.mul_const (rbar j m)
  refine ⟨r'Fun, by dsimp [r'Fun]; rw [hρ0, updateEntry_self_eq], htend_r', ?_⟩
  filter_upwards [htend_ρ.eventually (Ioi_mem_nhds (hr'₀ (J₁ mStar) mStar)), hev_ρ,
    ((continuous_adjTracePoly Γ).continuousAt.tendsto.comp htend_r').eventually_ne hA] with
    ε hρ_pos hP_eq hA_ne
  have hP0 : Γ.behaviorPoly (r'Fun ε) = 0 := by dsimp [r'Fun]; rw [hab]; exact hP_eq
  exact ⟨fun hε ↦ epsRescale_pos J₁ J₂ (updateEntry_pos hr'₀ _ _ hρ_pos) hrbar hε,
    hP0, hA_ne, (hasSimpleZeroEigenvalue_iff_det_eq_zero_and_adjTrace_ne_zero _).mpr ⟨hP0, hA_ne⟩⟩

/-- Main simple-zero existence lemma (`Lemma \ref{simple0}`): if the network possesses an SN-pair
of Child Selections `(J₁, J₂)`, then there exists a positive rate-derivative vector `r' > 0`
satisfying `P(r') = 0` and `A(r') ≠ 0`, so `G(r')` has an algebraically simple eigenvalue `0`. -/
theorem exists_pos_root_snsyst_of_isSNPair
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ} (hSN : IsSNPair J₁ J₂) :
    ∃ r' : E → M → ℝ, (∀ j m, 0 < r' j m) ∧
      Γ.behaviorPoly r' = 0 ∧ Γ.adjTracePoly r' ≠ 0 ∧
      HasSimpleZeroEigenvalue (Γ.symbolicJacobian r') := by
  obtain ⟨r'₀, hr'₀, hbal, hrbar⟩ := exists_eps_zero_simple_root hSN
  obtain ⟨mTilde, _, hmT_ne, _, _⟩ := hSN.2.2
  let rbar : E → M → ℝ := fun _ _ ↦ 1
  obtain ⟨r'Fun, _, _, hev⟩ := exists_tendsto_simple_root_of_eps_zero hSN.1 hmT_ne
    hr'₀ (fun _ _ ↦ one_pos) hbal (hrbar rbar).2.1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨hpos, hP0, hA0, hsimple⟩ := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith : dist (δ / 2) 0 < δ)
  exact ⟨r'Fun (δ / 2), hpos (half_pos hδ_pos), hP0, hA0, hsimple⟩

end SimpleZeroEigenvalueAndSNPairs

end Papers.arxiv_2209_14705
