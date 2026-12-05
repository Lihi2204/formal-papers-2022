module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.Example2NLS

/-!
# Example 2: Cross-Axes Initial Value Problem for the Discrete NLS System

This module formalizes the cross-axes initial value problem from Section 2.4.2 and Figure 2 of
Louis Brady and Pavlos Xenitidis, *"Systems of difference equations, symmetries and integrability
conditions"* (`arXiv:2209.00524v1`), under standard Lean axioms.

## Main declarations

- `nls_crossAxes_ivp_unique`: uniqueness of regular solutions of
  `nlsQuad α β` ($\alpha \neq \beta$) determined by the cross-axes initial values
  $\{u(\pm i, 0), v(\pm i, 0), v(0, i), u(0, -i) : i \in \mathbb{Z}_{\ge 0}\}$.
- `IsCrossAxesAdmissible`, `nlsCrossAxesBuild`, `nls_crossAxes_ivp_exists`: explicit row-by-row
  upward and downward sweep extending admissible cross-axis initial data to a global regular
  solution of `nlsQuad α β` on $\mathbb{Z}^2$.
- `nlsSampleSol_crossAxes_admissible`, `nlsSampleSol_eq_crossAxesBuild`: non-degenerate
  admissibility and reconstruction witnesses on the plane-wave solution `nlsSampleSol α β`.

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`):
  - Section 2.4.2 (Second example, cross-axes initial value problem and Figure 2 ,
    lines 283–337).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_00524

section CrossAxesUniqueness

private lemma nls_quad_unique_up_right {α β : ℝ} (hαβ : α ≠ β)
    {u₁ u₂ : ℤ × ℤ → Fin 2 → ℝ} {j m : ℤ}
    (h1 : quadSlice u₁ j m ∈ nlsRegDomain) (h2 : quadSlice u₂ j m ∈ nlsRegDomain)
    (hq1 : nlsQuad α β (quadSlice u₁ j m) = 0) (hq2 : nlsQuad α β (quadSlice u₂ j m) = 0)
    (hu00 : u₁ (j, m) 0 = u₂ (j, m) 0)
    (hu10 : u₁ (j + 1, m) 0 = u₂ (j + 1, m) 0)
    (hv10 : u₁ (j + 1, m) 1 = u₂ (j + 1, m) 1)
    (hv01 : u₁ (j, m + 1) 1 = u₂ (j, m + 1) 1) :
    u₁ (j, m + 1) 0 = u₂ (j, m + 1) 0 ∧ u₁ (j + 1, m + 1) 1 = u₂ (j + 1, m + 1) 1 := by
  let U₁' : QuadJet 2 :=
    Function.update
      (Function.update (quadSlice u₁ j m) (0, 0) ![u₁ (j, m) 0, u₂ (j, m) 1])
      (1, 1) ![u₂ (j + 1, m + 1) 0, u₁ (j + 1, m + 1) 1]
  have hU₁' : U₁' ∈ nlsRegDomain := by
    simpa [U₁', mem_nlsRegDomain_iff] using h1
  have hqU₁' : nlsQuad α β U₁' = 0 := by
    ext i; fin_cases i
    · have e := congrFun hq1 0
      simpa [U₁', nlsQuad_zero] using e
    · have e := congrFun hq1 1
      simpa [U₁', nlsQuad_one] using e
  have hag : ∀ v ∉ nlsElim34, U₁' v.1 v.2 = quadSlice u₂ j m v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    dsimp only [U₁']
    fin_cases p <;> fin_cases q <;> fin_cases b
    · simpa [quadSlice_apply] using hu00
    · simp [quadSlice_apply]
    · exact False.elim (hv (by decide))
    · simpa [quadSlice_apply] using hv01
    · simpa [quadSlice_apply] using hu10
    · simpa [quadSlice_apply] using hv10
    · simp [quadSlice_apply]
    · exact False.elim (hv (by decide))
  have heq := (nlsQuad_eliminable_u01_v11 hαβ).2.2.1 U₁' hU₁' (quadSlice u₂ j m) h2 hqU₁' hq2 hag
  refine ⟨?_, ?_⟩
  · have := congrFun (congrFun heq (0, 1)) 0
    simpa [U₁'] using this
  · have := congrFun (congrFun heq (1, 1)) 1
    simpa [U₁'] using this

private lemma nls_quad_unique_up_left {α β : ℝ} (hαβ : α ≠ β)
    {u₁ u₂ : ℤ × ℤ → Fin 2 → ℝ} {i m : ℤ}
    (h1 : quadSlice u₁ i m ∈ nlsRegDomain) (h2 : quadSlice u₂ i m ∈ nlsRegDomain)
    (hq1 : nlsQuad α β (quadSlice u₁ i m) = 0) (hq2 : nlsQuad α β (quadSlice u₂ i m) = 0)
    (hu00 : u₁ (i, m) 0 = u₂ (i, m) 0)
    (hu10 : u₁ (i + 1, m) 0 = u₂ (i + 1, m) 0)
    (hv10 : u₁ (i + 1, m) 1 = u₂ (i + 1, m) 1)
    (hv11 : u₁ (i + 1, m + 1) 1 = u₂ (i + 1, m + 1) 1) :
    u₁ (i, m + 1) = u₂ (i, m + 1) := by
  let U₁' : QuadJet 2 :=
    Function.update
      (Function.update (quadSlice u₁ i m) (0, 0) ![u₁ (i, m) 0, u₂ (i, m) 1])
      (1, 1) ![u₂ (i + 1, m + 1) 0, u₁ (i + 1, m + 1) 1]
  have hU₁' : U₁' ∈ nlsRegDomain := by
    simpa [U₁', mem_nlsRegDomain_iff] using h1
  have hqU₁' : nlsQuad α β U₁' = 0 := by
    ext k; fin_cases k
    · have e := congrFun hq1 0
      simpa [U₁', nlsQuad_zero] using e
    · have e := congrFun hq1 1
      simpa [U₁', nlsQuad_one] using e
  have hag : ∀ v ∉ nlsElim41a, U₁' v.1 v.2 = quadSlice u₂ i m v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    dsimp only [U₁']
    fin_cases p <;> fin_cases q <;> fin_cases b
    · simpa [quadSlice_apply] using hu00
    · simp [quadSlice_apply]
    · exact False.elim (hv (by decide))
    · exact False.elim (hv (by decide))
    · simpa [quadSlice_apply] using hu10
    · simpa [quadSlice_apply] using hv10
    · simp [quadSlice_apply]
    · simpa [quadSlice_apply] using hv11
  have heq :=
    (nlsQuad_eliminable_u01_v01 hαβ (Or.inl rfl)).2.2.1 U₁' hU₁' (quadSlice u₂ i m) h2 hqU₁' hq2 hag
  ext b; fin_cases b
  · have := congrFun (congrFun heq (0, 1)) 0
    simpa [U₁'] using this
  · have := congrFun (congrFun heq (0, 1)) 1
    simpa [U₁'] using this

private lemma nls_quad_unique_down_right {α β : ℝ} (hαβ : α ≠ β)
    {u₁ u₂ : ℤ × ℤ → Fin 2 → ℝ} {k m' : ℤ}
    (h1 : quadSlice u₁ k m' ∈ nlsRegDomain) (h2 : quadSlice u₂ k m' ∈ nlsRegDomain)
    (hq1 : nlsQuad α β (quadSlice u₁ k m') = 0) (hq2 : nlsQuad α β (quadSlice u₂ k m') = 0)
    (hu00 : u₁ (k, m') 0 = u₂ (k, m') 0)
    (hu01 : u₁ (k, m' + 1) 0 = u₂ (k, m' + 1) 0)
    (hv01 : u₁ (k, m' + 1) 1 = u₂ (k, m' + 1) 1)
    (hv11 : u₁ (k + 1, m' + 1) 1 = u₂ (k + 1, m' + 1) 1) :
    u₁ (k + 1, m') = u₂ (k + 1, m') := by
  let U₁' : QuadJet 2 :=
    Function.update
      (Function.update (quadSlice u₁ k m') (0, 0) ![u₁ (k, m') 0, u₂ (k, m') 1])
      (1, 1) ![u₂ (k + 1, m' + 1) 0, u₁ (k + 1, m' + 1) 1]
  have hU₁' : U₁' ∈ nlsRegDomain := by
    simpa [U₁', mem_nlsRegDomain_iff] using h1
  have hqU₁' : nlsQuad α β U₁' = 0 := by
    ext i; fin_cases i
    · have e := congrFun hq1 0
      simpa [U₁', nlsQuad_zero] using e
    · have e := congrFun hq1 1
      simpa [U₁', nlsQuad_one] using e
  have hag : ∀ v ∉ nlsElim12b, U₁' v.1 v.2 = quadSlice u₂ k m' v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    dsimp only [U₁']
    fin_cases p <;> fin_cases q <;> fin_cases b
    · simpa [quadSlice_apply] using hu00
    · simp [quadSlice_apply]
    · simpa [quadSlice_apply] using hu01
    · simpa [quadSlice_apply] using hv01
    · exact False.elim (hv (by decide))
    · exact False.elim (hv (by decide))
    · simp [quadSlice_apply]
    · simpa [quadSlice_apply] using hv11
  have heq := (nlsQuad_eliminable_u10_v10 hαβ (Or.inl rfl)).2.2.1
    U₁' hU₁' (quadSlice u₂ k m') h2 hqU₁' hq2 hag
  ext b; fin_cases b
  · have := congrFun (congrFun heq (1, 0)) 0
    simpa [U₁'] using this
  · have := congrFun (congrFun heq (1, 0)) 1
    simpa [U₁'] using this

private lemma nls_quad_unique_down_left {α β : ℝ} (hαβ : α ≠ β)
    {u₁ u₂ : ℤ × ℤ → Fin 2 → ℝ} {i m' : ℤ}
    (h1 : quadSlice u₁ i m' ∈ nlsRegDomain) (h2 : quadSlice u₂ i m' ∈ nlsRegDomain)
    (hq1 : nlsQuad α β (quadSlice u₁ i m') = 0) (hq2 : nlsQuad α β (quadSlice u₂ i m') = 0)
    (hu10 : u₁ (i + 1, m') 0 = u₂ (i + 1, m') 0)
    (hu01 : u₁ (i, m' + 1) 0 = u₂ (i, m' + 1) 0)
    (hv01 : u₁ (i, m' + 1) 1 = u₂ (i, m' + 1) 1)
    (hv11 : u₁ (i + 1, m' + 1) 1 = u₂ (i + 1, m' + 1) 1) :
    u₁ (i, m') 0 = u₂ (i, m') 0 ∧ u₁ (i + 1, m') 1 = u₂ (i + 1, m') 1 := by
  let U₁' : QuadJet 2 :=
    Function.update
      (Function.update (quadSlice u₁ i m') (0, 0) ![u₁ (i, m') 0, u₂ (i, m') 1])
      (1, 1) ![u₂ (i + 1, m' + 1) 0, u₁ (i + 1, m' + 1) 1]
  have hU₁' : U₁' ∈ nlsRegDomain := by
    simpa [U₁', mem_nlsRegDomain_iff] using h1
  have hqU₁' : nlsQuad α β U₁' = 0 := by
    ext k; fin_cases k
    · have e := congrFun hq1 0
      simpa [U₁', nlsQuad_zero] using e
    · have e := congrFun hq1 1
      simpa [U₁', nlsQuad_one] using e
  have hag : ∀ v ∉ nlsElim12a, U₁' v.1 v.2 = quadSlice u₂ i m' v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    dsimp only [U₁']
    fin_cases p <;> fin_cases q <;> fin_cases b
    · exact False.elim (hv (by decide))
    · simp [quadSlice_apply]
    · simpa [quadSlice_apply] using hu01
    · simpa [quadSlice_apply] using hv01
    · simpa [quadSlice_apply] using hu10
    · exact False.elim (hv (by decide))
    · simp [quadSlice_apply]
    · simpa [quadSlice_apply] using hv11
  have heq := (nlsQuad_eliminable_u00_v10 hαβ).2.2.1 U₁' hU₁' (quadSlice u₂ i m') h2 hqU₁' hq2 hag
  refine ⟨?_, ?_⟩
  · have := congrFun (congrFun heq (0, 0)) 0
    simpa [U₁'] using this
  · have := congrFun (congrFun heq (1, 0)) 1
    simpa [U₁'] using this

private lemma nls_row_unique_up {α β : ℝ} (hαβ : α ≠ β)
    {u₁ u₂ : ℤ × ℤ → Fin 2 → ℝ}
    (hD₁ : ∀ n m : ℤ, quadSlice u₁ n m ∈ nlsRegDomain)
    (hD₂ : ∀ n m : ℤ, quadSlice u₂ n m ∈ nlsRegDomain)
    (hu₁ : IsQuadSolution (nlsQuad α β) u₁)
    (hu₂ : IsQuadSolution (nlsQuad α β) u₂)
    {m : ℤ} (hrow : ∀ n : ℤ, u₁ (n, m) = u₂ (n, m))
    (hv0 : u₁ (0, m + 1) 1 = u₂ (0, m + 1) 1) :
    ∀ n : ℤ, u₁ (n, m + 1) = u₂ (n, m + 1) := by
  have hright : ∀ j : ℕ,
      u₁ ((j : ℤ), m + 1) 0 = u₂ ((j : ℤ), m + 1) 0 ∧
      u₁ ((j : ℤ) + 1, m + 1) 1 = u₂ ((j : ℤ) + 1, m + 1) 1 := by
    intro j
    induction j with
    | zero =>
      simpa using nls_quad_unique_up_right hαβ (hD₁ 0 m) (hD₂ 0 m) (hu₁ 0 m) (hu₂ 0 m)
        (congrFun (hrow 0) 0) (congrFun (hrow 1) 0) (congrFun (hrow 1) 1) hv0
    | succ j ih =>
      have hstep := nls_quad_unique_up_right hαβ
        (hD₁ (j + 1) m) (hD₂ (j + 1) m) (hu₁ (j + 1) m) (hu₂ (j + 1) m)
        (congrFun (hrow (j + 1)) 0) (congrFun (hrow (j + 1 + 1)) 0)
        (congrFun (hrow (j + 1 + 1)) 1) ih.2
      simpa [Nat.cast_succ, add_assoc] using hstep
  have hleft : ∀ j : ℕ,
      u₁ (-((j + 1 : ℕ) : ℤ), m + 1) = u₂ (-((j + 1 : ℕ) : ℤ), m + 1) := by
    intro j
    induction j with
    | zero =>
      have hstep := nls_quad_unique_up_left hαβ (hD₁ (-1) m) (hD₂ (-1) m)
        (hu₁ (-1) m) (hu₂ (-1) m)
        (congrFun (hrow (-1)) 0) (by simpa using congrFun (hrow 0) 0)
        (by simpa using congrFun (hrow 0) 1) (by simpa using hv0)
      simpa using hstep
    | succ j ih =>
      set i : ℤ := -((j + 2 : ℕ) : ℤ)
      have hi1 : i + 1 = -((j + 1 : ℕ) : ℤ) := by
        simp only [i, Nat.cast_add, Nat.cast_ofNat]; ring
      have hstep := nls_quad_unique_up_left hαβ (hD₁ i m) (hD₂ i m) (hu₁ i m) (hu₂ i m)
        (congrFun (hrow i) 0) (congrFun (hrow (i + 1)) 0) (congrFun (hrow (i + 1)) 1)
        (by rw [hi1]; exact congrFun ih 1)
      simpa [i] using hstep
  intro n
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    cases n with
    | zero =>
      ext b; fin_cases b
      · simpa using (hright 0).1
      · simpa using hv0
    | succ k =>
      ext b; fin_cases b
      · simpa using (hright (k + 1)).1
      · simpa [Nat.cast_succ] using (hright k).2
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := by
      refine ⟨(-n - 1).toNat, ?_⟩
      omega
    exact hleft k

private lemma nls_row_unique_down {α β : ℝ} (hαβ : α ≠ β)
    {u₁ u₂ : ℤ × ℤ → Fin 2 → ℝ}
    (hD₁ : ∀ n m : ℤ, quadSlice u₁ n m ∈ nlsRegDomain)
    (hD₂ : ∀ n m : ℤ, quadSlice u₂ n m ∈ nlsRegDomain)
    (hu₁ : IsQuadSolution (nlsQuad α β) u₁)
    (hu₂ : IsQuadSolution (nlsQuad α β) u₂)
    {m' : ℤ} (hrow : ∀ n : ℤ, u₁ (n, m' + 1) = u₂ (n, m' + 1))
    (hu0 : u₁ (0, m') 0 = u₂ (0, m') 0) :
    ∀ n : ℤ, u₁ (n, m') = u₂ (n, m') := by
  have hright : ∀ k : ℕ,
      u₁ ((k + 1 : ℕ), m') = u₂ ((k + 1 : ℕ), m') := by
    intro k
    induction k with
    | zero =>
      simpa using nls_quad_unique_down_right hαβ (hD₁ 0 m') (hD₂ 0 m') (hu₁ 0 m') (hu₂ 0 m')
        hu0 (congrFun (hrow 0) 0) (congrFun (hrow 0) 1) (congrFun (hrow 1) 1)
    | succ k ih =>
      have hstep := nls_quad_unique_down_right hαβ
        (hD₁ (k + 1) m') (hD₂ (k + 1) m') (hu₁ (k + 1) m') (hu₂ (k + 1) m')
        (congrFun ih 0) (congrFun (hrow (k + 1)) 0) (congrFun (hrow (k + 1)) 1)
        (congrFun (hrow (k + 1 + 1)) 1)
      simpa [Nat.cast_succ, add_assoc] using hstep
  have hleft : ∀ k : ℕ,
      u₁ (-((k + 1 : ℕ) : ℤ), m') 0 = u₂ (-((k + 1 : ℕ) : ℤ), m') 0 ∧
      u₁ (-(k : ℤ), m') 1 = u₂ (-(k : ℤ), m') 1 := by
    intro k
    induction k with
    | zero =>
      have hstep := nls_quad_unique_down_left hαβ (hD₁ (-1) m') (hD₂ (-1) m')
        (hu₁ (-1) m') (hu₂ (-1) m')
        (by simpa using hu0) (congrFun (hrow (-1)) 0) (congrFun (hrow (-1)) 1)
        (by simpa using congrFun (hrow 0) 1)
      simpa using hstep
    | succ k ih =>
      set i : ℤ := -((k + 2 : ℕ) : ℤ)
      have hi1 : i + 1 = -((k + 1 : ℕ) : ℤ) := by
        simp only [i, Nat.cast_add, Nat.cast_ofNat]; ring
      have hstep := nls_quad_unique_down_left hαβ (hD₁ i m') (hD₂ i m') (hu₁ i m') (hu₂ i m')
        (by rw [hi1]; exact ih.1) (congrFun (hrow i) 0) (congrFun (hrow i) 1)
        (congrFun (hrow (i + 1)) 1)
      rw [hi1] at hstep
      exact ⟨hstep.1, hstep.2⟩
  intro n
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    cases n with
    | zero =>
      ext b; fin_cases b
      · simpa using hu0
      · simpa using (hleft 0).2
    | succ k =>
      exact hright k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := by
      refine ⟨(-n - 1).toNat, ?_⟩
      omega
    ext b; fin_cases b
    · exact (hleft k).1
    · simpa using (hleft (k + 1)).2

/-- Uniqueness for the cross-axes initial value problem of `nlsQuad α β` (Section 2.4.2,
Figure 2): any two regular solutions agreeing on $\{u(n, 0), v(n, 0) : n \in \mathbb{Z}\}$,
$\{v(0, m) : m \ge 0\}$, and $\{u(0, -m) : m \ge 0\}$ agree everywhere on $\mathbb{Z}^2$. -/
theorem nls_crossAxes_ivp_unique {α β : ℝ} (hαβ : α ≠ β)
    {u₁ u₂ : ℤ × ℤ → Fin 2 → ℝ}
    (hD₁ : ∀ n m : ℤ, quadSlice u₁ n m ∈ nlsRegDomain)
    (hD₂ : ∀ n m : ℤ, quadSlice u₂ n m ∈ nlsRegDomain)
    (hu₁ : IsQuadSolution (nlsQuad α β) u₁)
    (hu₂ : IsQuadSolution (nlsQuad α β) u₂)
    (haxis0 : ∀ n : ℤ, u₁ (n, 0) = u₂ (n, 0))
    (hvPos : ∀ m : ℕ, u₁ (0, (m : ℤ)) 1 = u₂ (0, (m : ℤ)) 1)
    (huNeg : ∀ m : ℕ, u₁ (0, -(m : ℤ)) 0 = u₂ (0, -(m : ℤ)) 0) :
    u₁ = u₂ := by
  have hup : ∀ m : ℕ, ∀ n : ℤ, u₁ (n, (m : ℤ)) = u₂ (n, (m : ℤ)) := by
    intro m
    induction m with
    | zero => simpa using haxis0
    | succ m ih =>
      simpa [Nat.cast_succ] using
        nls_row_unique_up hαβ hD₁ hD₂ hu₁ hu₂ ih (by simpa [Nat.cast_succ] using hvPos (m + 1))
  have hdown : ∀ m : ℕ, ∀ n : ℤ, u₁ (n, -(m : ℤ)) = u₂ (n, -(m : ℤ)) := by
    intro m
    induction m with
    | zero => simpa using haxis0
    | succ m ih =>
      have hm' : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by
        simp only [Nat.cast_add]; ring
      exact nls_row_unique_down hαβ hD₁ hD₂ hu₁ hu₂
        (fun n ↦ by rw [hm']; exact ih n) (huNeg (m + 1))
  ext ⟨n, m⟩ b
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    exact congrFun (hup m n) b
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := by
      refine ⟨(-m - 1).toNat, ?_⟩
      omega
    exact congrFun (hdown (k + 1) n) b

end CrossAxesUniqueness

section CrossAxesExistence

/-- Step denominator $\Delta_{\mathrm{UR}} = (\alpha - \beta) + (v_{1,0} - v_{0,1}) u_{0,0}$ for
solving $\boldsymbol{Q}_{0,0} = \boldsymbol{0}$ for $(u_{0,1}, v_{1,1})$ in the upward-right
sweep (Section 2.4.2, Figure 2). -/
def nlsStepUpRightDenom (α β u00 v10 v01 : ℝ) : ℝ :=
  (α - β) + (v10 - v01) * u00

/-- Explicit solution $(u_{0,1}, v_{1,1})$ of $\boldsymbol{Q}_{0,0} = \boldsymbol{0}$ in the
upward-right sweep (Section 2.4.2, Figure 2). -/
noncomputable def nlsStepUpRight (α β u00 u10 v10 v01 : ℝ) : ℝ × ℝ :=
  let d := nlsStepUpRightDenom α β u00 v10 v01
  (u10 - d * u00, -(v10 - v01) / d)

/-- Explicit solution $(u_{0,1}, v_{0,1})$ of $\boldsymbol{Q}_{0,0} = \boldsymbol{0}$ in the
upward-left sweep (Section 2.4.2, Figure 2). -/
noncomputable def nlsStepUpLeft (α β u00 u10 v10 v11 : ℝ) : ℝ × ℝ :=
  let c := (α - β) / (1 + u00 * v11)
  (u10 - c * u00, v10 + c * v11)

/-- Explicit solution $(u_{1,0}, v_{1,0})$ of $\boldsymbol{Q}_{0,0} = \boldsymbol{0}$ in the
downward-right sweep (Section 2.4.2, Figure 2). -/
noncomputable def nlsStepDownRight (α β u00 u01 v01 v11 : ℝ) : ℝ × ℝ :=
  let c := (α - β) / (1 + u00 * v11)
  (u01 + c * u00, v01 - c * v11)

/-- Step denominator $\Delta_{\mathrm{DL}} = (\alpha - \beta) - (u_{1,0} - u_{0,1}) v_{1,1}$ for
solving $\boldsymbol{Q}_{0,0} = \boldsymbol{0}$ for $(u_{0,0}, v_{1,0})$ in the downward-left
sweep (Section 2.4.2, Figure 2). -/
def nlsStepDownLeftDenom (α β u10 u01 v11 : ℝ) : ℝ :=
  (α - β) - (u10 - u01) * v11

/-- Explicit solution $(u_{0,0}, v_{1,0})$ of $\boldsymbol{Q}_{0,0} = \boldsymbol{0}$ in the
downward-left sweep (Section 2.4.2, Figure 2). -/
noncomputable def nlsStepDownLeft (α β u10 u01 v01 v11 : ℝ) : ℝ × ℝ :=
  let d := nlsStepDownLeftDenom α β u10 u01 v11
  ((u10 - u01) / d, v01 - d * v11)

private lemma stepUpRight_alg (α β u00 u10 v10 v01 : ℝ) (hab : α - β ≠ 0)
    (hd : nlsStepUpRightDenom α β u00 v10 v01 ≠ 0) :
    let d := nlsStepUpRightDenom α β u00 v10 v01
    let u01 := (nlsStepUpRight α β u00 u10 v10 v01).1
    let v11 := (nlsStepUpRight α β u00 u10 v10 v01).2
    1 + u00 * v11 = (α - β) / d ∧
    u10 - u01 - (α - β) / (1 + u00 * v11) * u00 = 0 ∧
    v10 - v01 + (α - β) / (1 + u00 * v11) * v11 = 0 := by
  dsimp only [nlsStepUpRight, nlsStepUpRightDenom] at hd ⊢
  set d := (α - β) + (v10 - v01) * u00
  have h1 : 1 + u00 * (-(v10 - v01) / d) = (α - β) / d := by
    rw [eq_div_iff hd]
    calc
      (1 + u00 * (-(v10 - v01) / d)) * d = d - u00 * ((v10 - v01) / d * d) := by ring
      _ = d - u00 * (v10 - v01) := by rw [div_mul_cancel₀ _ hd]
      _ = α - β := by dsimp [d]; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, div_div_cancel₀ hab]; ring
  · rw [h1, div_div_cancel₀ hab, mul_div_cancel₀ _ hd]; ring

private lemma nlsStepUpRight_solves {α β : ℝ} (hαβ : α ≠ β) (U : QuadJet 2)
    (hd : nlsStepUpRightDenom α β (U (0, 0) 0) (U (1, 0) 1) (U (0, 1) 1) ≠ 0)
    (hu01 : U (0, 1) 0 =
      (nlsStepUpRight α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (0, 1) 1)).1)
    (hv11 : U (1, 1) 1 =
      (nlsStepUpRight α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (0, 1) 1)).2) :
    U ∈ nlsRegDomain ∧ nlsQuad α β U = 0 := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have halg := stepUpRight_alg α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (0, 1) 1) hab hd
  have hreg : U ∈ nlsRegDomain := by
    rw [mem_nlsRegDomain_iff, hv11, halg.1]
    exact div_ne_zero hab hd
  refine ⟨hreg, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.zero_apply, nlsQuad_zero, hu01, hv11]
    exact halg.2.1
  · simp only [Fin.mk_one, Pi.zero_apply, nlsQuad_one, hv11]
    exact halg.2.2

private lemma nlsStepUpLeft_solves {α β : ℝ} (U : QuadJet 2)
    (hd : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0)
    (hu01 : U (0, 1) 0 =
      (nlsStepUpLeft α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (1, 1) 1)).1)
    (hv01 : U (0, 1) 1 =
      (nlsStepUpLeft α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (1, 1) 1)).2) :
    U ∈ nlsRegDomain ∧ nlsQuad α β U = 0 := by
  refine ⟨hd, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.zero_apply, nlsQuad_zero, hu01, nlsStepUpLeft]; ring
  · simp only [Fin.mk_one, Pi.zero_apply, nlsQuad_one, hv01, nlsStepUpLeft]; ring

private lemma nlsStepDownRight_solves {α β : ℝ} (U : QuadJet 2)
    (hd : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0)
    (hu10 : U (1, 0) 0 =
      (nlsStepDownRight α β (U (0, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).1)
    (hv10 : U (1, 0) 1 =
      (nlsStepDownRight α β (U (0, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).2) :
    U ∈ nlsRegDomain ∧ nlsQuad α β U = 0 := by
  refine ⟨hd, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.zero_apply, nlsQuad_zero, hu10, nlsStepDownRight]; ring
  · simp only [Fin.mk_one, Pi.zero_apply, nlsQuad_one, hv10, nlsStepDownRight]; ring

private lemma stepDownLeft_alg (α β u10 u01 v01 v11 : ℝ) (hab : α - β ≠ 0)
    (hd : nlsStepDownLeftDenom α β u10 u01 v11 ≠ 0) :
    let d := nlsStepDownLeftDenom α β u10 u01 v11
    let u00 := (nlsStepDownLeft α β u10 u01 v01 v11).1
    let v10 := (nlsStepDownLeft α β u10 u01 v01 v11).2
    1 + u00 * v11 = (α - β) / d ∧
    u10 - u01 - (α - β) / (1 + u00 * v11) * u00 = 0 ∧
    v10 - v01 + (α - β) / (1 + u00 * v11) * v11 = 0 := by
  dsimp only [nlsStepDownLeft, nlsStepDownLeftDenom] at hd ⊢
  set d := (α - β) - (u10 - u01) * v11
  have h1 : 1 + (u10 - u01) / d * v11 = (α - β) / d := by
    rw [eq_div_iff hd]
    calc
      (1 + (u10 - u01) / d * v11) * d = d + ((u10 - u01) / d * d) * v11 := by ring
      _ = d + (u10 - u01) * v11 := by rw [div_mul_cancel₀ _ hd]
      _ = α - β := by dsimp [d]; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, div_div_cancel₀ hab, mul_div_cancel₀ _ hd]; ring
  · rw [h1, div_div_cancel₀ hab]; ring

private lemma nlsStepDownLeft_solves {α β : ℝ} (hαβ : α ≠ β) (U : QuadJet 2)
    (hd : nlsStepDownLeftDenom α β (U (1, 0) 0) (U (0, 1) 0) (U (1, 1) 1) ≠ 0)
    (hu00 : U (0, 0) 0 =
      (nlsStepDownLeft α β (U (1, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).1)
    (hv10 : U (1, 0) 1 =
      (nlsStepDownLeft α β (U (1, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).2) :
    U ∈ nlsRegDomain ∧ nlsQuad α β U = 0 := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have halg := stepDownLeft_alg α β (U (1, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1) hab hd
  have hreg : U ∈ nlsRegDomain := by
    rw [mem_nlsRegDomain_iff, hu00, halg.1]
    exact div_ne_zero hab hd
  refine ⟨hreg, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.zero_apply, nlsQuad_zero, hu00]
    exact halg.2.1
  · simp only [Fin.mk_one, Pi.zero_apply, nlsQuad_one, hu00, hv10]
    exact halg.2.2

/-- Rightward ray sequence $(u_{j, m+1}, v_{j+1, m+1})_{j \ge 0}$ advancing a horizontal row
`row` upward given $v_{0, m+1} = \text{vTop0}$ (Section 2.4.2, Figure 2). -/
noncomputable def nlsUpRightSeq (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => nlsStepUpRight α β (row 0 0) (row 1 0) (row 1 1) vTop0
  | j + 1 =>
    nlsStepUpRight α β (row (j + 1) 0) (row (j + 2) 0) (row (j + 2) 1)
      (nlsUpRightSeq α β row vTop0 j).2

/-- Leftward ray sequence $(u_{-(j+1), m+1}, v_{-(j+1), m+1})_{j \ge 0}$ advancing a horizontal
row `row` upward given $v_{0, m+1} = \text{vTop0}$ (Section 2.4.2, Figure 2). -/
noncomputable def nlsUpLeftSeq (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => nlsStepUpLeft α β (row (-1) 0) (row 0 0) (row 0 1) vTop0
  | j + 1 =>
    nlsStepUpLeft α β (row (-((j + 2 : ℕ) : ℤ)) 0) (row (-((j + 1 : ℕ) : ℤ)) 0)
      (row (-((j + 1 : ℕ) : ℤ)) 1) (nlsUpLeftSeq α β row vTop0 j).2

/-- Next upward row $(u(\cdot, m+1), v(\cdot, m+1))$ constructed from `row` and $v(0, m+1)$. -/
noncomputable def nlsRowUp (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) (n : ℤ) : Fin 2 → ℝ :=
  if 0 ≤ n then
    match n.toNat with
    | 0 => ![(nlsUpRightSeq α β row vTop0 0).1, vTop0]
    | k + 1 => ![(nlsUpRightSeq α β row vTop0 (k + 1)).1, (nlsUpRightSeq α β row vTop0 k).2]
  else
    let k := (-n - 1).toNat
    ![(nlsUpLeftSeq α β row vTop0 k).1, (nlsUpLeftSeq α β row vTop0 k).2]

/-- Rightward ray sequence $(u_{k+1, m'}, v_{k+1, m'})_{k \ge 0}$ advancing a horizontal row
`row` downward given $u_{0, m'} = \text{uBot0}$ (Section 2.4.2, Figure 2). -/
noncomputable def nlsDownRightSeq (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => nlsStepDownRight α β uBot0 (row 0 0) (row 0 1) (row 1 1)
  | k + 1 =>
    nlsStepDownRight α β (nlsDownRightSeq α β row uBot0 k).1 (row (k + 1) 0) (row (k + 1) 1)
      (row (k + 2) 1)

/-- Leftward ray sequence $(u_{-(k+1), m'}, v_{-k, m'})_{k \ge 0}$ advancing a horizontal row
`row` downward given $u_{0, m'} = \text{uBot0}$ (Section 2.4.2, Figure 2). -/
noncomputable def nlsDownLeftSeq (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => nlsStepDownLeft α β uBot0 (row (-1) 0) (row (-1) 1) (row 0 1)
  | k + 1 =>
    nlsStepDownLeft α β (nlsDownLeftSeq α β row uBot0 k).1 (row (-((k + 2 : ℕ) : ℤ)) 0)
      (row (-((k + 2 : ℕ) : ℤ)) 1) (row (-((k + 1 : ℕ) : ℤ)) 1)

/-- Next downward row $(u(\cdot, m'), v(\cdot, m'))$ constructed from `row` and $u(0, m')$. -/
noncomputable def nlsRowDown (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) (n : ℤ) : Fin 2 → ℝ :=
  if 0 ≤ n then
    match n.toNat with
    | 0 => ![uBot0, (nlsDownLeftSeq α β row uBot0 0).2]
    | k + 1 => ![(nlsDownRightSeq α β row uBot0 k).1, (nlsDownRightSeq α β row uBot0 k).2]
  else
    let k := (-n - 1).toNat
    ![(nlsDownLeftSeq α β row uBot0 k).1, (nlsDownLeftSeq α β row uBot0 (k + 1)).2]

/-- Successive upward rows for $m \ge 0$ starting from `uv0` at $m = 0$. -/
noncomputable def nlsRowsUp (α β : ℝ) (uv0 : ℤ → Fin 2 → ℝ) (vPos : ℕ → ℝ) :
    ℕ → ℤ → Fin 2 → ℝ
  | 0 => uv0
  | m + 1 => nlsRowUp α β (nlsRowsUp α β uv0 vPos m) (vPos (m + 1))

/-- Successive downward rows for $-m \le 0$ starting from `uv0` at $m = 0$. -/
noncomputable def nlsRowsDown (α β : ℝ) (uv0 : ℤ → Fin 2 → ℝ) (uNeg : ℕ → ℝ) :
    ℕ → ℤ → Fin 2 → ℝ
  | 0 => uv0
  | m + 1 => nlsRowDown α β (nlsRowsDown α β uv0 uNeg m) (uNeg (m + 1))

/-- Global lattice field on $\mathbb{Z}^2$ built recursively from the cross-axis initial values
`uv0`, `vPos`, and `uNeg` (Section 2.4.2, Figure 2). -/
noncomputable def nlsCrossAxesBuild (α β : ℝ) (uv0 : ℤ → Fin 2 → ℝ) (vPos uNeg : ℕ → ℝ)
    (nm : ℤ × ℤ) : Fin 2 → ℝ :=
  if 0 ≤ nm.2 then
    nlsRowsUp α β uv0 vPos nm.2.toNat nm.1
  else
    nlsRowsDown α β uv0 uNeg (-nm.2).toNat nm.1

/-- Non-degeneracy (admissibility) predicate for a single upward row sweep. -/
def IsRowUpAdmissible (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) : Prop :=
  (∀ j : ℕ,
    let vPrev := match j with | 0 => vTop0 | k + 1 => (nlsUpRightSeq α β row vTop0 k).2
    nlsStepUpRightDenom α β (row j 0) (row (j + 1) 1) vPrev ≠ 0) ∧
  (∀ j : ℕ,
    let vPrev := match j with | 0 => vTop0 | k + 1 => (nlsUpLeftSeq α β row vTop0 k).2
    1 + row (-((j + 1 : ℕ) : ℤ)) 0 * vPrev ≠ 0)

/-- Non-degeneracy (admissibility) predicate for a single downward row sweep. -/
def IsRowDownAdmissible (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) : Prop :=
  (∀ k : ℕ,
    let uPrev := match k with | 0 => uBot0 | j + 1 => (nlsDownRightSeq α β row uBot0 j).1
    1 + uPrev * row (k + 1) 1 ≠ 0) ∧
  (∀ k : ℕ,
    let uPrev := match k with | 0 => uBot0 | j + 1 => (nlsDownLeftSeq α β row uBot0 j).1
    nlsStepDownLeftDenom α β uPrev (row (-((k + 1 : ℕ) : ℤ)) 0) (row (-(k : ℤ)) 1) ≠ 0)

/-- Global non-degeneracy (admissibility) of cross-axis initial data `(uv0, vPos, uNeg)` for
`nlsQuad α β`: every linear-solve denominator along the upward and downward sweeps is nonzero. -/
def IsCrossAxesAdmissible (α β : ℝ) (uv0 : ℤ → Fin 2 → ℝ) (vPos uNeg : ℕ → ℝ) : Prop :=
  (∀ m : ℕ, IsRowUpAdmissible α β (nlsRowsUp α β uv0 vPos m) (vPos (m + 1))) ∧
  (∀ m : ℕ, IsRowDownAdmissible α β (nlsRowsDown α β uv0 uNeg m) (uNeg (m + 1)))

private lemma nlsRowUp_zero_one (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) :
    nlsRowUp α β row vTop0 0 1 = vTop0 := by
  simp [nlsRowUp]

private lemma nlsRowUp_right_zero (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) (j : ℕ) :
    nlsRowUp α β row vTop0 j 0 = (nlsUpRightSeq α β row vTop0 j).1 := by
  cases j with
  | zero => simp [nlsRowUp]
  | succ k =>
    have hnonneg : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    have htoNat : (((k + 1 : ℕ) : ℤ)).toNat = k + 1 := Int.toNat_natCast _
    simp only [nlsRowUp, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnonneg))]
    rw [htoNat]
    rfl

private lemma nlsRowUp_right_one (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) (j : ℕ) :
    nlsRowUp α β row vTop0 ((j : ℤ) + 1) 1 = (nlsUpRightSeq α β row vTop0 j).2 := by
  have h1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by norm_cast
  have hnonneg : (0 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have htoNat : (((j + 1 : ℕ) : ℤ)).toNat = j + 1 := Int.toNat_natCast _
  rw [h1]
  simp only [nlsRowUp, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnonneg))]
  rw [htoNat]
  rfl

private lemma nlsRowUp_left (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) (j : ℕ) :
    nlsRowUp α β row vTop0 (-((j + 1 : ℕ) : ℤ)) =
      ![(nlsUpLeftSeq α β row vTop0 j).1, (nlsUpLeftSeq α β row vTop0 j).2] := by
  have hneg : ¬ (0 : ℤ) ≤ -((j + 1 : ℕ) : ℤ) := by omega
  have htoNat : (-(-((j + 1 : ℕ) : ℤ)) - 1).toNat = j := by omega
  simp only [nlsRowUp, ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h))]
  rw [htoNat]

private lemma nlsRowDown_zero_zero (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) :
    nlsRowDown α β row uBot0 0 0 = uBot0 := by
  simp [nlsRowDown]

private lemma nlsRowDown_right (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) (k : ℕ) :
    nlsRowDown α β row uBot0 ((k : ℤ) + 1) =
      ![(nlsDownRightSeq α β row uBot0 k).1, (nlsDownRightSeq α β row uBot0 k).2] := by
  have h1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by norm_cast
  have hnonneg : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have htoNat : (((k + 1 : ℕ) : ℤ)).toNat = k + 1 := Int.toNat_natCast _
  rw [h1]
  simp only [nlsRowDown, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnonneg))]
  rw [htoNat]

private lemma nlsRowDown_left_zero (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) (k : ℕ) :
    nlsRowDown α β row uBot0 (-((k + 1 : ℕ) : ℤ)) 0 = (nlsDownLeftSeq α β row uBot0 k).1 := by
  have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
  have htoNat : (-(-((k + 1 : ℕ) : ℤ)) - 1).toNat = k := by omega
  simp only [nlsRowDown, ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h))]
  rw [htoNat]
  rfl

private lemma nlsRowDown_left_one (α β : ℝ) (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) (k : ℕ) :
    nlsRowDown α β row uBot0 (-(k : ℤ)) 1 = (nlsDownLeftSeq α β row uBot0 k).2 := by
  cases k with
  | zero => simp [nlsRowDown]
  | succ k =>
    have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    have htoNat : (-(-((k + 1 : ℕ) : ℤ)) - 1).toNat = k := by omega
    simp only [nlsRowDown, ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h))]
    rw [htoNat]
    rfl

private lemma nlsRowUp_strip_solves {α β : ℝ} (hαβ : α ≠ β)
    (row : ℤ → Fin 2 → ℝ) (vTop0 : ℝ) (hadm : IsRowUpAdmissible α β row vTop0)
    (u : ℤ × ℤ → Fin 2 → ℝ) (m : ℤ)
    (hbot : ∀ n : ℤ, u (n, m) = row n)
    (htop : ∀ n : ℤ, u (n, m + 1) = nlsRowUp α β row vTop0 n) (n : ℤ) :
    quadSlice u n m ∈ nlsRegDomain ∧ nlsQuad α β (quadSlice u n m) = 0 := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    refine nlsStepUpRight_solves hαβ (quadSlice u n m) ?_ ?_ ?_
    · cases n with
      | zero =>
        simpa [hbot, htop, nlsRowUp_zero_one] using hadm.1 0
      | succ j =>
        have hj1 : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by norm_cast
        have hj0 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by norm_cast
        simpa [hbot, htop, hj1, hj0, nlsRowUp_right_one] using hadm.1 (j + 1)
    · cases n with
      | zero =>
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, zero_add, hbot, htop, nlsRowUp_zero_one]
        exact nlsRowUp_right_zero α β row vTop0 0
      | succ j =>
        have hj0 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by norm_cast
        have hj2 : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by norm_cast
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop]
        rw [nlsRowUp_right_zero,
          show nlsRowUp α β row vTop0 ((j + 1 : ℕ) : ℤ) 1 = (nlsUpRightSeq α β row vTop0 j).2 by
            rw [hj0, nlsRowUp_right_one]]
        dsimp only [nlsUpRightSeq]
        rw [hj2]
        exact congrArg (fun x ↦ (nlsStepUpRight α β (row x 0) (row ((j : ℤ) + 2) 0)
          (row ((j : ℤ) + 2) 1) (nlsUpRightSeq α β row vTop0 j).2).1) (by omega)
    · cases n with
      | zero =>
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, zero_add, hbot, htop, nlsRowUp_zero_one]
        exact nlsRowUp_right_one α β row vTop0 0
      | succ j =>
        have hj0 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by norm_cast
        have hj2 : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by norm_cast
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop]
        rw [nlsRowUp_right_one,
          show nlsRowUp α β row vTop0 ((j + 1 : ℕ) : ℤ) 1 = (nlsUpRightSeq α β row vTop0 j).2 by
            rw [hj0, nlsRowUp_right_one]]
        dsimp only [nlsUpRightSeq]
        rw [hj2]
        exact congrArg (fun x ↦ (nlsStepUpRight α β (row x 0) (row ((j : ℤ) + 2) 0)
          (row ((j : ℤ) + 2) 1) (nlsUpRightSeq α β row vTop0 j).2).2) (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    refine nlsStepUpLeft_solves (quadSlice u (-((j + 1 : ℕ) : ℤ)) m) ?_ ?_ ?_
    · cases j with
      | zero =>
        simpa [hbot, htop, nlsRowUp_zero_one] using hadm.2 0
      | succ j =>
        have hj1 : -((j + 2 : ℕ) : ℤ) + 1 = -((j + 1 : ℕ) : ℤ) := by
          simp only [Nat.cast_add]; ring
        have h := hadm.2 (j + 1)
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hj1, nlsRowUp_left, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact h
    · cases j with
      | zero =>
        have hm1 : (-((0 + 1 : ℕ) : ℤ)) = -1 := rfl
        have hm11 : (-1 : ℤ) + 1 = 0 := rfl
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hm1, hm11, nlsRowUp_zero_one]
        rw [show (-1 : ℤ) = -((0 + 1 : ℕ) : ℤ) from rfl, nlsRowUp_left]
        rfl
      | succ j =>
        have hj1 : -((j + 2 : ℕ) : ℤ) + 1 = -((j + 1 : ℕ) : ℤ) := by
          simp only [Nat.cast_add]; ring
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hj1, nlsRowUp_left, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rfl
    · cases j with
      | zero =>
        have hm1 : (-((0 + 1 : ℕ) : ℤ)) = -1 := rfl
        have hm11 : (-1 : ℤ) + 1 = 0 := rfl
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hm1, hm11, nlsRowUp_zero_one]
        rw [show (-1 : ℤ) = -((0 + 1 : ℕ) : ℤ) from rfl, nlsRowUp_left]
        rfl
      | succ j =>
        have hj1 : -((j + 2 : ℕ) : ℤ) + 1 = -((j + 1 : ℕ) : ℤ) := by
          simp only [Nat.cast_add]; ring
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hj1, nlsRowUp_left, Matrix.cons_val_one]
        rfl

private lemma nlsRowDown_strip_solves {α β : ℝ} (hαβ : α ≠ β)
    (row : ℤ → Fin 2 → ℝ) (uBot0 : ℝ) (hadm : IsRowDownAdmissible α β row uBot0)
    (u : ℤ × ℤ → Fin 2 → ℝ) (m' : ℤ)
    (hbot : ∀ n : ℤ, u (n, m') = nlsRowDown α β row uBot0 n)
    (htop : ∀ n : ℤ, u (n, m' + 1) = row n) (n : ℤ) :
    quadSlice u n m' ∈ nlsRegDomain ∧ nlsQuad α β (quadSlice u n m') = 0 := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    refine nlsStepDownRight_solves (quadSlice u n m') ?_ ?_ ?_
    · cases n with
      | zero =>
        simpa [hbot, htop, nlsRowDown_zero_zero] using hadm.1 0
      | succ k =>
        have hk1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by norm_cast
        have hk0 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_cast
        simpa [hbot, htop, hk1, hk0, nlsRowDown_right] using hadm.1 (k + 1)
    · cases n with
      | zero =>
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, zero_add, hbot, htop, nlsRowDown_zero_zero]
        rw [show (1 : ℤ) = (0 : ℕ) + 1 from rfl, nlsRowDown_right]
        rfl
      | succ k =>
        have hk1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by norm_cast
        have hk0 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_cast
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop]
        rw [hk0, nlsRowDown_right, ← hk0, hk1, show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 from
          hk1.symm, nlsRowDown_right]
        rfl
    · cases n with
      | zero =>
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, zero_add, hbot, htop, nlsRowDown_zero_zero]
        rw [show (1 : ℤ) = (0 : ℕ) + 1 from rfl, nlsRowDown_right]
        rfl
      | succ k =>
        have hk1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by norm_cast
        have hk0 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_cast
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop]
        rw [hk0, nlsRowDown_right, ← hk0, hk1, show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 from
          hk1.symm, nlsRowDown_right]
        rfl
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    refine nlsStepDownLeft_solves hαβ (quadSlice u (-((k + 1 : ℕ) : ℤ)) m') ?_ ?_ ?_
    · cases k with
      | zero =>
        simpa [hbot, htop, nlsRowDown_zero_zero] using hadm.2 0
      | succ k =>
        have hk1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by
          simp only [Nat.cast_add]; ring
        have h := hadm.2 (k + 1)
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hk1, nlsRowDown_left_zero]
        exact h
    · cases k with
      | zero =>
        have hm1 : (-((0 + 1 : ℕ) : ℤ)) = -1 := rfl
        have hm11 : (-1 : ℤ) + 1 = 0 := rfl
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hm1, hm11, nlsRowDown_zero_zero]
        rw [show (-1 : ℤ) = -((0 + 1 : ℕ) : ℤ) from rfl, nlsRowDown_left_zero]
        rfl
      | succ k =>
        have hk1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by
          simp only [Nat.cast_add]; ring
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hk1, nlsRowDown_left_zero]
        rfl
    · cases k with
      | zero =>
        have hm1 : (-((0 + 1 : ℕ) : ℤ)) = -1 := rfl
        have hm11 : (-1 : ℤ) + 1 = 0 := rfl
        have hz : (0 : ℤ) = -(0 : ℕ) := rfl
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hm1, hm11, nlsRowDown_zero_zero]
        rw [hz, nlsRowDown_left_one]
        rfl
      | succ k =>
        have hk1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by
          simp only [Nat.cast_add]; ring
        simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          add_zero, hbot, htop, hk1]
        rw [show -((k + 2 : ℕ) : ℤ) = -((k + 1 + 1 : ℕ) : ℤ) from rfl, nlsRowDown_left_one,
          nlsRowDown_left_zero]
        rfl

/-- Constructive existence for the cross-axes initial value problem of `nlsQuad α β`
(Section 2.4.2, Figure 2): for any admissible cross-axis initial values `uv0`, `vPos`, `uNeg`
consistent at `(0, 0)`, `nlsCrossAxesBuild α β uv0 vPos uNeg` is a global regular solution on
$\mathbb{Z}^2$ extending the given data. -/
theorem nls_crossAxes_ivp_exists {α β : ℝ} (hαβ : α ≠ β)
    (uv0 : ℤ → Fin 2 → ℝ) (vPos uNeg : ℕ → ℝ)
    (hv0 : vPos 0 = uv0 0 1) (hu0 : uNeg 0 = uv0 0 0)
    (hadm : IsCrossAxesAdmissible α β uv0 vPos uNeg) :
    let u := nlsCrossAxesBuild α β uv0 vPos uNeg
    (∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain) ∧
    IsQuadSolution (nlsQuad α β) u ∧
    (∀ n : ℤ, u (n, 0) = uv0 n) ∧
    (∀ m : ℕ, u (0, (m : ℤ)) 1 = vPos m) ∧
    (∀ m : ℕ, u (0, -(m : ℤ)) 0 = uNeg m) := by
  dsimp only
  set u := nlsCrossAxesBuild α β uv0 vPos uNeg
  have hup_row : ∀ (m : ℕ) (n : ℤ), u (n, (m : ℤ)) = nlsRowsUp α β uv0 vPos m n := by
    intro m n
    simp [u, nlsCrossAxesBuild]
  have hdown_row : ∀ (m : ℕ) (n : ℤ), u (n, -(m : ℤ)) = nlsRowsDown α β uv0 uNeg m n := by
    intro m n
    cases m with
    | zero => simp [u, nlsCrossAxesBuild, nlsRowsUp, nlsRowsDown]
    | succ m =>
      have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
      have htoNat : (-(-((m + 1 : ℕ) : ℤ))).toNat = m + 1 := by omega
      simp only [u, nlsCrossAxesBuild, ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h))]
      rw [htoNat]
  have hstrip : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain ∧ nlsQuad α β (quadSlice u n m) = 0 := by
    intro n m
    rcases le_or_gt 0 m with hm | hm
    · lift m to ℕ using hm
      refine nlsRowUp_strip_solves hαβ (nlsRowsUp α β uv0 vPos m) (vPos (m + 1)) (hadm.1 m) u m
        (hup_row m) ?_ n
      intro x
      have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by norm_cast
      rw [hm1, hup_row (m + 1) x, nlsRowsUp]
    · obtain ⟨m, hm_eq⟩ : ∃ m' : ℕ, m = -((m' + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
      rw [hm_eq]
      refine nlsRowDown_strip_solves hαβ (nlsRowsDown α β uv0 uNeg m) (uNeg (m + 1)) (hadm.2 m) u
        (-((m + 1 : ℕ) : ℤ)) (hdown_row (m + 1)) ?_ n
      intro x
      have hm1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by
        simp only [Nat.cast_add]; ring
      rw [hm1, hdown_row m x]
  refine ⟨fun n m ↦ (hstrip n m).1, fun n m ↦ (hstrip n m).2, ?_, ?_, ?_⟩
  · intro n
    simpa [nlsRowsUp] using hup_row 0 n
  · intro m
    cases m with
    | zero => simpa [nlsRowsUp, hv0] using congrFun (hup_row 0 0) 1
    | succ m =>
      rw [hup_row (m + 1) 0, nlsRowsUp, nlsRowUp_zero_one]
  · intro m
    cases m with
    | zero => simpa [nlsRowsDown, hu0] using congrFun (hdown_row 0 0) 0
    | succ m =>
      rw [hdown_row (m + 1) 0, nlsRowsDown, nlsRowDown_zero_zero]

end CrossAxesExistence

section SampleSolutionIVP

private lemma nls_sol_upRight_denom_ne_zero {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2}
    (hreg : U ∈ nlsRegDomain) (hq : nlsQuad α β U = 0) :
    nlsStepUpRightDenom α β (U (0, 0) 0) (U (1, 0) 1) (U (0, 1) 1) ≠ 0 := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hd : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0 := hreg
  have hq1 := congrFun hq 1
  simp only [nlsQuad_one, Pi.zero_apply] at hq1
  have hmul := congrArg (· * (1 + U (0, 0) 0 * U (1, 1) 1)) hq1
  rw [add_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hd, zero_mul] at hmul
  intro h0
  have hid : nlsStepUpRightDenom α β (U (0, 0) 0) (U (1, 0) 1) (U (0, 1) 1) *
      (1 + U (0, 0) 0 * U (1, 1) 1) = α - β := by
    dsimp [nlsStepUpRightDenom]
    linear_combination U (0, 0) 0 * hmul
  rw [h0, zero_mul] at hid
  exact hab hid.symm

private lemma nls_sol_downLeft_denom_ne_zero {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2}
    (hreg : U ∈ nlsRegDomain) (hq : nlsQuad α β U = 0) :
    nlsStepDownLeftDenom α β (U (1, 0) 0) (U (0, 1) 0) (U (1, 1) 1) ≠ 0 := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hd : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0 := hreg
  have hq0 := congrFun hq 0
  simp only [nlsQuad_zero, Pi.zero_apply] at hq0
  have hmul := congrArg (· * (1 + U (0, 0) 0 * U (1, 1) 1)) hq0
  rw [sub_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hd, zero_mul] at hmul
  intro h0
  have hid : nlsStepDownLeftDenom α β (U (1, 0) 0) (U (0, 1) 0) (U (1, 1) 1) *
      (1 + U (0, 0) 0 * U (1, 1) 1) = α - β := by
    dsimp [nlsStepDownLeftDenom]
    linear_combination -U (1, 1) 1 * hmul
  rw [h0, zero_mul] at hid
  exact hab hid.symm

private lemma nls_quadJet_stepUpRight {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2}
    (hreg : U ∈ nlsRegDomain) (hq : nlsQuad α β U = 0) :
    U (0, 1) 0 = (nlsStepUpRight α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (0, 1) 1)).1 ∧
    U (1, 1) 1 = (nlsStepUpRight α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (0, 1) 1)).2 := by
  have hd := nls_sol_upRight_denom_ne_zero hαβ hreg hq
  let s := nlsStepUpRight α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (0, 1) 1)
  let U' : QuadJet 2 := fun p b ↦
    if p = (0, 1) ∧ b = 0 then s.1 else if p = (1, 1) ∧ b = 1 then s.2 else U p b
  have hsol := nlsStepUpRight_solves hαβ U'
    (by simpa [U'] using hd) (by simp [U', s]) (by simp [U', s])
  have hag : ∀ v ∉ nlsElim34, U' v.1 v.2 = U v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    fin_cases p <;> fin_cases q <;> fin_cases b <;>
      first | exact False.elim (hv (by decide)) | simp [U']
  have heq := (nlsQuad_eliminable_u01_v11 hαβ).2.2.1 U' hsol.1 U hreg hsol.2 hq hag
  exact ⟨by simpa [U'] using (congrFun (congrFun heq (0, 1)) 0).symm,
    by simpa [U'] using (congrFun (congrFun heq (1, 1)) 1).symm⟩

private lemma nls_quadJet_stepUpLeft {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2}
    (hreg : U ∈ nlsRegDomain) (hq : nlsQuad α β U = 0) :
    U (0, 1) 0 = (nlsStepUpLeft α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (1, 1) 1)).1 ∧
    U (0, 1) 1 = (nlsStepUpLeft α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (1, 1) 1)).2 := by
  let s := nlsStepUpLeft α β (U (0, 0) 0) (U (1, 0) 0) (U (1, 0) 1) (U (1, 1) 1)
  let U' : QuadJet 2 := fun p b ↦
    if p = (0, 1) ∧ b = 0 then s.1 else if p = (0, 1) ∧ b = 1 then s.2 else U p b
  have hsol := nlsStepUpLeft_solves (α := α) (β := β) U'
    (by simpa [U'] using hreg) (by simp [U', s]) (by simp [U', s])
  have hag : ∀ v ∉ nlsElim41a, U' v.1 v.2 = U v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    fin_cases p <;> fin_cases q <;> fin_cases b <;>
      first | exact False.elim (hv (by decide)) | simp [U']
  have heq :=
    (nlsQuad_eliminable_u01_v01 hαβ (Or.inl rfl)).2.2.1 U' hsol.1 U hreg hsol.2 hq hag
  exact ⟨by simpa [U'] using (congrFun (congrFun heq (0, 1)) 0).symm,
    by simpa [U'] using (congrFun (congrFun heq (0, 1)) 1).symm⟩

private lemma nls_quadJet_stepDownRight {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2}
    (hreg : U ∈ nlsRegDomain) (hq : nlsQuad α β U = 0) :
    U (1, 0) 0 = (nlsStepDownRight α β (U (0, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).1 ∧
    U (1, 0) 1 = (nlsStepDownRight α β (U (0, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).2 := by
  let s := nlsStepDownRight α β (U (0, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)
  let U' : QuadJet 2 := fun p b ↦
    if p = (1, 0) ∧ b = 0 then s.1 else if p = (1, 0) ∧ b = 1 then s.2 else U p b
  have hsol := nlsStepDownRight_solves (α := α) (β := β) U'
    (by simpa [U'] using hreg) (by simp [U', s]) (by simp [U', s])
  have hag : ∀ v ∉ nlsElim12b, U' v.1 v.2 = U v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    fin_cases p <;> fin_cases q <;> fin_cases b <;>
      first | exact False.elim (hv (by decide)) | simp [U']
  have heq :=
    (nlsQuad_eliminable_u10_v10 hαβ (Or.inl rfl)).2.2.1 U' hsol.1 U hreg hsol.2 hq hag
  exact ⟨by simpa [U'] using (congrFun (congrFun heq (1, 0)) 0).symm,
    by simpa [U'] using (congrFun (congrFun heq (1, 0)) 1).symm⟩

private lemma nls_quadJet_stepDownLeft {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2}
    (hreg : U ∈ nlsRegDomain) (hq : nlsQuad α β U = 0) :
    U (0, 0) 0 = (nlsStepDownLeft α β (U (1, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).1 ∧
    U (1, 0) 1 = (nlsStepDownLeft α β (U (1, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)).2 := by
  have hd := nls_sol_downLeft_denom_ne_zero hαβ hreg hq
  let s := nlsStepDownLeft α β (U (1, 0) 0) (U (0, 1) 0) (U (0, 1) 1) (U (1, 1) 1)
  let U' : QuadJet 2 := fun p b ↦
    if p = (0, 0) ∧ b = 0 then s.1 else if p = (1, 0) ∧ b = 1 then s.2 else U p b
  have hsol := nlsStepDownLeft_solves hαβ U'
    (by simpa [U'] using hd) (by simp [U', s]) (by simp [U', s])
  have hag : ∀ v ∉ nlsElim12a, U' v.1 v.2 = U v.1 v.2 := by
    rintro ⟨⟨p, q⟩, b⟩ hv
    fin_cases p <;> fin_cases q <;> fin_cases b <;>
      first | exact False.elim (hv (by decide)) | simp [U']
  have heq := (nlsQuad_eliminable_u00_v10 hαβ).2.2.1 U' hsol.1 U hreg hsol.2 hq hag
  exact ⟨by simpa [U'] using (congrFun (congrFun heq (0, 0)) 0).symm,
    by simpa [U'] using (congrFun (congrFun heq (1, 0)) 1).symm⟩

private lemma nls_sol_rowUp_admissible_and_eq {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (m : ℤ) :
    IsRowUpAdmissible α β (fun n ↦ u (n, m)) (u (0, m + 1) 1) ∧
    nlsRowUp α β (fun n ↦ u (n, m)) (u (0, m + 1) 1) = fun n ↦ u (n, m + 1) := by
  set row := fun n : ℤ ↦ u (n, m)
  set vTop0 := u (0, m + 1) 1
  have hright : ∀ j : ℕ,
      (let vPrev := match j with | 0 => vTop0 | k + 1 => (nlsUpRightSeq α β row vTop0 k).2
       nlsStepUpRightDenom α β (row j 0) (row (j + 1) 1) vPrev ≠ 0) ∧
      nlsUpRightSeq α β row vTop0 j = (u (j, m + 1) 0, u ((j : ℤ) + 1, m + 1) 1) := by
    intro j
    induction j with
    | zero =>
      have hd0 : nlsStepUpRightDenom α β (row 0 0) (row 1 1) vTop0 ≠ 0 := by
        simpa [row, vTop0] using nls_sol_upRight_denom_ne_zero hαβ (hD 0 m) (hu 0 m)
      have hstep := nls_quadJet_stepUpRight hαβ (hD 0 m) (hu 0 m)
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero, zero_add] at hstep
      exact ⟨hd0, Prod.ext hstep.1.symm hstep.2.symm⟩
    | succ j ih =>
      have hj0 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by norm_cast
      have hj1 : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by norm_cast
      have hv_prev : (nlsUpRightSeq α β row vTop0 j).2 = u ((j : ℤ) + 1, m + 1) 1 :=
        congrArg Prod.snd ih.2
      have hd := nls_sol_upRight_denom_ne_zero hαβ (hD ((j : ℤ) + 1) m) (hu ((j : ℤ) + 1) m)
      have hstep := nls_quadJet_stepUpRight hαβ (hD ((j : ℤ) + 1) m) (hu ((j : ℤ) + 1) m)
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero] at hd hstep
      have hdj : nlsStepUpRightDenom α β (row (j + 1) 0) (row (j + 2) 1)
          (nlsUpRightSeq α β row vTop0 j).2 ≠ 0 := by
        have ha : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
        rw [ha] at hd
        simpa [row, hv_prev, ha] using hd
      refine ⟨hdj, Prod.ext ?_ ?_⟩
      · have ha : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
        rw [ha] at hstep
        rw [hj0]
        simpa [nlsUpRightSeq, row, hv_prev] using hstep.1.symm
      · have ha : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
        rw [ha] at hstep
        rw [hj0, ha]
        simpa [nlsUpRightSeq, row, hv_prev] using hstep.2.symm
  have hleft : ∀ j : ℕ,
      (let vPrev := match j with | 0 => vTop0 | k + 1 => (nlsUpLeftSeq α β row vTop0 k).2
       1 + row (-((j + 1 : ℕ) : ℤ)) 0 * vPrev ≠ 0) ∧
      nlsUpLeftSeq α β row vTop0 j =
        (u (-((j + 1 : ℕ) : ℤ), m + 1) 0, u (-((j + 1 : ℕ) : ℤ), m + 1) 1) := by
    intro j
    induction j with
    | zero =>
      have hd0 : 1 + row (-1) 0 * vTop0 ≠ 0 := by
        simpa [row, vTop0] using hD (-1) m
      have hstep := nls_quadJet_stepUpLeft hαβ (hD (-1) m) (hu (-1) m)
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero, neg_add_cancel] at hstep
      exact ⟨hd0, Prod.ext hstep.1.symm hstep.2.symm⟩
    | succ j ih =>
      set i : ℤ := -((j + 2 : ℕ) : ℤ)
      have hi1 : i + 1 = -((j + 1 : ℕ) : ℤ) := by
        simp only [i, Nat.cast_add]; ring
      have hv_prev : (nlsUpLeftSeq α β row vTop0 j).2 = u (-((j + 1 : ℕ) : ℤ), m + 1) 1 :=
        congrArg Prod.snd ih.2
      have hdj : 1 + row i 0 * (nlsUpLeftSeq α β row vTop0 j).2 ≠ 0 := by
        rw [hv_prev, ← hi1]
        simpa [row] using hD i m
      have hstep := nls_quadJet_stepUpLeft hαβ (hD i m) (hu i m)
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero] at hstep
      rw [hi1] at hstep
      refine ⟨hdj, Prod.ext ?_ ?_⟩
      · simpa [nlsUpLeftSeq, row, i, hv_prev] using hstep.1.symm
      · simpa [nlsUpLeftSeq, row, i, hv_prev] using hstep.2.symm
  have hadm_up : IsRowUpAdmissible α β row vTop0 :=
    ⟨fun j ↦ (hright j).1, fun j ↦ (hleft j).1⟩
  refine ⟨hadm_up, ?_⟩
  ext n b
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    cases n with
    | zero =>
      fin_cases b
      · change nlsRowUp α β row vTop0 (0 : ℕ) 0 = u (0, m + 1) 0
        rw [nlsRowUp_right_zero]
        exact congrArg Prod.fst (hright 0).2
      · change nlsRowUp α β row vTop0 0 1 = u (0, m + 1) 1
        rw [nlsRowUp_zero_one]
    | succ k =>
      have hk0 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_cast
      fin_cases b
      · change nlsRowUp α β row vTop0 ((k + 1 : ℕ) : ℤ) 0 = u (((k + 1 : ℕ) : ℤ), m + 1) 0
        rw [nlsRowUp_right_zero]
        exact congrArg Prod.fst (hright (k + 1)).2
      · change nlsRowUp α β row vTop0 ((k + 1 : ℕ) : ℤ) 1 = u (((k + 1 : ℕ) : ℤ), m + 1) 1
        rw [hk0, nlsRowUp_right_one]
        exact congrArg Prod.snd (hright k).2
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    fin_cases b
    · simp only [nlsRowUp_left]
      exact congrArg Prod.fst (hleft j).2
    · simp only [nlsRowUp_left]
      exact congrArg Prod.snd (hleft j).2

private lemma nls_sol_rowDown_admissible_and_eq {α β : ℝ} (hαβ : α ≠ β)
    {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (m' : ℤ) :
    IsRowDownAdmissible α β (fun n ↦ u (n, m' + 1)) (u (0, m') 0) ∧
    nlsRowDown α β (fun n ↦ u (n, m' + 1)) (u (0, m') 0) = fun n ↦ u (n, m') := by
  set row := fun n : ℤ ↦ u (n, m' + 1)
  set uBot0 := u (0, m') 0
  have hright : ∀ k : ℕ,
      (let uPrev := match k with | 0 => uBot0 | j + 1 => (nlsDownRightSeq α β row uBot0 j).1
       1 + uPrev * row (k + 1) 1 ≠ 0) ∧
      nlsDownRightSeq α β row uBot0 k = (u ((k + 1 : ℕ), m') 0, u ((k + 1 : ℕ), m') 1) := by
    intro k
    induction k with
    | zero =>
      have hd0 : 1 + uBot0 * row 1 1 ≠ 0 := by
        simpa [row, uBot0] using hD 0 m'
      have hstep := nls_quadJet_stepDownRight hαβ (hD 0 m') (hu 0 m')
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero, zero_add] at hstep
      exact ⟨hd0, Prod.ext hstep.1.symm hstep.2.symm⟩
    | succ k ih =>
      have hk0 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_cast
      have hk1 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by norm_cast
      have hu_prev : (nlsDownRightSeq α β row uBot0 k).1 = u (((k + 1 : ℕ) : ℤ), m') 0 :=
        congrArg Prod.fst ih.2
      have hd := hD ((k : ℤ) + 1) m'
      have hstep := nls_quadJet_stepDownRight hαβ (hD ((k : ℤ) + 1) m') (hu ((k : ℤ) + 1) m')
      simp only [mem_nlsRegDomain_iff, quadSlice_apply, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one, add_zero] at hd hstep
      rw [hk1] at hd hstep
      have hdk : 1 + (nlsDownRightSeq α β row uBot0 k).1 * row (k + 2) 1 ≠ 0 := by
        rw [← hk0] at hd
        simpa [row, hu_prev] using hd
      refine ⟨hdk, Prod.ext ?_ ?_⟩
      · rw [← hk0] at hstep
        rw [hk2]
        simpa [nlsDownRightSeq, row, hu_prev, hk0] using hstep.1.symm
      · rw [← hk0] at hstep
        rw [hk2]
        simpa [nlsDownRightSeq, row, hu_prev, hk0] using hstep.2.symm
  have hleft : ∀ k : ℕ,
      (let uPrev := match k with | 0 => uBot0 | j + 1 => (nlsDownLeftSeq α β row uBot0 j).1
       nlsStepDownLeftDenom α β uPrev (row (-((k + 1 : ℕ) : ℤ)) 0) (row (-(k : ℤ)) 1) ≠ 0) ∧
      nlsDownLeftSeq α β row uBot0 k =
        (u (-((k + 1 : ℕ) : ℤ), m') 0, u (-(k : ℤ), m') 1) := by
    intro k
    induction k with
    | zero =>
      have hd0 : nlsStepDownLeftDenom α β uBot0 (row (-1) 0) (row 0 1) ≠ 0 := by
        simpa [row, uBot0] using nls_sol_downLeft_denom_ne_zero hαβ (hD (-1) m') (hu (-1) m')
      have hstep := nls_quadJet_stepDownLeft hαβ (hD (-1) m') (hu (-1) m')
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero, neg_add_cancel] at hstep
      exact ⟨hd0, Prod.ext hstep.1.symm hstep.2.symm⟩
    | succ k ih =>
      set i : ℤ := -((k + 2 : ℕ) : ℤ)
      have hi1 : i + 1 = -((k + 1 : ℕ) : ℤ) := by
        simp only [i, Nat.cast_add]; ring
      have hu_prev : (nlsDownLeftSeq α β row uBot0 k).1 = u (-((k + 1 : ℕ) : ℤ), m') 0 :=
        congrArg Prod.fst ih.2
      have hdk : nlsStepDownLeftDenom α β (nlsDownLeftSeq α β row uBot0 k).1
          (row (-((k + 2 : ℕ) : ℤ)) 0) (row (-((k + 1 : ℕ) : ℤ)) 1) ≠ 0 := by
        rw [hu_prev, ← hi1]
        simpa [row, i] using nls_sol_downLeft_denom_ne_zero hαβ (hD i m') (hu i m')
      have hstep := nls_quadJet_stepDownLeft hαβ (hD i m') (hu i m')
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero] at hstep
      rw [hi1] at hstep
      refine ⟨hdk, Prod.ext ?_ ?_⟩
      · simpa [nlsDownLeftSeq, row, i, hu_prev] using hstep.1.symm
      · simpa [nlsDownLeftSeq, row, i, hu_prev] using hstep.2.symm
  have hadm_down : IsRowDownAdmissible α β row uBot0 :=
    ⟨fun k ↦ (hright k).1, fun k ↦ (hleft k).1⟩
  refine ⟨hadm_down, ?_⟩
  ext n b
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    cases n with
    | zero =>
      fin_cases b
      · simp [nlsRowDown_zero_zero, uBot0]
      · change nlsRowDown α β row uBot0 0 1 = u (0, m') 1
        have h0 := (nlsRowDown_left_one α β row uBot0 0).symm
        have h1 : (nlsDownLeftSeq α β row uBot0 0).2 = u (0, m') 1 :=
          congrArg Prod.snd (hleft 0).2
        change nlsRowDown α β row uBot0 0 1 = (nlsDownLeftSeq α β row uBot0 0).2 at h0
        exact h0.trans h1
    | succ k =>
      have hk0 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_cast
      rw [hk0, nlsRowDown_right]
      fin_cases b
      · simpa [hk0] using congrArg Prod.fst (hright k).2
      · simpa [hk0] using congrArg Prod.snd (hright k).2
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    fin_cases b
    · change nlsRowDown α β row uBot0 (-((k + 1 : ℕ) : ℤ)) 0 = u (-((k + 1 : ℕ) : ℤ), m') 0
      rw [nlsRowDown_left_zero]
      exact congrArg Prod.fst (hleft k).2
    · change nlsRowDown α β row uBot0 (-((k + 1 : ℕ) : ℤ)) 1 = u (-((k + 1 : ℕ) : ℤ), m') 1
      rw [nlsRowDown_left_one]
      exact congrArg Prod.snd (hleft (k + 1)).2

/-- The cross-axis initial data extracted from the plane-wave solution `nlsSampleSol α β`
($\alpha \neq \beta$) satisfies `IsCrossAxesAdmissible` (Section 2.4.2). -/
theorem nlsSampleSol_crossAxes_admissible {α β : ℝ} (hαβ : α ≠ β) :
    IsCrossAxesAdmissible α β
      (fun n ↦ nlsSampleSol α β (n, 0))
      (fun m ↦ nlsSampleSol α β (0, (m : ℤ)) 1)
      (fun m ↦ nlsSampleSol α β (0, -(m : ℤ)) 0) := by
  set u := nlsSampleSol α β
  set uv0 := fun n : ℤ ↦ u (n, 0)
  set vPos := fun m : ℕ ↦ u (0, (m : ℤ)) 1
  set uNeg := fun m : ℕ ↦ u (0, -(m : ℤ)) 0
  have hup : ∀ m : ℕ,
      nlsRowsUp α β uv0 vPos m = (fun n ↦ u (n, (m : ℤ))) ∧
      IsRowUpAdmissible α β (nlsRowsUp α β uv0 vPos m) (vPos (m + 1)) := by
    intro m
    induction m with
    | zero =>
      have h0 : nlsRowsUp α β uv0 vPos 0 = fun n ↦ u (n, (0 : ℕ)) := rfl
      have hstep := nls_sol_rowUp_admissible_and_eq hαβ
        (nlsSampleSol_mem_regDomain hαβ) (nlsSampleSol_isQuadSolution hαβ) 0
      refine ⟨h0, ?_⟩
      simpa [h0, vPos] using hstep.1
    | succ m ih =>
      have hstep_m := nls_sol_rowUp_admissible_and_eq hαβ
        (nlsSampleSol_mem_regDomain hαβ) (nlsSampleSol_isQuadSolution hαβ) (m : ℤ)
      have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by norm_cast
      have hrow_m1 : nlsRowsUp α β uv0 vPos (m + 1) = fun n ↦ u (n, ((m + 1 : ℕ) : ℤ)) := by
        change nlsRowUp α β (nlsRowsUp α β uv0 vPos m) (vPos (m + 1)) = _
        rw [ih.1]
        have heq := hstep_m.2
        simp only [hm1] at heq
        exact heq
      have hstep_m1 := nls_sol_rowUp_admissible_and_eq hαβ
        (nlsSampleSol_mem_regDomain hαβ) (nlsSampleSol_isQuadSolution hαβ) ((m + 1 : ℕ) : ℤ)
      refine ⟨hrow_m1, ?_⟩
      have hm2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by norm_cast
      rw [hrow_m1]
      have hadm := hstep_m1.1
      simp only [hm2] at hadm
      exact hadm
  have hdown : ∀ m : ℕ,
      nlsRowsDown α β uv0 uNeg m = (fun n ↦ u (n, -(m : ℤ))) ∧
      IsRowDownAdmissible α β (nlsRowsDown α β uv0 uNeg m) (uNeg (m + 1)) := by
    intro m
    induction m with
    | zero =>
      have h0 : nlsRowsDown α β uv0 uNeg 0 = fun n ↦ u (n, -(0 : ℕ)) := rfl
      have hm1 : -((1 : ℕ) : ℤ) + 1 = 0 := by norm_num
      have hstep := nls_sol_rowDown_admissible_and_eq hαβ
        (nlsSampleSol_mem_regDomain hαβ) (nlsSampleSol_isQuadSolution hαβ) (-((1 : ℕ) : ℤ))
      refine ⟨h0, ?_⟩
      simpa [h0, uNeg, hm1] using hstep.1
    | succ m ih =>
      have hm1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by
        simp only [Nat.cast_add]; ring
      have hstep_m := nls_sol_rowDown_admissible_and_eq hαβ
        (nlsSampleSol_mem_regDomain hαβ) (nlsSampleSol_isQuadSolution hαβ) (-((m + 1 : ℕ) : ℤ))
      have hrow_m1 : nlsRowsDown α β uv0 uNeg (m + 1) = fun n ↦ u (n, -((m + 1 : ℕ) : ℤ)) := by
        change nlsRowDown α β (nlsRowsDown α β uv0 uNeg m) (uNeg (m + 1)) = _
        rw [ih.1]
        have heq := hstep_m.2
        simp only [hm1] at heq
        exact heq
      have hm2 : -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) := by
        simp only [Nat.cast_add]; ring
      have hstep_m1 := nls_sol_rowDown_admissible_and_eq hαβ
        (nlsSampleSol_mem_regDomain hαβ) (nlsSampleSol_isQuadSolution hαβ) (-((m + 2 : ℕ) : ℤ))
      refine ⟨hrow_m1, ?_⟩
      rw [hrow_m1]
      have hadm := hstep_m1.1
      simp only [hm2] at hadm
      exact hadm
  exact ⟨fun m ↦ (hup m).2, fun m ↦ (hdown m).2⟩

/-- Reconstructing `nlsSampleSol α β` ($\alpha \neq \beta$) from its cross-axis initial data via
`nlsCrossAxesBuild` recovers `nlsSampleSol α β` identically on $\mathbb{Z}^2$ (Section 2.4.2). -/
theorem nlsSampleSol_eq_crossAxesBuild {α β : ℝ} (hαβ : α ≠ β) :
    nlsCrossAxesBuild α β
      (fun n ↦ nlsSampleSol α β (n, 0))
      (fun m ↦ nlsSampleSol α β (0, (m : ℤ)) 1)
      (fun m ↦ nlsSampleSol α β (0, -(m : ℤ)) 0) =
    nlsSampleSol α β := by
  have hex := nls_crossAxes_ivp_exists hαβ
    (fun n ↦ nlsSampleSol α β (n, 0))
    (fun m ↦ nlsSampleSol α β (0, (m : ℤ)) 1)
    (fun m ↦ nlsSampleSol α β (0, -(m : ℤ)) 0)
    (by simp) (by simp) (nlsSampleSol_crossAxes_admissible hαβ)
  exact nls_crossAxes_ivp_unique hαβ hex.1 (nlsSampleSol_mem_regDomain hαβ)
    hex.2.1 (nlsSampleSol_isQuadSolution hαβ)
    hex.2.2.1 hex.2.2.2.1 hex.2.2.2.2

end SampleSolutionIVP

end Papers.arxiv_2209_00524
