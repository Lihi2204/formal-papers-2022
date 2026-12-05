module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.HodgeConstructions
public import PaperLib.Geometry.Manifold.ChartForm

/-!
# `(1 + n)`-Decomposed Formulae and Basic Properties of Galilean and Carrollian Hodge Stars

This module formalizes Section 3.1, Section 3.2, and the component derivations of Appendix A.2
of Fecko (2024):

1. **Unique `(1 + n)`-decomposition (`\eqref{alphadecomp}`)**: relative to an adapted frame
   `(e₀, e₁, …, eₙ)` and dual coframe `(e⁰, e¹, …, eⁿ)`, every `(k + 1)`-covector `α` decomposes
   uniquely as `α = e⁰ ∧ ŝ + r̂` into spatial forms `ŝ` (`contractTemporal e α`) and `r̂`
   (`spatialPart e α`).
2. **Spatial Euclidean Hodge star `spatialHodgeStarAt` (`*̂`) and main involution
   `spatialMainInvolution` (`η̂`)**:
   - `\eqref{hat*e^1e^n}`: `*̂(e¹ ∧ ⋯ ∧ eⁿ) = 1`.
   - `\eqref{*onalphawithlambdaGalhab}` and `\eqref{starGalilei1}`:
     `*_G(e⁰ ∧ ŝ + r̂) = e⁰ ∧ *̂ r̂` for `p < n + 1`, and `\eqref{*Galkabp=n+1_2}`:
     `*_G(e⁰ ∧ ω̂) = 1` for `p = n + 1`.
   - `\eqref{*onalphawithlambdaCarhab}` and `\eqref{starCarroll1}`:
     `*_C(e⁰ ∧ ŝ + r̂) = *̂ η̂ ŝ` for `p > 0`, and `\eqref{*Cartildekabp=0_2}`:
     `*_C(1) = e⁰ ∧ ω̂` for `p = 0`.
   - Exact coincidence and vanishing regimes of the `k`/`k̃`-based stars (`\eqref{*Galkabp<n}`–
     `\eqref{*Galkabp=n+1}`, `\eqref{*Cartildekabp=0}`–`\eqref{*Cartildekabp=2dots}`).
3. **Nilpotency, extremal squares, non-isomorphism, and kernels (Section 3.2)**:
   - `\eqref{iteratedvanishes}`: `*_G ∘ *_G = 0` and `*_C ∘ *_C = 0` for `0 < p < n + 1`.
   - Extremal degrees (`p = 0, n + 1`): `*_G ∘ *_G = id` and `*_C ∘ *_C = (-1)^n • id`.
   - Non-injectivity / non-isomorphism for `0 < p < n + 1` and exact kernel characterizations
     (`\eqref{starGalilei10}`, `\eqref{starCarroll10}`).
-/

public section

noncomputable section

open scoped Manifold Topology
open Module TauCeti

namespace Papers.arxiv_2206_09788

/-! ### 1. Levi-Civita Sign, `(1 + n)`-Decomposition, Spatial Hodge Star `*̂`, and `η̂` -/

section LeviCivita

/-- The `m`-dimensional Levi-Civita symbol `ε_{f₀ f₁ … f_{m-1}}` defined as the determinant of the
indicator matrix `(δ_{i, f_j})_{i, j}`. -/
def leviCivitaSign {m : ℕ} (f : Fin m → Fin m) : ℝ :=
  (Matrix.of fun i j : Fin m ↦ if f j = i then (1 : ℝ) else 0).det

theorem leviCivitaSign_def {m : ℕ} (f : Fin m → Fin m) :
    leviCivitaSign f = (Matrix.of fun i j : Fin m ↦ if f j = i then (1 : ℝ) else 0).det :=
  leviCivitaSign.eq_def f

@[simp]
theorem leviCivitaSign_id {m : ℕ} : leviCivitaSign (id : Fin m → Fin m) = 1 := by
  have hmat : (Matrix.of fun i j : Fin m ↦ if j = i then (1 : ℝ) else 0) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by ext i j; simp [Matrix.one_apply, eq_comm]
  rw [leviCivitaSign]; simp only [id_eq]; rw [hmat, Matrix.det_one]

theorem leviCivitaSign_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    leviCivitaSign σ = (Equiv.Perm.sign σ : ℝ) := by
  rw [leviCivitaSign, Matrix.det_apply, Finset.sum_eq_single σ]
  · simp [Units.smul_def]
  · intro τ _ hτσ
    have hex : ∃ j : Fin m, σ j ≠ τ j := by
      by_contra! hall; exact hτσ (Equiv.ext fun j ↦ (hall j).symm)
    obtain ⟨j, hj⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj),
      smul_zero]
  · intro hσ; exact absurd (Finset.mem_univ σ) hσ

theorem leviCivitaSign_of_not_injective {m : ℕ} {f : Fin m → Fin m}
    (hf : ¬ Function.Injective f) : leviCivitaSign f = 0 := by
  rw [Function.Injective] at hf; push Not at hf
  obtain ⟨j₁, j₂, hfeq, hjne⟩ := hf
  rw [leviCivitaSign]
  exact Matrix.det_zero_of_column_eq hjne fun i ↦ by simp [Matrix.of_apply, hfeq]

theorem leviCivitaSign_comp_perm {m : ℕ} (f : Fin m → Fin m) (σ : Equiv.Perm (Fin m)) :
    leviCivitaSign (f ∘ σ) = (Equiv.Perm.sign σ : ℝ) * leviCivitaSign f := by
  rw [leviCivitaSign, leviCivitaSign]
  have hsub : (Matrix.of fun i j : Fin m ↦ if f (σ j) = i then (1 : ℝ) else 0) =
      (Matrix.of fun i j : Fin m ↦ if f j = i then (1 : ℝ) else 0).submatrix id σ := rfl
  change (Matrix.of fun i j : Fin m ↦ if f (σ j) = i then (1 : ℝ) else 0).det = _
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose]

theorem leviCivitaSign_perm_comp {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin m) :
    leviCivitaSign (σ ∘ f) = (Equiv.Perm.sign σ : ℝ) * leviCivitaSign f := by
  rw [leviCivitaSign, leviCivitaSign]
  have hsub : (Matrix.of fun i j : Fin m ↦ if σ (f j) = i then (1 : ℝ) else 0) =
      (Matrix.of fun i j : Fin m ↦ if f j = i then (1 : ℝ) else 0).submatrix σ.symm id := by
    ext i j; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    by_cases h : f j = σ.symm i
    · simp [h]
    · have h' : σ (f j) ≠ i := fun h1 ↦ h ((Equiv.eq_symm_apply σ).mpr h1)
      simp [h, h']
  change (Matrix.of fun i j : Fin m ↦ if σ (f j) = i then (1 : ℝ) else 0).det = _
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_symm]

theorem leviCivitaSign_cons_zero {n : ℕ} (f : Fin n → Fin n) :
    leviCivitaSign (Fin.cons 0 (Fin.succ ∘ f)) = leviCivitaSign f := by
  let g : Fin (n + 1) → Fin (n + 1) := Fin.cons 0 (Fin.succ ∘ f)
  change leviCivitaSign g = leviCivitaSign f
  rw [leviCivitaSign, Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · have h00 : (Matrix.of fun i j : Fin (n + 1) ↦ if g j = i then (1 : ℝ) else 0) 0 0 = 1 := by
      simp [g]
    have hsub : ((Matrix.of fun i j : Fin (n + 1) ↦ if g j = i then (1 : ℝ) else 0).submatrix
        Fin.succ Fin.succ) = (Matrix.of fun i j : Fin n ↦ if f j = i then (1 : ℝ) else 0) := by
      ext i j; simp [g, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_inj]
    simp [h00, hsub, leviCivitaSign]
  · intro j _ hj0
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
    have h0j : (Matrix.of fun i l : Fin (n + 1) ↦ if g l = i then (1 : ℝ) else 0) 0 k.succ = 0 := by
      simp [g, Fin.succ_ne_zero]
    rw [h0j, mul_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma val_append_eq_dite {a b c : ℕ} (f : Fin a → Fin c) (g : Fin b → Fin c)
    (k : Fin (a + b)) :
    (Fin.append f g k).val =
      if h : k.val < a then (f ⟨k.val, h⟩).val else (g ⟨k.val - a, by omega⟩).val := by
  split_ifs with h
  · have hk : k = Fin.castAdd b ⟨k.val, h⟩ := Fin.ext rfl
    conv_lhs => rw [hk]
    rw [Fin.append_left]
  · have hk : k = Fin.natAdd a ⟨k.val - a, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [hk]
    rw [Fin.append_right]

private lemma val_cons_zero_succ {m r : ℕ} (f : Fin m → Fin r) (k : Fin (m + 1)) :
    ((Fin.cons (0 : Fin (r + 1)) (Fin.succ ∘ f) : Fin (m + 1) → Fin (r + 1)) k).val =
      if h : k.val = 0 then 0 else (f ⟨k.val - 1, by have := k.isLt; omega⟩).val + 1 := by
  refine Fin.cases (by simp) (fun i ↦ ?_) k
  have hk : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
  simp

/-- Conjugating a map `Fin m₂ → Fin m₂` by an equivalence `Fin m₁ ≃ Fin m₂` preserves
`leviCivitaSign`. -/
theorem leviCivitaSign_conj_equiv {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) (f : Fin m₂ → Fin m₂) :
    leviCivitaSign (e.symm ∘ f ∘ e) = leviCivitaSign f := by
  rw [leviCivitaSign, leviCivitaSign]
  have hsub : (Matrix.of fun i j : Fin m₁ ↦ if (e.symm ∘ f ∘ e) j = i then (1 : ℝ) else 0) =
      (Matrix.of fun i j : Fin m₂ ↦ if f j = i then (1 : ℝ) else 0).submatrix e e := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_eq]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- Moving `0` past `p` spatial indices multiplies the Levi-Civita symbol by `(-1)^p`
(`\eqref{*onhatrGalhab}`). -/
theorem leviCivitaSign_append_zero_mid : ∀ {p q : ℕ} (c : Fin p → Fin (p + q))
    (d : Fin q → Fin (p + q)),
    leviCivitaSign
        (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘ finCongr (by omega)) =
      (-1 : ℝ) ^ p * leviCivitaSign (Fin.cons 0 (Fin.succ ∘ (Fin.append c d)))
  | 0, q, c, d => by
    have heq : Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘ finCongr (by omega) =
        Fin.cons 0 (Fin.succ ∘ (Fin.append c d)) := by
      funext idx; apply Fin.ext
      simp [val_append_eq_dite, val_cons_zero_succ]
    rw [heq, pow_zero, one_mul]
  | m + 1, q, c, d => by
    let c' : Fin m → Fin (m + (q + 1)) := fun i ↦ finCongr (by omega) (c i.castSucc)
    let d' : Fin (q + 1) → Fin (m + (q + 1)) :=
      Fin.cons (finCongr (by omega) (c (Fin.last m))) (fun j ↦ finCongr (by omega) (d j))
    let sw : Equiv.Perm (Fin (m + 1 + q + 1)) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩
    let eqv : Fin (m + 1 + q + 1) ≃ Fin (m + (q + 1) + 1) := finCongr (by omega)
    have hswap_eq :
        (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
            finCongr (by omega : m + 1 + q + 1 = m + 1 + (q + 1))) ∘ sw =
          eqv.symm ∘
            (Fin.append (Fin.succ ∘ c') (Fin.cons 0 (Fin.succ ∘ d')) ∘
              finCongr (by omega : m + (q + 1) + 1 = m + (q + 1 + 1))) ∘ eqv := by
      funext idx; apply Fin.ext
      simp only [Function.comp_apply, eqv, finCongr_apply, finCongr_symm, Fin.val_cast,
        val_append_eq_dite]
      by_cases hm : idx = ⟨m, by omega⟩
      · have hsw : (sw idx).val = m + 1 := by simp [sw, hm, Equiv.swap_apply_left]
        have hidx : idx.val = m := congrArg Fin.val hm
        split_ifs <;> try omega
        simp [hsw, hidx]
      · by_cases hm1 : idx = ⟨m + 1, by omega⟩
        · have hsw : (sw idx).val = m := by simp [sw, hm1, Equiv.swap_apply_right]
          have hidx : idx.val = m + 1 := congrArg Fin.val hm1
          split_ifs <;> try omega
          simp only [val_cons_zero_succ, hidx]
          split_ifs <;> try omega
          have hzero : (⟨m + 1 - m - 1, by omega⟩ : Fin (q + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [hzero]; simp only [d', Fin.cons_zero, finCongr_apply, Fin.val_cast, Fin.last]
          exact congrArg (fun t ↦ (c t).val + 1) (Fin.ext (by dsimp; omega))
        · have hsw : sw idx = idx := Equiv.swap_apply_of_ne_of_ne hm hm1
          have hne1 : idx.val ≠ m := fun h ↦ hm (Fin.ext h)
          have hne2 : idx.val ≠ m + 1 := fun h ↦ hm1 (Fin.ext h)
          rw [hsw]
          by_cases hlt : idx.val < m
          · rw [dite_eq_left (by omega), dite_eq_left hlt]
            exact congrArg (fun t ↦ (c t).val + 1) (Fin.ext rfl)
          · have hge1 : ¬idx.val < m + 1 := by omega
            have hge2 : ¬idx.val < m := by omega
            rw [dite_eq_right hge1, dite_eq_right hge2]; simp only [val_cons_zero_succ]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            have hnz : (⟨idx.val - m - 1, by omega⟩ : Fin (q + 1)) ≠ 0 :=
              fun h ↦ hne2 (by have := congrArg Fin.val h; dsimp at this; omega)
            obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hnz
            rw [← hr]; simp only [d', Fin.cons_succ, finCongr_apply, Fin.val_cast]
            have hrval := congrArg Fin.val hr; simp only [Fin.val_succ] at hrval
            exact congrArg (fun t ↦ (d t).val + 1) (Fin.ext (by dsimp; omega))
    have hcons_eq : eqv.symm ∘ Fin.cons 0 (Fin.succ ∘ Fin.append c' d') ∘ eqv =
        Fin.cons 0 (Fin.succ ∘ Fin.append c d) := by
      funext j; apply Fin.ext
      simp only [Function.comp_apply, eqv, finCongr_apply, finCongr_symm, Fin.val_cast,
        val_cons_zero_succ]
      by_cases hj : j.val = 0
      · rw [dite_eq_left hj, dite_eq_left hj]
      · rw [dite_eq_right hj, dite_eq_right hj]; simp only [val_append_eq_dite]
        by_cases hjm1 : j.val - 1 < m
        · rw [dite_eq_left hjm1, dite_eq_left (by omega)]
          exact congrArg (fun t ↦ (c t).val + 1) (Fin.ext rfl)
        · by_cases hjm : j.val - 1 = m
          · rw [dite_eq_right hjm1, dite_eq_left (by omega)]
            have h0 : (⟨j.val - 1 - m, by omega⟩ : Fin (q + 1)) = 0 := Fin.ext (by dsimp; omega)
            rw [h0]; simp only [d', Fin.cons_zero, finCongr_apply, Fin.val_cast, Fin.last]
            exact congrArg (fun t ↦ (c t).val + 1) (Fin.ext (by dsimp; omega))
          · rw [dite_eq_right hjm1, dite_eq_right (by omega)]
            have hnz : (⟨j.val - 1 - m, by omega⟩ : Fin (q + 1)) ≠ 0 :=
              fun h ↦ hjm (by have := congrArg Fin.val h; dsimp at this; omega)
            obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hnz
            rw [← hr]; simp only [d', Fin.cons_succ, finCongr_apply, Fin.val_cast]
            have hrval := congrArg Fin.val hr; simp only [Fin.val_succ] at hrval
            exact congrArg (fun t ↦ (d t).val + 1) (Fin.ext (by dsimp; omega))
    have hne : (⟨m, by omega⟩ : Fin (m + 1 + q + 1)) ≠ ⟨m + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsw_lhs := congrArg leviCivitaSign hswap_eq
    rw [leviCivitaSign_comp_perm, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul, leviCivitaSign_conj_equiv] at hsw_lhs
    have hcons_inv : leviCivitaSign (Fin.cons 0 (Fin.succ ∘ Fin.append c' d')) =
        leviCivitaSign (Fin.cons 0 (Fin.succ ∘ Fin.append c d)) := by
      rw [← hcons_eq, leviCivitaSign_conj_equiv]
    rw [leviCivitaSign_append_zero_mid c' d', hcons_inv] at hsw_lhs
    have hmul := congrArg (fun x : ℝ ↦ (-1 : ℝ) * x) hsw_lhs
    rw [← mul_assoc, neg_one_mul, neg_neg] at hmul; rw [hmul, pow_succ]; ring

end LeviCivita

/-! ### 2. `(1 + n)`-Decomposition, Spatial Hodge Star `*̂`, and Main Involution `η̂` -/

section SpatialDecomposition

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V]

/-- Interior contraction `ι_{e₀} α` of a `(k + 1)`-form `α` with the temporal basis vector `e 0`. -/
def contractTemporal {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap (α.toAlternatingMap.curryLeft (e 0))

@[simp]
theorem contractTemporal_apply {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (v : Fin k → V) :
    contractTemporal e α v = α (Fin.cons (e 0) v) := by
  rw [contractTemporal, AlternatingMap.coe_toContinuousAlternatingMap]
  rfl

/-- A `p`-covector `α` is *spatial* relative to `e = (e₀, e₁, …, eₙ)` (`\eqref{alphadecomp}`) if
it vanishes whenever any slot equals `e₀`. -/
def IsSpatialForm {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) : Prop :=
  ∀ (v : Fin p → V) (idx : Fin p), v idx = e 0 → α v = 0

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- A spatial form vanishes whenever any argument equals `e 0`. -/
theorem isSpatialForm_apply_zero {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {α : V [⋀^Fin p]→L[ℝ] ℝ} (hα : IsSpatialForm e α) (v : Fin p → V) (idx : Fin p)
    (hv : v idx = e 0) : α v = 0 :=
  hα v idx hv

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- Every `0`-form is trivially spatial. -/
theorem isSpatialForm_zero_deg {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin 0]→L[ℝ] ℝ) : IsSpatialForm e α :=
  fun _ idx _ ↦ idx.elim0

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The zero form is spatial. -/
@[simp]
theorem isSpatialForm_zero {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V) :
    IsSpatialForm e (0 : V [⋀^Fin p]→L[ℝ] ℝ) :=
  fun _ _ _ ↦ rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The sum of two spatial forms is spatial. -/
theorem isSpatialForm_add {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {α β : V [⋀^Fin p]→L[ℝ] ℝ} (hα : IsSpatialForm e α) (hβ : IsSpatialForm e β) :
    IsSpatialForm e (α + β) :=
  fun v idx hv ↦ by simp [hα v idx hv, hβ v idx hv]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- A scalar multiple of a spatial form is spatial. -/
theorem isSpatialForm_smul {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (c : ℝ)
    {β : V [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSpatialForm e β) :
    IsSpatialForm e (c • β) :=
  fun v idx hv ↦ by simp [hβ v idx hv]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The negation of a spatial form is spatial. -/
theorem isSpatialForm_neg {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {β : V [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSpatialForm e β) :
    IsSpatialForm e (-β) :=
  fun v idx hv ↦ by simp [hβ v idx hv]

/-- The temporal contraction `contractTemporal e α` is always spatial. -/
theorem isSpatialForm_contractTemporal {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    IsSpatialForm e (contractTemporal e α) := by
  intro v idx hv; rw [contractTemporal_apply]
  refine α.map_eq_zero_of_eq (Fin.cons (e 0) v) (i := 0) (j := idx.succ) ?_
    (Fin.succ_ne_zero idx).symm
  simp [hv]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
private lemma cam_eq_neg_one_pow_cons {k : ℕ} (β : V [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (v : Fin (k + 1) → V) (idx : Fin (k + 1)) :
    β v = (-1 : ℝ) ^ (idx : ℕ) * β (Fin.cons (v idx) (idx.removeNth v)) := by
  induction idx using Fin.inductionOn generalizing v with
  | zero =>
    have hv : Fin.cons (v 0) ((0 : Fin (k + 1)).removeNth v) = v :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [hv]; simp
  | succ i ih =>
    let w : Fin (k + 1) → V := v ∘ Equiv.swap i.castSucc i.succ
    have hperm := β.map_perm v (Equiv.swap i.castSucc i.succ)
    rw [Equiv.Perm.sign_swap (Fin.ne_of_lt Fin.castSucc_lt_succ), Units.smul_def, zsmul_eq_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm
    have hswap : β v = -β w := by
      have hw : β w = -β v := hperm
      rw [hw, neg_neg]
    have hrem : i.castSucc.removeNth w = i.succ.removeNth v := by
      funext r
      rcases lt_trichotomy r i with hlt | rfl | hgt
      · have hlt1 : r.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        have hlt2 : r.castSucc < i.succ := lt_trans hlt1 Fin.castSucc_lt_succ
        simp [Fin.removeNth, w, Fin.succAbove_of_castSucc_lt _ _ hlt1,
          Fin.succAbove_of_castSucc_lt _ _ hlt2,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt hlt1) (Fin.ne_of_lt hlt2)]
      · simp [Fin.removeNth, w, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self,
          Equiv.swap_apply_right]
      · have hle1 : i.succ ≤ r.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        have hle2 : i.castSucc ≤ r.castSucc := le_trans (le_of_lt Fin.castSucc_lt_succ) hle1
        have hne1 : r.succ ≠ i.castSucc :=
          Fin.ne_of_gt (lt_of_le_of_lt hle2 Fin.castSucc_lt_succ)
        have hne2 : r.succ ≠ i.succ := Fin.ne_of_gt (lt_of_le_of_lt hle1 Fin.castSucc_lt_succ)
        simp [Fin.removeNth, w, Fin.succAbove_of_le_castSucc _ _ hle2,
          Fin.succAbove_of_le_castSucc _ _ hle1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hval : w i.castSucc = v i.succ := by simp [w, Equiv.swap_apply_left]
    rw [hswap, ih w, hval, hrem]; simp [pow_succ]

/-- A `(k + 1)`-form whose temporal contraction vanishes is spatial. -/
theorem isSpatialForm_of_contractTemporal_eq_zero {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (h : contractTemporal e α = 0) : IsSpatialForm e α := by
  intro v idx hv
  rw [cam_eq_neg_one_pow_cons α v idx, hv, ← contractTemporal_apply e α, h]
  simp

/-- Elementary spatial basis `k`-form `e^{c₀.succ} ∧ ⋯ ∧ e^{c_{k-1}.succ}` (`c : Fin k → Fin n`). -/
def spatialBasisWedge {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (c : Fin k → Fin n) :
    V [⋀^Fin k]→L[ℝ] ℝ :=
  basisCovectorWedge e (Fin.succ ∘ c)

theorem spatialBasisWedge_def {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (c : Fin k → Fin n) :
    spatialBasisWedge e c = basisCovectorWedge e (Fin.succ ∘ c) :=
  spatialBasisWedge.eq_def e c

/-- Every `spatialBasisWedge e c` is spatial. -/
theorem isSpatialForm_spatialBasisWedge {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (c : Fin k → Fin n) : IsSpatialForm e (spatialBasisWedge e c) := by
  intro v idx hv
  rw [spatialBasisWedge, basisCovectorWedge_apply]
  refine Matrix.det_eq_zero_of_column_eq_zero idx fun r ↦ ?_
  simp [Matrix.of_apply, hv, Basis.repr_self, Fin.succ_ne_zero]

/-- Expansion of any spatial `k`-form `α` in terms of `spatialBasisWedge e c`. -/
theorem eq_sum_spatialBasisWedge {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {α : V [⋀^Fin k]→L[ℝ] ℝ} (hα : IsSpatialForm e α) :
    α = ((Nat.factorial k : ℝ)⁻¹) •
      ∑ c : Fin k → Fin n, α (e ∘ Fin.succ ∘ c) • spatialBasisWedge e c := by
  conv_lhs => rw [eq_sum_basisCovectorWedge e α]
  congr 1
  let S : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.image (fun c : Fin k → Fin n ↦ Fin.succ ∘ c)
  have hsub : (∑ a : Fin k → Fin (n + 1), α (e ∘ a) • basisCovectorWedge e a) =
      ∑ a ∈ S, α (e ∘ a) • basisCovectorWedge e a := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    have hex0 : ∃ r : Fin k, a r = 0 := by
      by_contra! hne0
      apply haS
      rw [Finset.mem_image]
      exact ⟨fun r ↦ (a r).pred (hne0 r), Finset.mem_univ _, funext fun r ↦ by simp⟩
    obtain ⟨r, hr⟩ := hex0
    rw [hα (e ∘ a) r (by simp [hr]), zero_smul]
  rw [hsub, Finset.sum_image]
  · rfl
  · intro c₁ _ c₂ _ h
    exact funext fun r ↦ Fin.succ_injective n (congrFun h r)

/-- Canonical spatial volume `n`-form `ω̂ := e¹ ∧ e² ∧ ⋯ ∧ eⁿ` (`\eqref{defhatomega}`). -/
def spatialVolumeForm {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) : V [⋀^Fin n]→L[ℝ] ℝ :=
  spatialBasisWedge e id

theorem spatialVolumeForm_def {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) :
    spatialVolumeForm e = spatialBasisWedge e id :=
  spatialVolumeForm.eq_def e

/-- The main involution (automorphism) `η̂(β) = (-1)^p • β` on `p`-forms
(`\eqref{starondecompalphaMink}`). -/
def spatialMainInvolution {p : ℕ} (β : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin p]→L[ℝ] ℝ :=
  ((-1 : ℝ) ^ p) • β

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
theorem spatialMainInvolution_def {p : ℕ} (β : V [⋀^Fin p]→L[ℝ] ℝ) :
    spatialMainInvolution β = ((-1 : ℝ) ^ p) • β :=
  spatialMainInvolution.eq_def β

/-- The `n`-dimensional Euclidean Hodge star `*̂` relative to the spatial frame `(e₁, …, eₙ)`
(`\eqref{starGalilei1}`, `\eqref{starCarroll1}`). -/
def spatialHodgeStarAt {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (hpq : p + q = n)
    (β : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin q]→L[ℝ] ℝ :=
  (((Nat.factorial p * Nat.factorial q : ℝ))⁻¹) •
    ∑ c : Fin p → Fin n, ∑ d : Fin q → Fin n,
      (β (e ∘ Fin.succ ∘ c) * leviCivitaSign (Fin.append c d ∘ finCongr hpq.symm)) •
        spatialBasisWedge e d

theorem spatialHodgeStarAt_def {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (hpq : p + q = n)
    (β : V [⋀^Fin p]→L[ℝ] ℝ) :
    spatialHodgeStarAt e hpq β =
      (((Nat.factorial p * Nat.factorial q : ℝ))⁻¹) •
        ∑ c : Fin p → Fin n, ∑ d : Fin q → Fin n,
          (β (e ∘ Fin.succ ∘ c) * leviCivitaSign (Fin.append c d ∘ finCongr hpq.symm)) •
            spatialBasisWedge e d :=
  spatialHodgeStarAt.eq_def e hpq β

/-- The image of `spatialHodgeStarAt` is always spatial. -/
theorem isSpatialForm_spatialHodgeStarAt {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n) (β : V [⋀^Fin p]→L[ℝ] ℝ) :
    IsSpatialForm e (spatialHodgeStarAt e hpq β) := by
  intro v idx hv
  simp only [spatialHodgeStarAt, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero, mul_zero]
  intro c _
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [isSpatialForm_spatialBasisWedge e d v idx hv, mul_zero]

@[simp]
theorem spatialHodgeStarAt_zero {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (hpq : p + q = n) :
    spatialHodgeStarAt e hpq (0 : V [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  ext v; simp [spatialHodgeStarAt]

theorem spatialHodgeStarAt_add {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (hpq : p + q = n)
    (β₁ β₂ : V [⋀^Fin p]→L[ℝ] ℝ) :
    spatialHodgeStarAt e hpq (β₁ + β₂) =
      spatialHodgeStarAt e hpq β₁ + spatialHodgeStarAt e hpq β₂ := by
  ext v
  simp only [spatialHodgeStarAt, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, mul_add]

theorem spatialHodgeStarAt_smul {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (hpq : p + q = n)
    (r : ℝ) (β : V [⋀^Fin p]→L[ℝ] ℝ) :
    spatialHodgeStarAt e hpq (r • β) = r • spatialHodgeStarAt e hpq β := by
  ext v
  simp only [spatialHodgeStarAt, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

@[simp]
theorem spatialHodgeStarAt_neg {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (hpq : p + q = n)
    (β : V [⋀^Fin p]→L[ℝ] ℝ) :
    spatialHodgeStarAt e hpq (-β) = -spatialHodgeStarAt e hpq β := by
  calc
    spatialHodgeStarAt e hpq (-β) = spatialHodgeStarAt e hpq ((-1 : ℝ) • β) := by
      rw [neg_one_smul]
    _ = (-1 : ℝ) • spatialHodgeStarAt e hpq β := spatialHodgeStarAt_smul e hpq (-1) β
    _ = -spatialHodgeStarAt e hpq β := neg_one_smul ℝ _

end SpatialDecomposition

section SpatialDecompositionWedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Evaluating `e⁰ ∧ ŝ` on `(e₀, v₁, …, v_k)` returns `ŝ(v₁, …, v_k)` whenever `ŝ` is spatial. -/
theorem wedgeCovector_cons_zero {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {sHat : V [⋀^Fin k]→L[ℝ] ℝ} (hs : IsSpatialForm e sHat) (v : Fin k → V) :
    ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat (Fin.cons (e 0) v) =
      sHat v := by
  let w : Fin (k + 1) → V := Fin.cons (e 0) v
  change ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat w = sHat v
  rw [ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, smul_eq_mul]
  have h0 : (-1 : ℝ) ^ (0 : ℕ) * (continuousDualBasis e 0 (w 0) *
      sHat ((0 : Fin (k + 1)).removeNth w)) = sHat v := by
    have hrem : (0 : Fin (k + 1)).removeNth w = v := funext fun _ ↦ rfl
    rw [hrem]; simp [w, Basis.repr_self]
  have hrest : ∑ i : Fin k, (-1 : ℝ) ^ (i.succ : ℕ) *
      (continuousDualBasis e 0 (w i.succ) * sHat (i.succ.removeNth w)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let z0 : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hsucc : i.succ.succAbove z0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [z0, Fin.lt_def])]; rfl
    rw [hs _ z0 (by simp [w, Fin.removeNth, hsucc]), mul_zero, mul_zero]
  rw [h0, hrest, add_zero]

/-- The spatial component `r̂ := α - e⁰ ∧ contractTemporal e α` of a `(k + 1)`-form `α`
(`\eqref{alphadecomp}`). -/
def spatialPart {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) : V [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  α - ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (contractTemporal e α)

theorem spatialPart_def {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    spatialPart e α =
      α - ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (contractTemporal e α) :=
  spatialPart.eq_def e α

/-- `spatialPart e α` is spatial. -/
theorem isSpatialForm_spatialPart {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    IsSpatialForm e (spatialPart e α) := by
  intro v idx hv
  have hperm := cam_eq_neg_one_pow_cons α v idx
  have hperm_w := cam_eq_neg_one_pow_cons
    (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (contractTemporal e α)) v idx
  rw [hv] at hperm hperm_w
  simp only [spatialPart, ContinuousAlternatingMap.sub_apply, hperm, hperm_w,
    wedgeCovector_cons_zero _ (isSpatialForm_contractTemporal e α), contractTemporal_apply,
    sub_self]

/-- Canonical `(1 + n)`-decomposition `\eqref{alphadecomp}`: `α = e⁰ ∧ ŝ + r̂`. -/
theorem spatial_decomposition {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    α = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
      (contractTemporal e α) + spatialPart e α := by
  simp [spatialPart]

/-- Uniqueness of the `(1 + n)`-decomposition `\eqref{alphadecomp}`: if `α = e⁰ ∧ ŝ + r̂` with
`ŝ` and `r̂` both spatial, then `ŝ = contractTemporal e α` and `r̂ = spatialPart e α`. -/
theorem spatial_decomposition_unique {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ} {sHat : V [⋀^Fin k]→L[ℝ] ℝ}
    {rHat : V [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    sHat = contractTemporal e α ∧ rHat = spatialPart e α := by
  have hs_eq : sHat = contractTemporal e α := by
    ext v; rw [contractTemporal_apply, hα, ContinuousAlternatingMap.add_apply,
      wedgeCovector_cons_zero e hs, hr _ 0 rfl, add_zero]
  refine ⟨hs_eq, ?_⟩
  subst hs_eq; conv_rhs => rw [spatialPart]; arg 1; rw [hα]
  rw [add_sub_cancel_left]

end SpatialDecompositionWedge

end Papers.arxiv_2206_09788
