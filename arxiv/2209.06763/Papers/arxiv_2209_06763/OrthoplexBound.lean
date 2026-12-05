module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Welch Bounds and
   p-adic Zauner Conjecture", arXiv:2209.06763, https://arxiv.org/abs/2209.06763, DOI:
   https://doi.org/10.1134/S207004662403004X. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06763.BukhCoxBound

/-!
# Orthoplex / Rankin Bound

Formalization of the Orthoplex / Rankin bound (Theorem 3.6(ii) of K. Mahesh Krishna, *"p-adic
Welch Bounds and p-adic Zauner Conjecture"*, `arXiv:2209.06763`) over `ℝ` or `ℂ`: whenever
`n > gerzonBound d 𝕜`, any `n` unit vectors `τ₁, …, τₙ ∈ 𝕜^d` satisfy
`max_{j ≠ k} ‖⟪τ_j, τ_k⟫‖ ≥ 1 / √d`.

## Main declarations

- `Papers.«arxiv-2209.06763».orthoplex_bound`: Orthoplex / Rankin bound for `n > gerzonBound d 𝕜`.

## Source correspondence

- `P-ADIC_WELCH.tex`:
  - Theorem 3.6(ii) (`\label{LEVENSTEINBOUND}`): `Papers.«arxiv-2209.06763».orthoplex_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2209_06763

section OrthoplexBound

private lemma card_le_finrank_add_one_of_neg_inner :
    ∀ (D m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E],
      Module.finrank ℝ E = D →
      ∀ v : Fin m → E,
      (∀ i : Fin m, v i ≠ 0) →
      (∀ i j : Fin m, i ≠ j → inner ℝ (v i) (v j) < 0) →
      m ≤ D + 1
  | D, 0, _, _, _, _, _, _, _, _ => by omega
  | D, 1, _, _, _, _, _, _, _, _ => by omega
  | 0, m + 2, E, _, _, _, hD, v, hv0, _ => by
      have : Subsingleton E := Module.finrank_zero_iff.mp hD
      exact False.elim (hv0 0 (Subsingleton.elim (v 0) 0))
  | D + 1, m + 2, E, _, _, _, hD, v, hv0, hneg => by
      let W : Submodule ℝ E := (ℝ ∙ v 0)ᗮ
      have hspan : Module.finrank ℝ (ℝ ∙ v 0) = 1 :=
        finrank_span_singleton (hv0 0)
      have hdim_sum : Module.finrank ℝ (ℝ ∙ v 0) + Module.finrank ℝ W = Module.finrank ℝ E :=
        Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v 0)
      have hdimW : Module.finrank ℝ W = D := by omega
      let c : Fin (m + 1) → ℝ := fun i ↦ inner ℝ (v 0) (v i.succ) / ‖v 0‖ ^ 2
      have hv0_norm_sq : 0 < ‖v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hv0 0))
      have hc_neg : ∀ i : Fin (m + 1), c i < 0 := fun i ↦
        div_neg_of_neg_of_pos (hneg 0 i.succ (Fin.succ_ne_zero i).symm) hv0_norm_sq
      let w0 : Fin (m + 1) → E := fun i ↦ v i.succ - c i • v 0
      have hw0_mem : ∀ i : Fin (m + 1), w0 i ∈ W := fun i ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        dsimp [w0, c]
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply,
          star_trivial]
        have h00 : ‖v 0‖ ^ 2 ≠ 0 := hv0_norm_sq.ne'
        rw [div_mul_cancel₀ _ h00, real_inner_comm, sub_self]
      let w : Fin (m + 1) → W := fun i ↦ ⟨w0 i, hw0_mem i⟩
      have hw_neg : ∀ i j : Fin (m + 1), i ≠ j → inner ℝ (w i) (w j) < 0 := fun i j hij ↦ by
        have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
        have hortho : inner ℝ (v 0) (w0 j) = 0 := by
          rw [real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hw0_mem j)
        have heq : inner ℝ (w i) (w j) =
            inner ℝ (v i.succ) (v j.succ) - c j * inner ℝ (v i.succ) (v 0) := by
          change inner ℝ (w0 i) (w0 j) = _
          have h0w : inner ℝ (v 0) (v j.succ - c j • v 0) = 0 := hortho
          dsimp [w0]
          rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
            h0w, mul_zero, sub_zero, inner_sub_right, inner_smul_right]
        have hpos : 0 < c j * inner ℝ (v i.succ) (v 0) :=
          mul_pos_of_neg_of_neg (hc_neg j) (hneg i.succ 0 (Fin.succ_ne_zero i))
        have hlt := hneg i.succ j.succ hij'
        linarith
      by_cases hm0 : m = 0
      · subst hm0; omega
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hw_nz : ∀ i : Fin (m + 1), w i ≠ 0 := fun i hwi ↦ by
          have hne : ∃ j : Fin (m + 1), i ≠ j := by
            by_cases hi : i = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hi, Fin.ext_iff] at h⟩
            · exact ⟨⟨0, by omega⟩, hi⟩
          obtain ⟨j, hij⟩ := hne
          have hlt := hw_neg i j hij
          rw [hwi, inner_zero_left] at hlt
          exact lt_irrefl 0 hlt
        have ih := card_le_finrank_add_one_of_neg_inner D (m + 1) W hdimW w hw_nz hw_neg
        omega

private lemma card_upperTri_fin (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  classical
  let s1 : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let s2 : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hunion : s1 ∪ s2 = Finset.univ := by
    ext p
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : s1 ∩ s2 = Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2 := by
    ext p
    simp only [s1, s2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have hdiag : (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2).card = d := by
    refine (Finset.card_bij (fun (p : Fin d × Fin d) _ ↦ p.1)
      (fun p _ ↦ Finset.mem_univ p.1) ?_ ?_).trans (by simp)
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro (a : Fin d) _
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hswap : s1.card = s2.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simpa [s1, s2] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_inj.mp h
    · intro p hp
      exact ⟨p.swap, by simpa [s1, s2] using hp, Prod.swap_swap p⟩
  have hsum := Finset.card_union_add_card_inter s1 s2
  rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag, ← hswap] at hsum
  have hcard : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = s1.card := Fintype.card_subtype _
  have hmul : d * d + d = d * (d + 1) := by ring
  rw [hcard]
  omega

private lemma orthoplex_real {n d : ℕ} (hdn : gerzonBound d ℝ < n)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    1 / Real.sqrt d ≤ maxOffDiag (fun j k ↦ ‖inner ℝ (τ j) (τ k)‖) := by
  have hd_pos : 0 < d := pos_dim_of_gerzon_lt hdn hτ
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  by_contra hlt
  push Not at hlt
  let c : ℝ := maxOffDiag (fun j k ↦ ‖inner ℝ (τ j) (τ k)‖)
  have hZ_ge : 1 ≤ d * (d + 1) / 2 := by
    rcases d with _ | d
    · omega
    · have := dim_le_gerzonBound (𝕜 := ℝ) (d + 1)
      rw [gerzonBound_real] at this
      omega
  have hn_gt : 1 < n := by
    rw [gerzonBound_real] at hdn
    omega
  have hc_nn : 0 ≤ c := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact (norm_nonneg _).trans (le_maxOffDiag (fun a b ↦ ‖inner ℝ (τ a) (τ b)‖) h01)
  have hsq_lt : c ^ 2 < 1 / (d : ℝ) := by
    have hsq : c ^ 2 < (1 / Real.sqrt d) ^ 2 :=
      sq_lt_sq' (by linarith [div_pos one_pos (Real.sqrt_pos.mpr hd_real)]) hlt
    rwa [div_pow, one_pow, Real.sq_sqrt hd_real.le] at hsq
  let ι := {p : Fin d × Fin d // p.1 ≤ p.2}
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι := fun x ↦
    WithLp.toLp 2 fun p : ι ↦
      if p.1.1 = p.1.2 then x p.1.1 ^ 2 else Real.sqrt 2 * (x p.1.1 * x p.1.2)
  have hΨ_inner : ∀ x y : EuclideanSpace ℝ (Fin d),
      inner ℝ (Ψ x) (Ψ y) = (inner ℝ x y) ^ 2 := fun x y ↦ by
    have hfull : (inner ℝ x y) ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, (x a * y a) * (x b * y b) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hsplit : ∑ p : Fin d × Fin d, (x p.1 * y p.1) * (x p.2 * y p.2) =
        ∑ p : ι, (if p.1.1 = p.1.2 then (x p.1.1 ^ 2) * (y p.1.1 ^ 2)
          else 2 * (x p.1.1 * x p.1.2) * (y p.1.1 * y p.1.2)) := by
      classical
      let s_le : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
      let s_lt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
      let s_gt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
      let s_eq : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 = p.2
      have hpart1 : (Finset.univ : Finset (Fin d × Fin d)) = s_le ∪ s_gt := by
        ext p; simp only [s_le, s_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]; exact le_or_gt p.1 p.2
      have hdisj1 : Disjoint s_le s_gt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦
        not_le.mpr h2 h1
      have hpart2 : s_le = s_eq ∪ s_lt := by
        ext p; simp only [s_le, s_eq, s_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact le_iff_eq_or_lt
      have hdisj2 : Disjoint s_eq s_lt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦
        h2.ne h1
      have hswap : ∑ p ∈ s_gt, (x p.1 * y p.1) * (x p.2 * y p.2) =
          ∑ p ∈ s_lt, (x p.1 * y p.1) * (x p.2 * y p.2) := by
        refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
        · intro p hp; simpa [s_gt, s_lt] using hp
        · intro p₁ _ p₂ _ h; exact Prod.swap_inj.mp h
        · intro p hp; exact ⟨p.swap, by simpa [s_gt, s_lt] using hp, Prod.swap_swap p⟩
        · intro p _; dsimp only [Prod.fst_swap, Prod.snd_swap]; ring
      rw [hpart1, Finset.sum_union hdisj1, hswap, hpart2, Finset.sum_union hdisj2,
        add_assoc, ← two_mul]
      have h_rhs : ∑ p : ι, (if p.1.1 = p.1.2 then (x p.1.1 ^ 2) * (y p.1.1 ^ 2)
          else 2 * (x p.1.1 * x p.1.2) * (y p.1.1 * y p.1.2)) =
          ∑ p ∈ s_le, (if p.1 = p.2 then (x p.1 ^ 2) * (y p.1 ^ 2)
            else 2 * (x p.1 * x p.2) * (y p.1 * y p.2)) := by
        let F : Fin d × Fin d → ℝ := fun p ↦
          if p.1 = p.2 then (x p.1 ^ 2) * (y p.1 ^ 2)
          else 2 * (x p.1 * x p.2) * (y p.1 * y p.2)
        exact (Finset.sum_subtype s_le (fun p ↦ by simp [s_le]) F).symm
      rw [h_rhs, hpart2, Finset.sum_union hdisj2]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        simp only [heq, ↓reduceIte]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hlt' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        simp only [hlt'.ne, ↓reduceIte]; ring
    rw [hfull, ← Fintype.sum_prod_type', hsplit]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Ψ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · ring
    · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 * (y p.1.1 * y p.1.2) * (Real.sqrt 2 * (x p.1.1 * x p.1.2))
          = (Real.sqrt 2 * Real.sqrt 2) * (x p.1.1 * x p.1.2 * (y p.1.1 * y p.1.2)) := by ring
        _ = 2 * (x p.1.1 * x p.1.2) * (y p.1.1 * y p.1.2) := by rw [h2]; ring
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 fun p : ι ↦ if p.1.1 = p.1.2 then (1 : ℝ) else 0
  have he_norm : ‖e‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdiag : (Finset.univ.filter fun p : ι ↦ p.1.1 = p.1.2).card = d := by
      refine (Finset.card_bij (fun (p : ι) _ ↦ p.1.1)
        (fun p _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1.1 = p₁.1.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.1 = p₂.1.2 := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext h (h1.symm.trans (h.trans h2)))
      · intro (a : Fin d) _
        exact ⟨⟨(a, a), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    calc ∑ p : ι, ‖e p‖ ^ 2
        = ∑ p : ι, if p.1.1 = p.1.2 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by
            by_cases hp : p.1.1 = p.1.2 <;> simp [e, hp]
      _ = ((Finset.univ.filter fun p : ι ↦ p.1.1 = p.1.2).card : ℝ) := by simp
      _ = (d : ℝ) := by rw [hdiag]
  have he_nz : e ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow two_ne_zero] at he_norm
    linarith
  have hΨ_e : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ (Ψ x) e = ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Ψ, e]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun p : ι ↦ p.1.1 = p.1.2]
    have htail : ∑ p ∈ Finset.univ.filter (fun p : ι ↦ p.1.1 ≠ p.1.2),
        (if p.1.1 = p.1.2 then 1 else 0) *
          (if p.1.1 = p.1.2 then x p.1.1 ^ 2 else Real.sqrt 2 * (x p.1.1 * x p.1.2)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    rw [htail, add_zero]
    refine Finset.sum_bij (fun (p : ι) _ ↦ p.1.1) (fun p _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.1.1 = p₁.1.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1.1 = p₂.1.2 := (Finset.mem_filter.mp hp₂).2
      exact Subtype.ext (Prod.ext h (h1.symm.trans (h.trans h2)))
    · intro (a : Fin d) _
      exact ⟨⟨(a, a), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have heq : p.1.1 = p.1.2 := (Finset.mem_filter.mp hp).2
      simp [heq]
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ e)ᗮ
  let v0 : Fin n → EuclideanSpace ℝ ι := fun j ↦ Ψ (τ j) - (1 / (d : ℝ)) • e
  have hv0_mem : ∀ j : Fin n, v0 j ∈ W := fun j ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp [v0]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hΨ_e, hτ j, one_pow,
      real_inner_self_eq_norm_sq, he_norm, one_div, inv_mul_cancel₀ hd_real.ne', sub_self]
  let v : Fin n → W := fun j ↦ ⟨v0 j, hv0_mem j⟩
  have hv_neg : ∀ j k : Fin n, j ≠ k → inner ℝ (v j) (v k) < 0 := fun j k hjk ↦ by
    have hinner_v : inner ℝ (v j) (v k) = ‖inner ℝ (τ j) (τ k)‖ ^ 2 - 1 / (d : ℝ) := by
      have hek : inner ℝ e (Ψ (τ k)) = ‖τ k‖ ^ 2 := (real_inner_comm _ _).trans (hΨ_e (τ k))
      change inner ℝ (v0 j) (v0 k) = _
      dsimp [v0]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hΨ_inner,
        hΨ_e, hek, hτ j, hτ k, one_pow, real_inner_self_eq_norm_sq, he_norm]
      simp only [sq_abs]
      field_simp [hd_real.ne']
      ring
    have hle_c : ‖inner ℝ (τ j) (τ k)‖ ^ 2 ≤ c ^ 2 := by
      have hjk_le := le_maxOffDiag (fun a b ↦ ‖inner ℝ (τ a) (τ b)‖) hjk
      exact sq_le_sq' (by linarith [norm_nonneg (inner ℝ (τ j) (τ k))]) hjk_le
    linarith
  have hv_nz : ∀ j : Fin n, v j ≠ 0 := fun j hvj ↦ by
    have hother : ∃ k : Fin n, j ≠ k := by
      by_cases hj : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hj, Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, hj⟩
    obtain ⟨k, hjk⟩ := hother
    have hlt' := hv_neg j k hjk
    rw [hvj, inner_zero_left] at hlt'
    exact lt_irrefl 0 hlt'
  have hdim_sum : Module.finrank ℝ (ℝ ∙ e) + Module.finrank ℝ W =
      Module.finrank ℝ (EuclideanSpace ℝ ι) :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  have hdim_W : Module.finrank ℝ W = d * (d + 1) / 2 - 1 := by
    rw [finrank_span_singleton he_nz, finrank_euclideanSpace, card_upperTri_fin] at hdim_sum
    omega
  have hcard := card_le_finrank_add_one_of_neg_inner (d * (d + 1) / 2 - 1) n W hdim_W v hv_nz hv_neg
  rw [gerzonBound_real] at hdn
  omega

private lemma complex_ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.normSq_apply]
  ring

private lemma orthoplex_complex {n d : ℕ} (hdn : gerzonBound d ℂ < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    1 / Real.sqrt d ≤ maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖) := by
  have hd_pos : 0 < d := pos_dim_of_gerzon_lt hdn hτ
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  by_contra hlt
  push Not at hlt
  let c : ℝ := maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖)
  have hZ_ge : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd_pos
  have hn_gt : 1 < n := by
    rw [gerzonBound_complex] at hdn
    omega
  have hc_nn : 0 ≤ c := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact (norm_nonneg _).trans (le_maxOffDiag (fun a b ↦ ‖inner ℂ (τ a) (τ b)‖) h01)
  have hsq_lt : c ^ 2 < 1 / (d : ℝ) := by
    have hsq : c ^ 2 < (1 / Real.sqrt d) ^ 2 :=
      sq_lt_sq' (by linarith [div_pos one_pos (Real.sqrt_pos.mpr hd_real)]) hlt
    rwa [div_pow, one_pow, Real.sq_sqrt hd_real.le] at hsq
  let ι := Fin d × Fin d
  let Ψ : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℝ ι := fun x ↦
    WithLp.toLp 2 fun p : ι ↦
      if p.1 = p.2 then ‖x p.1‖ ^ 2
      else if p.1 < p.2 then Real.sqrt 2 * (x p.1 * star (x p.2)).re
      else Real.sqrt 2 * (x p.2 * star (x p.1)).im
  have hΨ_inner : ∀ x y : EuclideanSpace ℂ (Fin d),
      inner ℝ (Ψ x) (Ψ y) = ‖inner ℂ x y‖ ^ 2 := fun x y ↦ by
    have hnorm2 : ‖inner ℂ x y‖ ^ 2 =
        (∑ a : Fin d, ∑ b : Fin d,
          (x a * star (y a)) * star (x b * star (y b))).re := by
      have hid : ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) = star (inner ℂ x y) * inner ℂ x y := by
        rw [complex_ofReal_norm_sq, mul_comm]
      rw [← Complex.ofReal_re (‖inner ℂ x y‖ ^ 2), hid]
      have hinner : inner ℂ x y = ∑ b : Fin d, star (x b) * y b := by
        simp only [PiLp.inner_apply, RCLike.inner_apply]
        exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      have hstar_inner : star (inner ℂ x y) = ∑ a : Fin d, x a * star (y a) := by
        rw [hinner, star_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [star_mul, star_star, mul_comm]
      rw [hstar_inner, hinner, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact congrArg Complex.re (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        simp only [star_mul, star_star]; ring)
    have hsplit : ∑ p : Fin d × Fin d, ((x p.1 * star (y p.1)) * star (x p.2 * star (y p.2))).re =
        ∑ p : ι,
          if p.1 = p.2 then ‖x p.1‖ ^ 2 * ‖y p.1‖ ^ 2
          else if p.1 < p.2 then
            2 * (x p.1 * star (x p.2)).re * (y p.1 * star (y p.2)).re
          else 2 * (x p.2 * star (x p.1)).im * (y p.2 * star (y p.1)).im := by
      classical
      let s_eq : Finset ι := Finset.univ.filter fun p ↦ p.1 = p.2
      let s_lt : Finset ι := Finset.univ.filter fun p ↦ p.1 < p.2
      let s_gt : Finset ι := Finset.univ.filter fun p ↦ p.2 < p.1
      have hpart : (Finset.univ : Finset ι) = s_eq ∪ (s_lt ∪ s_gt) := by
        ext p; simp only [s_eq, s_lt, s_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint s_eq s_lt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦
        h2.ne h1
      have hd2 : Disjoint s_lt s_gt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦
        lt_asymm h1 h2
      have hd3 : Disjoint s_eq (s_lt ∪ s_gt) := Finset.disjoint_union_right.mpr
        ⟨hd1, Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ h2.ne' h1⟩
      have heq_sum : ∑ p ∈ s_eq, ((x p.1 * star (y p.1)) * star (x p.2 * star (y p.2))).re =
          ∑ p ∈ s_eq, (if p.1 = p.2 then ‖x p.1‖ ^ 2 * ‖y p.1‖ ^ 2
            else if p.1 < p.2 then
              2 * (x p.1 * star (x p.2)).re * (y p.1 * star (y p.2)).re
            else 2 * (x p.2 * star (x p.1)).im * (y p.2 * star (y p.1)).im) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpeq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        simp only [hpeq, ↓reduceIte]
        rw [Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have hlt_gt_L : ∑ p ∈ s_lt ∪ s_gt,
            ((x p.1 * star (y p.1)) * star (x p.2 * star (y p.2))).re =
          ∑ p ∈ s_lt, 2 * ((x p.1 * star (x p.2)) * star (y p.1 * star (y p.2))).re := by
        rw [Finset.sum_union hd2]
        have hswap : ∑ p ∈ s_gt, ((x p.1 * star (y p.1)) * star (x p.2 * star (y p.2))).re =
            ∑ p ∈ s_lt, ((x p.2 * star (y p.2)) * star (x p.1 * star (y p.1))).re := by
          refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
          · intro p hp; simpa [s_gt, s_lt] using hp
          · intro p₁ _ p₂ _ h; exact Prod.swap_inj.mp h
          · intro p hp; exact ⟨p.swap, by simpa [s_gt, s_lt] using hp, Prod.swap_swap p⟩
          · intro p _; rfl
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im]
        ring
      have hlt_gt_R : ∑ p ∈ s_lt ∪ s_gt,
            (if p.1 = p.2 then ‖x p.1‖ ^ 2 * ‖y p.1‖ ^ 2
            else if p.1 < p.2 then
              2 * (x p.1 * star (x p.2)).re * (y p.1 * star (y p.2)).re
            else 2 * (x p.2 * star (x p.1)).im * (y p.2 * star (y p.1)).im) =
          ∑ p ∈ s_lt, 2 * ((x p.1 * star (x p.2)) * star (y p.1 * star (y p.2))).re := by
        rw [Finset.sum_union hd2]
        have h1 : ∑ p ∈ s_lt,
            (if p.1 = p.2 then ‖x p.1‖ ^ 2 * ‖y p.1‖ ^ 2
            else if p.1 < p.2 then
              2 * (x p.1 * star (x p.2)).re * (y p.1 * star (y p.2)).re
            else 2 * (x p.2 * star (x p.1)).im * (y p.2 * star (y p.1)).im) =
            ∑ p ∈ s_lt, 2 * (x p.1 * star (x p.2)).re * (y p.1 * star (y p.2)).re :=
          Finset.sum_congr rfl fun p hp ↦ by
            have hlt' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            simp only [hlt'.ne, hlt', ↓reduceIte]
        have h2 : ∑ p ∈ s_gt,
            (if p.1 = p.2 then ‖x p.1‖ ^ 2 * ‖y p.1‖ ^ 2
            else if p.1 < p.2 then
              2 * (x p.1 * star (x p.2)).re * (y p.1 * star (y p.2)).re
            else 2 * (x p.2 * star (x p.1)).im * (y p.2 * star (y p.1)).im) =
            ∑ p ∈ s_lt, 2 * (x p.1 * star (x p.2)).im * (y p.1 * star (y p.2)).im := by
          refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
          · intro p hp; simpa [s_gt, s_lt] using hp
          · intro p₁ _ p₂ _ h; exact Prod.swap_inj.mp h
          · intro p hp; exact ⟨p.swap, by simpa [s_gt, s_lt] using hp, Prod.swap_swap p⟩
          · intro p hp
            have hgt : p.2 < p.1 := (Finset.mem_filter.mp hp).2
            simp only [hgt.ne', not_lt_of_gt hgt, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [hpart, Finset.sum_union hd3, Finset.sum_union hd3, heq_sum, hlt_gt_L, hlt_gt_R]
    rw [hnorm2, Complex.re_sum]
    simp_rw [Complex.re_sum]
    rw [← Fintype.sum_prod_type' (fun a b : Fin d ↦
      ((x a * star (y a)) * star (x b * star (y b))).re), hsplit]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Ψ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    split_ifs
    · ring
    · rw [show Real.sqrt 2 * (y p.1 * star (y p.2)).re *
          (Real.sqrt 2 * (x p.1 * star (x p.2)).re) =
          (Real.sqrt 2 * Real.sqrt 2) * (x p.1 * star (x p.2)).re *
          (y p.1 * star (y p.2)).re by ring, h2]
    · rw [show Real.sqrt 2 * (y p.2 * star (y p.1)).im *
          (Real.sqrt 2 * (x p.2 * star (x p.1)).im) =
          (Real.sqrt 2 * Real.sqrt 2) * (x p.2 * star (x p.1)).im *
          (y p.2 * star (y p.1)).im by ring, h2]
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 fun p : ι ↦ if p.1 = p.2 then (1 : ℝ) else 0
  have he_norm : ‖e‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdiag : (Finset.univ.filter fun p : ι ↦ p.1 = p.2).card = d := by
      refine (Finset.card_bij (fun (p : ι) _ ↦ p.1)
        (fun p _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2))
      · intro (a : Fin d) _
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    calc ∑ p : ι, ‖e p‖ ^ 2
        = ∑ p : ι, if p.1 = p.2 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by
            by_cases hp : p.1 = p.2 <;> simp [e, hp]
      _ = ((Finset.univ.filter fun p : ι ↦ p.1 = p.2).card : ℝ) := by simp
      _ = (d : ℝ) := by rw [hdiag]
  have he_nz : e ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow two_ne_zero] at he_norm
    linarith
  have hΨ_e : ∀ x : EuclideanSpace ℂ (Fin d), inner ℝ (Ψ x) e = ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Ψ, e]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun p : ι ↦ p.1 = p.2]
    have htail : ∑ p ∈ Finset.univ.filter (fun p : ι ↦ p.1 ≠ p.2),
        (if p.1 = p.2 then 1 else 0) *
          (if p.1 = p.2 then ‖x p.1‖ ^ 2
          else if p.1 < p.2 then Real.sqrt 2 * (x p.1 * star (x p.2)).re
          else Real.sqrt 2 * (x p.2 * star (x p.1)).im) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    rw [htail, add_zero]
    refine Finset.sum_bij (fun (p : ι) _ ↦ p.1) (fun p _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h (h1.symm.trans (h.trans h2))
    · intro (a : Fin d) _
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      simp [heq]
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ e)ᗮ
  let v0 : Fin n → EuclideanSpace ℝ ι := fun j ↦ Ψ (τ j) - (1 / (d : ℝ)) • e
  have hv0_mem : ∀ j : Fin n, v0 j ∈ W := fun j ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp [v0]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hΨ_e, hτ j, one_pow,
      real_inner_self_eq_norm_sq, he_norm, one_div, inv_mul_cancel₀ hd_real.ne', sub_self]
  let v : Fin n → W := fun j ↦ ⟨v0 j, hv0_mem j⟩
  have hv_neg : ∀ j k : Fin n, j ≠ k → inner ℝ (v j) (v k) < 0 := fun j k hjk ↦ by
    have hinner_v : inner ℝ (v j) (v k) = ‖inner ℂ (τ j) (τ k)‖ ^ 2 - 1 / (d : ℝ) := by
      have hek : inner ℝ e (Ψ (τ k)) = ‖τ k‖ ^ 2 := (real_inner_comm _ _).trans (hΨ_e (τ k))
      change inner ℝ (v0 j) (v0 k) = _
      dsimp [v0]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hΨ_inner,
        hΨ_e, hek, hτ j, hτ k, one_pow, real_inner_self_eq_norm_sq, he_norm]
      field_simp [hd_real.ne']
      ring
    have hle_c : ‖inner ℂ (τ j) (τ k)‖ ^ 2 ≤ c ^ 2 := by
      have hjk_le := le_maxOffDiag (fun a b ↦ ‖inner ℂ (τ a) (τ b)‖) hjk
      exact sq_le_sq' (by linarith [norm_nonneg (inner ℂ (τ j) (τ k))]) hjk_le
    linarith
  have hv_nz : ∀ j : Fin n, v j ≠ 0 := fun j hvj ↦ by
    have hother : ∃ k : Fin n, j ≠ k := by
      by_cases hj : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hj, Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, hj⟩
    obtain ⟨k, hjk⟩ := hother
    have hlt' := hv_neg j k hjk
    rw [hvj, inner_zero_left] at hlt'
    exact lt_irrefl 0 hlt'
  have hdim_sum : Module.finrank ℝ (ℝ ∙ e) + Module.finrank ℝ W =
      Module.finrank ℝ (EuclideanSpace ℝ ι) :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  have hdim_W : Module.finrank ℝ W = d ^ 2 - 1 := by
    rw [finrank_span_singleton he_nz, finrank_euclideanSpace, Fintype.card_prod,
      Fintype.card_fin, ← sq] at hdim_sum
    omega
  have hcard := card_le_finrank_add_one_of_neg_inner (d ^ 2 - 1) n W hdim_W v hv_nz hv_neg
  rw [gerzonBound_complex] at hdn
  omega

/-- **Orthoplex / Rankin bound**: for `n > 𝓩(d, 𝕜)` and unit vectors `τ₁, …, τₙ ∈ 𝕜^d`
(`𝕜 = ℝ` or `ℂ`), `max_{j ≠ k} ‖⟪τ_j, τ_k⟫‖ ≥ 1 / √d`. -/
theorem orthoplex_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hdn : gerzonBound d 𝕜 < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    1 / Real.sqrt d ≤ maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · obtain ⟨hZ, _⟩ := gerzon_eq_real_of_I_eq_zero h0 d
    obtain ⟨τ', hτ', hinner⟩ := exists_real_isometric_family h0 τ
    have h := orthoplex_real (hZ ▸ hdn) (fun j ↦ (hτ' j).trans (hτ j))
    exact h.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner j k))
  · have hne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by simp [h] at h1
    obtain ⟨hZ, _⟩ := gerzon_eq_complex_of_I_ne_zero hne d
    obtain ⟨τ', hτ', hinner⟩ := exists_complex_isometric_family hne τ
    have h := orthoplex_complex (hZ ▸ hdn) (fun j ↦ (hτ' j).trans (hτ j))
    exact h.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner j k))

end OrthoplexBound

end Papers.arxiv_2209_06763
