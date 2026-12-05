module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Sachchidanand Prasad, "The
   image of polynomials and Waring type problems on upper triangular matrix algebras",
   arXiv:2206.08827, https://arxiv.org/abs/2206.08827, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08827.WaringDefs

/-!
# Cyclic-Shift Waring-2 Engine on Upper Triangular Matrix Algebras

Formalization of the cyclic-shift Waring-2 sumset decompositions on $T_m(K)$ from
`Papers/arxiv-2206.08827` (*The image of polynomials and Waring type problems on upper triangular
matrix algebras*, Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`), proved under
standard Lean axioms and scoped strictly inside `namespace Papers.arxiv_2206_08827`:

- `mem_polyImage_of_forall_cyclicShift_mipPoly_ne_zero`: lexicographic `(gap, row)` recursive
  construction showing that whenever all cyclic shifts of a tuple `idx : Fin t → Fin n` have
  nonzero `mipPoly p`, every matrix in $T_m(K)^{(t-1)}$ with nonzero $t$-th superdiagonal lies in
  $p(T_m(K))$.
- `waring_two_of_forall_cyclicShift_mipPoly_ne_zero`: unified Waring-2 decomposition
  $p(T_m(K)) + p(T_m(K)) = T_m(K)^{(t-1)}$.
- `waring_two_of_minDistinctIndexCount_eq_one`: deduction for $I_p = 1$.
- `waring_two_of_cyclic_mipPoly_ne_zero`: deduction under cyclic nonvanishing.

## Main declarations

- `Papers.arxiv_2206_08827.mem_polyImage_of_forall_cyclicShift_mipPoly_ne_zero`
- `Papers.arxiv_2206_08827.waring_two_of_forall_cyclicShift_mipPoly_ne_zero`
- `Papers.arxiv_2206_08827.waring_two_of_minDistinctIndexCount_eq_one`
- `Papers.arxiv_2206_08827.waring_two_of_cyclic_mipPoly_ne_zero`

## Source correspondence

- `sec_waring.tex` (`\label{prop:Waring_all_i_same}`, lines 194–196):
  `waring_two_of_minDistinctIndexCount_eq_one`.
- `sec_waring.tex` (`\label{prop:Waring_all_sigma_nonzero}`, lines 437–439):
  `waring_two_of_cyclic_mipPoly_ne_zero`.
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

section CyclicEngine

variable {K : Type*} [Field K] {n m t : ℕ}

private def cyclicShift (ht : 1 ≤ t) (idx : Fin t → Fin n) (q : Fin t) : Fin t → Fin n :=
  fun s ↦ idx ⟨(s.val + q.val) % t, Nat.mod_lt _ ht⟩

private def cyclicRowTuple (v : Fin m → Fin n → K) (idx : Fin t → Fin n) (ht : 1 ≤ t)
    (Y : Fin m → Fin m → K) : Fin n → UpperTriangularAlg K m :=
  fun i ↦
    ⟨Matrix.of fun α β ↦
      if α = β then v α i
      else if α < β then
        if i = idx ⟨α.val % t, Nat.mod_lt _ ht⟩ then
          if α.val < t - 1 then
            if β.val = α.val + 1 then 1 else 0
          else Y α β
        else 0
      else 0,
    by
      intro α β hβα
      change β < α at hβα
      have hne : α ≠ β := ne_of_gt hβα
      have hnotlt : ¬ α < β := not_lt_of_gt hβα
      simp [hne, hnotlt]⟩

private lemma cyclicRowTuple_apply_diag (v : Fin m → Fin n → K) (idx : Fin t → Fin n)
    (ht : 1 ≤ t) (Y : Fin m → Fin m → K) (i : Fin n) (α : Fin m) :
    (cyclicRowTuple v idx ht Y i : Matrix (Fin m) (Fin m) K) α α = v α i := by
  simp [cyclicRowTuple]

private lemma cyclicRowTuple_apply_of_lt (v : Fin m → Fin n → K) (idx : Fin t → Fin n)
    (ht : 1 ≤ t) (Y : Fin m → Fin m → K) (i : Fin n) {α β : Fin m} (hαβ : α < β) :
    (cyclicRowTuple v idx ht Y i : Matrix (Fin m) (Fin m) K) α β =
      if i = idx ⟨α.val % t, Nat.mod_lt _ ht⟩ then
        if α.val < t - 1 then
          if β.val = α.val + 1 then 1 else 0
        else Y α β
      else 0 := by
  have hne : α ≠ β := ne_of_lt hαβ
  simp [cyclicRowTuple, hne, hαβ]

private lemma cyclicRowTuple_congr_of_lt {v : Fin m → Fin n → K} {idx : Fin t → Fin n}
    {ht : 1 ≤ t} {Y₁ Y₂ : Fin m → Fin m → K} {α β : Fin m} (hαβ : α < β)
    (hY : t - 1 ≤ α.val → Y₁ α β = Y₂ α β) (i : Fin n) :
    (cyclicRowTuple v idx ht Y₁ i : Matrix (Fin m) (Fin m) K) α β =
      (cyclicRowTuple v idx ht Y₂ i : Matrix (Fin m) (Fin m) K) α β := by
  rw [cyclicRowTuple_apply_of_lt _ _ _ _ _ hαβ, cyclicRowTuple_apply_of_lt _ _ _ _ _ hαβ]
  by_cases hi : i = idx ⟨α.val % t, Nat.mod_lt _ ht⟩
  · by_cases hlt : α.val < t - 1
    · simp [hi, hlt]
    · simp [hi, hlt, hY (not_lt.mp hlt)]
  · simp [hi]

private lemma lift_cyclicRowTuple_congr_of_le_rank {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n) {Y₁ Y₂ : Fin m → Fin m → K}
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    (hagree : ∀ k' β' : Fin m, t - 1 ≤ k'.val → k' < β' →
      m * (β'.val - k'.val) + k'.val ≤ m * (β.val - k₀.val) + k₀.val → Y₁ k' β' = Y₂ k' β') :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    (FreeAlgebra.lift K (cyclicRowTuple v idx ht Y₁) p : Matrix (Fin m) (Fin m) K) γ β =
      (FreeAlgebra.lift K (cyclicRowTuple v idx ht Y₂) p : Matrix (Fin m) (Fin m) K) γ β :=
  lift_entry_congr_of_le_rank hp ht hsat hk₀ hkβ
    (fun i α ↦ by rw [cyclicRowTuple_apply_diag, cyclicRowTuple_apply_diag])
    (fun i _ _ hlt hrk ↦ cyclicRowTuple_congr_of_lt hlt (fun hle ↦ hagree _ _ hle hlt hrk) i)

private noncomputable def cyclicCoeff (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (idx : Fin t → Fin n) (ht : 1 ≤ t) (Y : Fin m → Fin m → K) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) : K :=
  let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
  let η := etaStar ht hk₀ hkβ
  MvPolynomial.eval (Function.uncurry (v ∘ η))
    (mipPoly p (cyclicShift ht idx ⟨γ.val % t, Nat.mod_lt _ ht⟩)) *
    ∏ j : Fin (t - 1),
      (cyclicRowTuple v idx ht Y (idx ⟨(γ.val + j.val) % t, Nat.mod_lt _ ht⟩) :
        Matrix (Fin m) (Fin m) K)
        ⟨γ.val + j.val, by have hγ : γ.val = k₀.val - (t - 1) := rfl; omega⟩
        ⟨γ.val + j.val + 1, by have hγ : γ.val = k₀.val - (t - 1) := rfl; omega⟩

private lemma polyWeightEntry_cyclicRowTuple_etaStar_term (p : FreeAlgebra K (Fin n))
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n) (ht : 1 ≤ t) (Y : Fin m → Fin m → K)
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) :
    let η := etaStar ht hk₀ hkβ
    ∑ idx' : Fin t → Fin n,
      MvPolynomial.eval
        (fun q : Fin (t + 1) × Fin n ↦
          (cyclicRowTuple v idx ht Y q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1))
        (mipPoly p idx') *
      ∏ s : Fin t,
        (cyclicRowTuple v idx ht Y (idx' s) : Matrix (Fin m) (Fin m) K)
          (η s.castSucc) (η s.succ) =
      cyclicCoeff p v idx ht Y hk₀ hkβ * Y k₀ β := by
  intro η
  let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
  let idx₀ : Fin t → Fin n := cyclicShift ht idx ⟨γ.val % t, Nat.mod_lt _ ht⟩
  have hidx₀_eq : ∀ s : Fin t,
      idx₀ s = idx ⟨(η s.castSucc).val % t, Nat.mod_lt _ ht⟩ := fun s ↦ by
    apply congrArg idx
    apply Fin.ext
    have hval : (η s.castSucc).val = k₀.val - (t - 1) + s.val := by
      dsimp only [η]
      rw [etaStar_castSucc]
    dsimp only [idx₀, cyclicShift]
    rw [hval]
    simp only [γ, Nat.add_mod_mod]
    rw [add_comm]
  rw [Finset.sum_eq_single idx₀]
  · have hdiag : (fun q : Fin (t + 1) × Fin n ↦
        (cyclicRowTuple v idx ht Y q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1)) =
        Function.uncurry (v ∘ η) :=
      funext fun ⟨a, i⟩ ↦ by simp [cyclicRowTuple_apply_diag]
    rw [hdiag, cyclicCoeff, mul_assoc]
    congr 1
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [Fin.prod_univ_castSucc]
    have hlast : (cyclicRowTuple v idx ht Y (idx₀ (Fin.last t')) : Matrix (Fin m) (Fin m) K)
        (η (Fin.last t').castSucc) (η (Fin.last t').succ) = Y k₀ β := by
      have hstep := etaStar_last_step ht hk₀ hkβ
      have hfin : (Fin.last t' : Fin (t' + 1)) = ⟨(t' + 1) - 1, by omega⟩ := Fin.ext (by simp)
      have hcs : η (Fin.last t').castSucc = k₀ := by rw [hfin]; exact hstep.1
      have hsc : η (Fin.last t').succ = β := by rw [hfin]; exact hstep.2
      have hidx_last : idx₀ (Fin.last t') = idx ⟨k₀.val % (t' + 1), Nat.mod_lt _ ht⟩ := by
        rw [hidx₀_eq]
        congr 1
        exact Fin.ext (by rw [hcs])
      rw [hidx_last, hcs, hsc, cyclicRowTuple_apply_of_lt _ _ _ _ _ hkβ]
      have hnotlt : ¬ k₀.val < t' := by omega
      simp [hnotlt]
    rw [hlast]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hγ : γ.val = k₀.val - (t' + 1 - 1) := rfl
    have hcs : η j.castSucc.castSucc = ⟨γ.val + j.val, by omega⟩ := by
      dsimp only [η]; rw [etaStar_castSucc]; exact Fin.ext (by simp [hγ])
    have hsc : η j.castSucc.succ = ⟨γ.val + j.val + 1, by omega⟩ := by
      dsimp only [η]
      rw [etaStar_succ_of_lt ht hk₀ hkβ (j := j.castSucc) (by simp only [Fin.val_castSucc]; omega)]
      exact Fin.ext (by simp [hγ])
    rw [hidx₀_eq, hcs, hsc]
  · intro idx' _ hne
    have hex : ∃ s : Fin t, idx' s ≠ idx₀ s := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨s, hs⟩ := hex
    rw [hidx₀_eq s] at hs
    have hlt : η s.castSucc < η s.succ := strictMono_etaStar ht hk₀ hkβ Fin.castSucc_lt_succ
    have h0 : (cyclicRowTuple v idx ht Y (idx' s) : Matrix (Fin m) (Fin m) K)
        (η s.castSucc) (η s.succ) = 0 := by
      rw [cyclicRowTuple_apply_of_lt _ _ _ _ _ hlt]
      simp [hs]
    rw [Finset.prod_eq_zero (Finset.mem_univ s) h0, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ idx₀) hmem

private lemma lift_cyclicRowTuple_eq_mul_add_prev {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n) {Y Y_prev : Fin m → Fin m → K}
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    (hagree : ∀ k' β' : Fin m, t - 1 ≤ k'.val → k' < β' →
      m * (β'.val - k'.val) + k'.val < m * (β.val - k₀.val) + k₀.val →
      Y k' β' = Y_prev k' β')
    (hprev0 : Y_prev k₀ β = 0) :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    (FreeAlgebra.lift K (cyclicRowTuple v idx ht Y) p : Matrix (Fin m) (Fin m) K) γ β =
      cyclicCoeff p v idx ht Y_prev hk₀ hkβ * Y k₀ β +
        (FreeAlgebra.lift K (cyclicRowTuple v idx ht Y_prev) p : Matrix (Fin m) (Fin m) K) γ β := by
  intro γ
  have h := lift_entry_add_etaStar_eq_of_lt_rank hp ht hsat hk₀ hkβ
    (u₁ := cyclicRowTuple v idx ht Y) (u₂ := cyclicRowTuple v idx ht Y_prev)
    (fun i α ↦ by rw [cyclicRowTuple_apply_diag, cyclicRowTuple_apply_diag])
    (fun i _ _ hlt hrk ↦ cyclicRowTuple_congr_of_lt hlt (fun hle ↦ hagree _ _ hle hlt hrk) i)
  dsimp only at h
  rw [polyWeightEntry_cyclicRowTuple_etaStar_term,
    polyWeightEntry_cyclicRowTuple_etaStar_term, hprev0, mul_zero, add_zero] at h
  have hcoeff_eq : cyclicCoeff p v idx ht Y hk₀ hkβ = cyclicCoeff p v idx ht Y_prev hk₀ hkβ := by
    dsimp only [cyclicCoeff]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hγ : γ.val = k₀.val - (t - 1) := rfl
    have hlt : (⟨γ.val + j.val, by omega⟩ : Fin m) < ⟨γ.val + j.val + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    refine cyclicRowTuple_congr_of_lt hlt (fun hle ↦ hagree _ _ hle hlt ?_) _
    have h1 : (γ.val + j.val + 1) - (γ.val + j.val) = 1 := by omega
    have h2 : γ.val + j.val < k₀.val := by omega
    have h3 : 1 ≤ β.val - k₀.val := by have : k₀.val < β.val := hkβ; omega
    have hmul : m * 1 ≤ m * (β.val - k₀.val) := Nat.mul_le_mul_left m h3
    dsimp only
    rw [h1]
    omega
  rwa [hcoeff_eq] at h

private lemma lift_cyclicRowTuple_gap_one_eq_zero {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n) {Y : Fin m → Fin m → K}
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hgap : β.val = k₀.val + 1) (hY0 : Y k₀ β = 0) :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    (FreeAlgebra.lift K (cyclicRowTuple v idx ht Y) p : Matrix (Fin m) (Fin m) K) γ β = 0 := by
  intro γ
  have hγ : γ.val = k₀.val - (t - 1) := rfl
  have hγβ : β.val = γ.val + t := by omega
  rw [lift_apply_add_eq_sum_mipPoly_of_satisfiesPoly hp ht hsat _ hγβ]
  refine Finset.sum_eq_zero fun idx' _ ↦ ?_
  let s_last : Fin t := ⟨t - 1, by omega⟩
  have hfac : (cyclicRowTuple v idx ht Y (idx' s_last) : Matrix (Fin m) (Fin m) K)
      ⟨γ.val + s_last.castSucc.val, by omega⟩ ⟨γ.val + s_last.succ.val, by omega⟩ = 0 := by
    have ha : (⟨γ.val + s_last.castSucc.val, by omega⟩ : Fin m) = k₀ :=
      Fin.ext (by dsimp [s_last]; omega)
    have hb : (⟨γ.val + s_last.succ.val, by omega⟩ : Fin m) = β :=
      Fin.ext (by dsimp [s_last]; omega)
    rw [ha, hb, cyclicRowTuple_apply_of_lt _ _ _ _ _ (Fin.mk_lt_mk.mpr (by omega))]
    have hnotlt : ¬ k₀.val < t - 1 := by omega
    simp [hnotlt, hY0]
  rw [Finset.prod_eq_zero (Finset.mem_univ s_last) hfac, mul_zero]

private noncomputable def cyclicYStep (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (idx : Fin t → Fin n) (ht : 1 ≤ t) (X : UpperTriangularAlg K m) :
    ℕ → Fin m → Fin m → K
  | 0, _, _ => 0
  | N + 1, k, β =>
    if h : t - 1 ≤ k.val ∧ k < β ∧ m * (β.val - k.val) + k.val = N then
      let γ : Fin m := ⟨k.val - (t - 1), by omega⟩
      (cyclicCoeff p v idx ht (cyclicYStep p v idx ht X N) h.1 h.2.1)⁻¹ *
        ((X : Matrix (Fin m) (Fin m) K) γ β -
          (FreeAlgebra.lift K (cyclicRowTuple v idx ht (cyclicYStep p v idx ht X N)) p :
            Matrix (Fin m) (Fin m) K) γ β)
    else cyclicYStep p v idx ht X N k β

private lemma cyclicYStep_eq_of_lt (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (idx : Fin t → Fin n) (ht : 1 ≤ t) (X : UpperTriangularAlg K m)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {k β : Fin m}
    (hrank : m * (β.val - k.val) + k.val < M₁) :
    cyclicYStep p v idx ht X M₂ k β = cyclicYStep p v idx ht X M₁ k β := by
  induction M₂, hM using Nat.le_induction with
  | base => rfl
  | succ N hMN ih =>
    rw [cyclicYStep]
    have hne : ¬ (t - 1 ≤ k.val ∧ k < β ∧ m * (β.val - k.val) + k.val = N) := fun h ↦ by omega
    simp only [hne, ↓reduceDIte]
    exact ih

private lemma cyclicYStep_eq_zero_of_le (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (idx : Fin t → Fin n) (ht : 1 ≤ t) (X : UpperTriangularAlg K m)
    (N : ℕ) {k β : Fin m} (hrank : N ≤ m * (β.val - k.val) + k.val) :
    cyclicYStep p v idx ht X N k β = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [cyclicYStep]
    have hne : ¬ (t - 1 ≤ k.val ∧ k < β ∧ m * (β.val - k.val) + k.val = N) := fun h ↦ by omega
    simp only [hne, ↓reduceDIte]
    exact ih (by omega)

private lemma cyclicCoeff_ne_zero {p : FreeAlgebra K (Fin n)} {v : Fin m → Fin n → K}
    {idx : Fin t → Fin n} (ht : 1 ≤ t) {Y : Fin m → Fin m → K}
    (hv : ∀ q : Fin t, ∀ σ : Fin (t + 1) ↪ Fin m,
      MvPolynomial.eval (Function.uncurry (v ∘ σ)) (mipPoly p (cyclicShift ht idx q)) ≠ 0)
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    (hY_nz : ∀ k' β' : Fin m, t - 1 ≤ k'.val → β'.val = k'.val + 1 → k'.val < k₀.val →
      Y k' β' ≠ 0) :
    cyclicCoeff p v idx ht Y hk₀ hkβ ≠ 0 := by
  dsimp only [cyclicCoeff]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  · let σ : Fin (t + 1) ↪ Fin m := ⟨etaStar ht hk₀ hkβ, (strictMono_etaStar ht hk₀ hkβ).injective⟩
    exact hv ⟨(k₀.val - (t - 1)) % t, Nat.mod_lt _ ht⟩ σ
  · have hlt : (⟨k₀.val - (t - 1) + j.val, by omega⟩ : Fin m) <
        ⟨k₀.val - (t - 1) + j.val + 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    rw [cyclicRowTuple_apply_of_lt _ _ _ _ _ hlt]
    simp only [↓reduceIte]
    split_ifs with h1
    · exact one_ne_zero
    · exact hY_nz _ _ (not_lt.mp h1) rfl (by dsimp only; omega)

private lemma cyclicYStep_gap_one_ne_zero {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (ht : 1 ≤ t) (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    {v : Fin m → Fin n → K} {idx : Fin t → Fin n}
    (hv : ∀ q : Fin t, ∀ σ : Fin (t + 1) ↪ Fin m,
      MvPolynomial.eval (Function.uncurry (v ∘ σ)) (mipPoly p (cyclicShift ht idx q)) ≠ 0)
    {X : UpperTriangularAlg K m}
    (hX_nz : ∀ γ β : Fin m, β.val = γ.val + t → (X : Matrix (Fin m) (Fin m) K) γ β ≠ 0)
    (N : ℕ) :
    ∀ k β : Fin m, t - 1 ≤ k.val → β.val = k.val + 1 → m * (β.val - k.val) + k.val < N →
      cyclicYStep p v idx ht X N k β ≠ 0 := by
  induction N with
  | zero => intro k β _ _ hlt; omega
  | succ N ih =>
    intro k β hk hgap hlt
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hltN | heqN
    · rw [cyclicYStep_eq_of_lt p v idx ht X (Nat.le_succ N) hltN]
      exact ih k β hk hgap hltN
    · have hkβ : k < β := Fin.mk_lt_mk.mpr (by omega)
      have hcond : t - 1 ≤ k.val ∧ k < β ∧ m * (β.val - k.val) + k.val = N := ⟨hk, hkβ, heqN⟩
      rw [cyclicYStep]
      split_ifs
      dsimp only
      have hcoeff : cyclicCoeff p v idx ht (cyclicYStep p v idx ht X N) hk hkβ ≠ 0 := by
        refine cyclicCoeff_ne_zero ht hv hk hkβ fun k' β' hk' hgap' hk'lt ↦ ?_
        refine ih k' β' hk' hgap' ?_
        have h1 : β'.val - k'.val = 1 := by omega
        have h2 : β.val - k.val = 1 := by omega
        rw [h1]
        rw [h2] at heqN
        omega
      have hprev0 : cyclicYStep p v idx ht X N k β = 0 :=
        cyclicYStep_eq_zero_of_le p v idx ht X N (by omega)
      have hlift0 := lift_cyclicRowTuple_gap_one_eq_zero hp ht hsat v idx hk hgap hprev0
      dsimp only at hlift0
      rw [hlift0, sub_zero]
      exact mul_ne_zero (inv_ne_zero hcoeff)
        (hX_nz ⟨k.val - (t - 1), by omega⟩ β (by dsimp only; omega))

/-- If all cyclic shifts of `idx : Fin t → Fin n` have nonzero `mipPoly p` and `p` satisfies
`T_t(K)`, then every matrix `X ∈ T_m(K)^{(t-1)}` with nonzero `t`-th superdiagonal lies in
`polyImage m p`. -/
theorem mem_polyImage_of_forall_cyclicShift_mipPoly_ne_zero [Infinite K]
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (idx : Fin t → Fin n)
    (hcyc : ∀ q : Fin t,
      mipPoly p (fun s : Fin t ↦ idx ⟨(s.val + q.val) % t, Nat.mod_lt _ ht⟩) ≠ 0)
    {X : UpperTriangularAlg K m}
    (hX : X ∈ Matrix.upperTriangularFilter K m (t - 1))
    (hX_nz : ∀ γ β : Fin m, β.val = γ.val + t → (X : Matrix (Fin m) (Fin m) K) γ β ≠ 0) :
    X ∈ polyImage m p := by
  classical
  let S : Finset (MvPolynomial (Fin (t + 1) × Fin n) K) :=
    Finset.univ.image fun q : Fin t ↦ mipPoly p (cyclicShift ht idx q)
  have hS : ∀ f ∈ S, f ≠ 0 := by
    intro f hf
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf
    exact hcyc q
  obtain ⟨v, hv'⟩ := exists_forall_inj_eval_ne_zero_finset S hS m
  have hv : ∀ q : Fin t, ∀ σ : Fin (t + 1) ↪ Fin m,
      MvPolynomial.eval (Function.uncurry (v ∘ σ)) (mipPoly p (cyclicShift ht idx q)) ≠ 0 :=
    fun q σ ↦ hv' _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) σ
  let Y := cyclicYStep p v idx ht X (m * m)
  refine ⟨cyclicRowTuple v idx ht Y, ?_⟩
  apply Subtype.ext
  ext γ β
  by_cases hgap : β.val < γ.val + t
  · have h1 := Matrix.mem_upperTriangularFilter_iff.mp
      (lift_mem_upperTriangularFilter_of_satisfiesPoly hp ht hsat (cyclicRowTuple v idx ht Y))
      γ β (by omega)
    have h2 := Matrix.mem_upperTriangularFilter_iff.mp hX γ β (by omega)
    rw [h1, h2]
  · let k₀ : Fin m := ⟨γ.val + (t - 1), by omega⟩
    have hk₀ : t - 1 ≤ k₀.val := by dsimp [k₀]; omega
    have hkβ : k₀ < β := Fin.mk_lt_mk.mpr (by omega)
    have hγeq : (⟨k₀.val - (t - 1), by omega⟩ : Fin m) = γ := Fin.ext (by dsimp [k₀]; omega)
    let N : ℕ := m * (β.val - k₀.val) + k₀.val
    have hN_lt : N < m * m := by
      have h1 : β.val - k₀.val ≤ m - 1 := by omega
      have h2 : k₀.val < m := k₀.isLt
      have hmul : m * (β.val - k₀.val) ≤ m * (m - 1) := Nat.mul_le_mul_left m h1
      have hmpos : 1 ≤ m := by omega
      have hmul' : m * (m - 1) + m = m * m := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hmpos]
      omega
    have hcongr := lift_cyclicRowTuple_congr_of_le_rank hp ht hsat v idx hk₀ hkβ
      (Y₁ := Y) (Y₂ := cyclicYStep p v idx ht X (N + 1))
      fun k' β' _ _ hrk ↦ cyclicYStep_eq_of_lt p v idx ht X (Nat.succ_le_of_lt hN_lt)
        (Nat.lt_succ_of_le hrk)
    rw [hγeq] at hcongr
    rw [hcongr]
    have hstep := lift_cyclicRowTuple_eq_mul_add_prev hp ht hsat v idx hk₀ hkβ
      (Y := cyclicYStep p v idx ht X (N + 1)) (Y_prev := cyclicYStep p v idx ht X N)
      (fun k' β' _ _ hrk ↦ cyclicYStep_eq_of_lt p v idx ht X (Nat.le_succ N) hrk)
      (cyclicYStep_eq_zero_of_le p v idx ht X N le_rfl)
    rw [hγeq] at hstep
    rw [hstep]
    have hcond : t - 1 ≤ k₀.val ∧ k₀ < β ∧ m * (β.val - k₀.val) + k₀.val = N := ⟨hk₀, hkβ, rfl⟩
    have hYval : cyclicYStep p v idx ht X (N + 1) k₀ β =
        (cyclicCoeff p v idx ht (cyclicYStep p v idx ht X N) hk₀ hkβ)⁻¹ *
          ((X : Matrix (Fin m) (Fin m) K) γ β -
            (FreeAlgebra.lift K (cyclicRowTuple v idx ht (cyclicYStep p v idx ht X N)) p :
              Matrix (Fin m) (Fin m) K) γ β) := by
      rw [cyclicYStep]
      split_ifs
      dsimp only
      rw [hγeq]
    have hcoeff : cyclicCoeff p v idx ht (cyclicYStep p v idx ht X N) hk₀ hkβ ≠ 0 := by
      refine cyclicCoeff_ne_zero ht hv hk₀ hkβ fun k' β' hk' hgap' hk'lt ↦ ?_
      refine cyclicYStep_gap_one_ne_zero hp ht hsat hv hX_nz N k' β' hk' hgap' ?_
      have h1 : β'.val - k'.val = 1 := by omega
      have h2 : 1 ≤ β.val - k₀.val := by have : k₀.val < β.val := hkβ; omega
      have hmul : m * 1 ≤ m * (β.val - k₀.val) := Nat.mul_le_mul_left m h2
      rw [h1]
      dsimp [N]
      omega
    rw [hYval, ← mul_assoc, mul_inv_cancel₀ hcoeff, one_mul, sub_add_cancel]

/-- Over an infinite field `K`, every matrix `X ∈ T_m(K)^{(t-1)}` (`1 ≤ t`) decomposes as
`X = X₁ + X₂` in `T_m(K)^{(t-1)}` with both `X₁` and `X₂` having nonzero `t`-th superdiagonal. -/
private lemma exists_add_eq_nonzero_superdiag [Infinite K] (ht : 1 ≤ t)
    {X : UpperTriangularAlg K m} (hX : X ∈ Matrix.upperTriangularFilter K m (t - 1)) :
    ∃ X₁ X₂ : UpperTriangularAlg K m,
      X₁ ∈ Matrix.upperTriangularFilter K m (t - 1) ∧
      X₂ ∈ Matrix.upperTriangularFilter K m (t - 1) ∧
      (∀ γ β : Fin m, β.val = γ.val + t → (X₁ : Matrix (Fin m) (Fin m) K) γ β ≠ 0) ∧
      (∀ γ β : Fin m, β.val = γ.val + t → (X₂ : Matrix (Fin m) (Fin m) K) γ β ≠ 0) ∧
      X₁ + X₂ = X := by
  classical
  let F : Finset K := insert 0 (Finset.univ.image fun q : Fin m × Fin m ↦
    (X : Matrix (Fin m) (Fin m) K) q.1 q.2)
  obtain ⟨c, -, hc⟩ := Set.infinite_univ.exists_notMem_finset F
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ Finset.mem_insert_self 0 _)
  have hcX : ∀ γ β : Fin m, c ≠ (X : Matrix (Fin m) (Fin m) K) γ β := fun γ β h ↦
    hc (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(γ, β), Finset.mem_univ _, h.symm⟩))
  let X₁ : UpperTriangularAlg K m :=
    ⟨Matrix.of fun γ β ↦ if β.val = γ.val + t then c else (X : Matrix (Fin m) (Fin m) K) γ β,
      by
        intro γ β hβγ
        change β < γ at hβγ
        have hne : β.val ≠ γ.val + t := by omega
        simp [hne, Matrix.mem_blockTriangularSubalgebra.mp X.2 hβγ]⟩
  have hX₁ : X₁ ∈ Matrix.upperTriangularFilter K m (t - 1) := by
    rw [Matrix.mem_upperTriangularFilter_iff]
    intro γ β hle
    have hne : β.val ≠ γ.val + t := by omega
    simp [X₁, hne, Matrix.mem_upperTriangularFilter_iff.mp hX γ β hle]
  let X₂ : UpperTriangularAlg K m := X - X₁
  have hX₂ : X₂ ∈ Matrix.upperTriangularFilter K m (t - 1) :=
    (Matrix.upperTriangularFilter K m (t - 1)).sub_mem hX hX₁
  refine ⟨X₁, X₂, hX₁, hX₂, ?_, ?_, add_sub_cancel X₁ X⟩
  · intro γ β hgap
    simp [X₁, hgap, hc0]
  · intro γ β hgap
    change (X : Matrix (Fin m) (Fin m) K) γ β - (X₁ : Matrix (Fin m) (Fin m) K) γ β ≠ 0
    simp only [X₁, Matrix.of_apply, hgap, ↓reduceIte]
    exact sub_ne_zero.mpr (Ne.symm (hcX γ β))

/-- Unified Waring-2 theorem under cyclic-shift nonvanishing: if `p` has zero constant term,
satisfies `T_t(K)` (`1 ≤ t`), and every cyclic shift of `idx : Fin t → Fin n` has nonzero
`mipPoly p`, then `p(T_m(K)) + p(T_m(K)) = T_m(K)^{(t-1)}`. -/
theorem waring_two_of_forall_cyclicShift_mipPoly_ne_zero [Infinite K]
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (idx : Fin t → Fin n)
    (hcyc : ∀ q : Fin t,
      mipPoly p (fun s : Fin t ↦ idx ⟨(s.val + q.val) % t, Nat.mod_lt _ ht⟩) ≠ 0) :
    Set.image2 (· + ·) (polyImage m p) (polyImage m p) =
      (Matrix.upperTriangularFilter K m (t - 1) : Set (UpperTriangularAlg K m)) := by
  ext X
  constructor
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact (Matrix.upperTriangularFilter K m (t - 1)).add_mem
      (polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp ht hsat hA)
      (polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp ht hsat hB)
  · intro hX
    obtain ⟨X₁, X₂, hX₁, hX₂, hnz₁, hnz₂, hsum⟩ := exists_add_eq_nonzero_superdiag ht hX
    exact ⟨X₁, mem_polyImage_of_forall_cyclicShift_mipPoly_ne_zero hp ht hsat idx hcyc hX₁ hnz₁,
      X₂, mem_polyImage_of_forall_cyclicShift_mipPoly_ne_zero hp ht hsat idx hcyc hX₂ hnz₂, hsum⟩

/-- Waring-2 decomposition when `I_p = 1`: if `p` has zero constant term, order `t ≥ 1`, and
`minDistinctIndexCount K p t = 1`, then `p(T_m(K)) + p(T_m(K)) = T_m(K)^{(t-1)}`. -/
theorem waring_two_of_minDistinctIndexCount_eq_one [Infinite K]
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hord : HasPolyOrder K p t) (hI : minDistinctIndexCount K p t = 1) :
    Set.image2 (· + ·) (polyImage m p) (polyImage m p) =
      (Matrix.upperTriangularFilter K m (t - 1) : Set (UpperTriangularAlg K m)) := by
  obtain ⟨i₀, hi₀⟩ := (minDistinctIndexCount_eq_one_iff ht).mp hI
  exact waring_two_of_forall_cyclicShift_mipPoly_ne_zero hp ht
    (hord.satisfiesPoly_of_le hp ht le_rfl) (fun _ ↦ i₀) (fun _ ↦ hi₀)

/-- Waring-2 decomposition under cyclic nonvanishing: if `p` has zero constant term, order `t ≥ 1`,
and some tuple `idx : Fin t → Fin n` has all cyclic-shift multi-index polynomials nonzero, then
`p(T_m(K)) + p(T_m(K)) = T_m(K)^{(t-1)}`. -/
theorem waring_two_of_cyclic_mipPoly_ne_zero [Infinite K]
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hord : HasPolyOrder K p t)
    (hcyc : ∃ idx : Fin t → Fin n,
      ∀ q : Fin t, mipPoly p (fun s : Fin t ↦ idx ⟨(s.val + q.val) % t, Nat.mod_lt _ ht⟩) ≠ 0) :
    Set.image2 (· + ·) (polyImage m p) (polyImage m p) =
      (Matrix.upperTriangularFilter K m (t - 1) : Set (UpperTriangularAlg K m)) := by
  obtain ⟨idx, hidx⟩ := hcyc
  exact waring_two_of_forall_cyclicShift_mipPoly_ne_zero hp ht
    (hord.satisfiesPoly_of_le hp ht le_rfl) idx hidx

end CyclicEngine

end Papers.arxiv_2206_08827
