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
public import Papers.arxiv_2206_08827.WaringCyclic

/-!
# General Waring Bound and Order-2 Decomposition on Upper Triangular Matrix Algebras

Formalization of the general Waring bound and order-$2$ Waring-type sumset decompositions on
$T_m(K)$ from `Papers/arxiv-2206.08827` (*The image of polynomials and Waring type problems on
upper triangular matrix algebras*, Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`),
proved under standard Lean axioms and scoped strictly inside `namespace Papers.arxiv_2206_08827`:

1. **General Waring bound $d = \min\{t, m - t\}$ (`GeneralWaring`)**:
   - Simultaneous residue-class lexicographic recursion proving
     `kFoldSum (polyImage m p) (min t (m - t)) = Matrix.upperTriangularFilter K m (t - 1)` for all
     `1 ≤ t` and `m : ℕ` without assuming $I_p \ge 2$ or splitting nonzero superdiagonals.
2. **Order-2 proposition and direct-evaluation repair (`OrderTwo`)**:
   - `waring_two_of_hasPolyOrder_two`: $p(T_m(K)) + p(T_m(K)) = T_m(K)^{(1)}$ for every order-$2$
     polynomial.
   - `polyImage_eq_filter_one_of_order_two_asymmetric`: direct single-evaluation surjectivity onto
     $T_m(K)^{(1)}$ in the asymmetric order-$2$ case (`p_{i₀, j₀} ≠ 0`, `p_{j₀, i₀} = p_{i₀, i₀} =
     p_{j₀, j₀} = 0`).

## Main declarations

- `Papers.arxiv_2206_08827.kFoldSum_polyImage_eq_upperTriangularFilter`
- `Papers.arxiv_2206_08827.waring_two_of_hasPolyOrder_two`
- `Papers.arxiv_2206_08827.polyImage_eq_filter_one_of_order_two_asymmetric`

## Source correspondence

- `sec_waring.tex` (`\label{prop:Waring-ord=t}`, lines 630–686):
  `kFoldSum_polyImage_eq_upperTriangularFilter`.
- `sec_waring.tex` (order-$2$ proposition, lines 688–710):
  `waring_two_of_hasPolyOrder_two`, `polyImage_eq_filter_one_of_order_two_asymmetric`.

## Formalization Notes

Two intermediate proof constructions in `sec_waring.tex` fail as written while the propositions
themselves hold (witnessed in `Papers.arxiv_2206_08827.WaringCounterexamples`): (1) in
`sec_waring.tex` (lines 496–537 and 639–680), the claim $p(u^{(1)}) = X_1$ fails because
off-diagonal entries placed for row $1$ spill into row $2$ whenever a cyclic shift multi-index
polynomial is nonzero, and we instead solve all $d = \min\{t, m - t\}$ residue tuples
simultaneously by lexicographic `(gap, row)` recursion; (2) in `sec_waring.tex` (lines 698–709),
setting all off-diagonal entries of $u_{j_0}$ to $1$ and solving $u_{i_0}$ leaves $p(u)_{0, 2}$
independent of $u_{i_0}(1, 2)$, whereas swapping the roles of $u_{i_0}$ and $u_{j_0}$ gives
$p(T_m(K)) = T_m(K)^{(1)}$ directly.
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

/-! ### 1. General Waring theorem `d = min t (m - t)` -/

section GeneralWaring

variable {K : Type*} [Field K] {n m t d : ℕ}

private def residueTuple (v : Fin m → Fin n → K) (idx : Fin t → Fin n) (ht : 1 ≤ t)
    (a : Fin d) (Y : Fin m → Fin m → K) : Fin n → UpperTriangularAlg K m :=
  fun i ↦
    ⟨Matrix.of fun α β ↦
      if α = β then v α i
      else if α < β then
        if (α.val + 1) % t = a.val then
          if t - 1 ≤ α.val ∧ i = idx ⟨t - 1, by omega⟩ then Y α β else 0
        else if β.val = α.val + 1 ∧ i = idx ⟨(α.val + t - a.val) % t, Nat.mod_lt _ ht⟩ then 1
        else 0
      else 0,
    by
      intro α β hβα
      change β < α at hβα
      have hne : α ≠ β := ne_of_gt hβα
      have hnotlt : ¬ α < β := not_lt_of_gt hβα
      simp [hne, hnotlt]⟩

private lemma residueTuple_apply_diag (v : Fin m → Fin n → K) (idx : Fin t → Fin n) (ht : 1 ≤ t)
    (a : Fin d) (Y : Fin m → Fin m → K) (i : Fin n) (α : Fin m) :
    (residueTuple v idx ht a Y i : Matrix (Fin m) (Fin m) K) α α = v α i := by
  simp [residueTuple]

private lemma residueTuple_apply_of_lt (v : Fin m → Fin n → K) (idx : Fin t → Fin n) (ht : 1 ≤ t)
    (a : Fin d) (Y : Fin m → Fin m → K) (i : Fin n) {α β : Fin m} (hαβ : α < β) :
    (residueTuple v idx ht a Y i : Matrix (Fin m) (Fin m) K) α β =
      if (α.val + 1) % t = a.val then
        if t - 1 ≤ α.val ∧ i = idx ⟨t - 1, by omega⟩ then Y α β else 0
      else if β.val = α.val + 1 ∧ i = idx ⟨(α.val + t - a.val) % t, Nat.mod_lt _ ht⟩ then 1
      else 0 := by
  have hne : α ≠ β := ne_of_lt hαβ
  simp [residueTuple, hne, hαβ]

private lemma residueTuple_congr_of_lt {v : Fin m → Fin n → K} {idx : Fin t → Fin n} {ht : 1 ≤ t}
    {a : Fin d} {Y₁ Y₂ : Fin m → Fin m → K} {α β : Fin m} (hαβ : α < β)
    (hY : t - 1 ≤ α.val → (α.val + 1) % t = a.val → Y₁ α β = Y₂ α β) (i : Fin n) :
    (residueTuple v idx ht a Y₁ i : Matrix (Fin m) (Fin m) K) α β =
      (residueTuple v idx ht a Y₂ i : Matrix (Fin m) (Fin m) K) α β := by
  rw [residueTuple_apply_of_lt _ _ _ _ _ _ hαβ, residueTuple_apply_of_lt _ _ _ _ _ _ hαβ]
  by_cases hmod : (α.val + 1) % t = a.val
  · simp only [hmod, ↓reduceIte]
    by_cases hcond : t - 1 ≤ α.val ∧ i = idx ⟨t - 1, by omega⟩
    · simp only [hcond, hY hcond.1 hmod]
    · simp only [hcond, ↓reduceIte]
  · simp only [hmod, ↓reduceIte]

private lemma lift_residueTuple_congr_of_le_rank {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n) (a : Fin d) {Y₁ Y₂ : Fin m → Fin m → K}
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    (hagree : ∀ k' β' : Fin m, t - 1 ≤ k'.val → k' < β' →
      m * (β'.val - k'.val) + k'.val ≤ m * (β.val - k₀.val) + k₀.val → Y₁ k' β' = Y₂ k' β') :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    (FreeAlgebra.lift K (residueTuple v idx ht a Y₁) p : Matrix (Fin m) (Fin m) K) γ β =
      (FreeAlgebra.lift K (residueTuple v idx ht a Y₂) p : Matrix (Fin m) (Fin m) K) γ β :=
  lift_entry_congr_of_le_rank hp ht hsat hk₀ hkβ
    (fun i α ↦ by rw [residueTuple_apply_diag, residueTuple_apply_diag])
    (fun i _ _ hlt hrk ↦ residueTuple_congr_of_lt hlt (fun hle _ ↦ hagree _ _ hle hlt hrk) i)

private lemma lift_residueTuple_congr_of_ne_residue {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n) {a : Fin d} {Y₁ Y₂ : Fin m → Fin m → K}
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    (hne : (k₀.val + 1) % t ≠ a.val)
    (hagree : ∀ k' β' : Fin m, t - 1 ≤ k'.val → k' < β' →
      m * (β'.val - k'.val) + k'.val < m * (β.val - k₀.val) + k₀.val → Y₁ k' β' = Y₂ k' β') :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    (FreeAlgebra.lift K (residueTuple v idx ht a Y₁) p : Matrix (Fin m) (Fin m) K) γ β =
      (FreeAlgebra.lift K (residueTuple v idx ht a Y₂) p : Matrix (Fin m) (Fin m) K) γ β :=
  lift_entry_congr_of_le_rank hp ht hsat hk₀ hkβ
    (fun i α ↦ by rw [residueTuple_apply_diag, residueTuple_apply_diag])
    (fun i α β' hlt hrk ↦ residueTuple_congr_of_lt hlt (fun hle' hmod ↦ hagree _ _ hle' hlt
      (lt_of_le_of_ne hrk fun heq ↦ by
        have hαk : α.val = k₀.val := by
          have h1 := congrArg (· % m) heq
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt α.isLt, Nat.mod_eq_of_lt k₀.isLt] at h1
          exact h1
        rw [hαk] at hmod
        exact hne hmod)) i)

private lemma residueTuple_etaStar_entry_of_lt (v : Fin m → Fin n → K) (idx : Fin t → Fin n)
    (ht : 1 ≤ t) {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    {a₀ : Fin d} (ha₀ : a₀.val = (k₀.val - (t - 1)) % t) (Y : Fin m → Fin m → K)
    (i : Fin n) {j : Fin t} (hj : j.val < t - 1) :
    (residueTuple v idx ht a₀ Y i : Matrix (Fin m) (Fin m) K)
      (etaStar ht hk₀ hkβ j.castSucc) (etaStar ht hk₀ hkβ j.succ) =
      if i = idx j then 1 else 0 := by
  have hlt : etaStar ht hk₀ hkβ j.castSucc < etaStar ht hk₀ hkβ j.succ :=
    strictMono_etaStar ht hk₀ hkβ Fin.castSucc_lt_succ
  rw [residueTuple_apply_of_lt _ _ _ _ _ _ hlt, etaStar_castSucc, etaStar_succ_of_lt ht hk₀ hkβ hj]
  set γv : ℕ := k₀.val - (t - 1)
  have hmod_ne : (γv + j.val + 1) % t ≠ a₀.val := by
    rw [ha₀]
    intro heq
    have h1 : (γv % t + (j.val + 1)) % t = γv % t := by
      rw [Nat.mod_add_mod, ← add_assoc]; exact heq
    have h2 : γv % t < t := Nat.mod_lt _ ht
    have h3 : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h4 : j.val + 1 < t := by omega
    by_cases hsum : γv % t + (j.val + 1) < t
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have hsub : γv % t + (j.val + 1) - t < t := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h1
      omega
  have hidx_eq : (γv + j.val + t - a₀.val) % t = j.val := by
    have hdiv := Nat.div_add_mod γv t
    have ha_lt : a₀.val < t := ha₀ ▸ Nat.mod_lt _ ht
    have hrew : γv + j.val + t - a₀.val = j.val + t * (γv / t + 1) := by
      rw [ha₀]
      have : t * (γv / t) + γv % t = γv := hdiv
      rw [Nat.mul_add, mul_one]
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hfin : (⟨(k₀.val - (t - 1) + j.val + t - a₀.val) % t, Nat.mod_lt _ ht⟩ : Fin t) = j :=
    Fin.ext hidx_eq
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod_ne)]
  simp only [true_and, hfin]

private lemma residueTuple_etaStar_entry_last (v : Fin m → Fin n → K) (idx : Fin t → Fin n)
    (ht : 1 ≤ t) {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    {a₀ : Fin d} (ha₀ : a₀.val = (k₀.val - (t - 1)) % t) (Y : Fin m → Fin m → K) (i : Fin n) :
    (residueTuple v idx ht a₀ Y i : Matrix (Fin m) (Fin m) K)
      (etaStar ht hk₀ hkβ (⟨t - 1, by omega⟩ : Fin t).castSucc)
      (etaStar ht hk₀ hkβ (⟨t - 1, by omega⟩ : Fin t).succ) =
      if i = idx ⟨t - 1, by omega⟩ then Y k₀ β else 0 := by
  have hstep := etaStar_last_step ht hk₀ hkβ
  rw [hstep.1, hstep.2, residueTuple_apply_of_lt _ _ _ _ _ _ hkβ]
  have hmod : (k₀.val + 1) % t = a₀.val := by
    rw [ha₀]
    have hrew : k₀.val + 1 = (k₀.val - (t - 1)) + t := by omega
    rw [hrew, Nat.add_mod_right]
  simp only [hmod, ↓reduceIte, hk₀, true_and]

private lemma polyWeightEntry_residueTuple_etaStar_term (p : FreeAlgebra K (Fin n))
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n) (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    {a₀ : Fin d} (ha₀ : a₀.val = (k₀.val - (t - 1)) % t) (Y : Fin m → Fin m → K) :
    let η := etaStar ht hk₀ hkβ
    ∑ idx' : Fin t → Fin n,
      MvPolynomial.eval
        (fun q : Fin (t + 1) × Fin n ↦
          (residueTuple v idx ht a₀ Y q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1))
        (mipPoly p idx') *
      ∏ s : Fin t,
        (residueTuple v idx ht a₀ Y (idx' s) : Matrix (Fin m) (Fin m) K)
          (η s.castSucc) (η s.succ) =
      MvPolynomial.eval (Function.uncurry (v ∘ η)) (mipPoly p idx) * Y k₀ β := by
  intro η
  have hfac : ∀ (idx' : Fin t → Fin n) (s : Fin t),
      (residueTuple v idx ht a₀ Y (idx' s) : Matrix (Fin m) (Fin m) K)
        (η s.castSucc) (η s.succ) =
        if idx' s = idx s then (if s.val < t - 1 then 1 else Y k₀ β) else 0 := by
    intro idx' s
    by_cases hs : s.val < t - 1
    · rw [residueTuple_etaStar_entry_of_lt v idx ht hk₀ hkβ ha₀ Y (idx' s) hs]
      simp [hs]
    · have hseq : s = ⟨t - 1, by omega⟩ := Fin.ext (by have := s.isLt; dsimp only; omega)
      rw [hseq, residueTuple_etaStar_entry_last v idx ht hk₀ hkβ ha₀ Y (idx' _)]
      simp
  rw [Finset.sum_eq_single idx]
  · have hdiag : (fun q : Fin (t + 1) × Fin n ↦
        (residueTuple v idx ht a₀ Y q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1)) =
        Function.uncurry (v ∘ η) :=
      funext fun ⟨s, i⟩ ↦ by simp [residueTuple_apply_diag]
    rw [hdiag]
    congr 1
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [Fin.prod_univ_castSucc]
    have hprod1 : ∏ j : Fin t', (residueTuple v idx ht a₀ Y (idx j.castSucc) :
        Matrix (Fin m) (Fin m) K) (η j.castSucc.castSucc) (η j.castSucc.succ) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        rw [hfac idx j.castSucc]; simp [j.isLt]
    have hlast : (residueTuple v idx ht a₀ Y (idx (Fin.last t')) : Matrix (Fin m) (Fin m) K)
        (η (Fin.last t').castSucc) (η (Fin.last t').succ) = Y k₀ β := by
      rw [hfac idx (Fin.last t')]; simp
    rw [hprod1, one_mul, hlast]
  · intro idx' _ hne
    have hex : ∃ s : Fin t, idx' s ≠ idx s := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨s, hs⟩ := hex
    have h0 : (residueTuple v idx ht a₀ Y (idx' s) : Matrix (Fin m) (Fin m) K)
        (η s.castSucc) (η s.succ) = 0 := by
      rw [hfac idx' s]
      simp only [hs, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_univ s) h0, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ idx) hmem

private lemma sum_lift_residueTuple_eq_mul_add_prev {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (v : Fin m → Fin n → K) (idx : Fin t → Fin n)
    (hdm : d = min t (m - t)) {Y Y_prev : Fin m → Fin m → K}
    {k₀ β : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    (hagree : ∀ k' β' : Fin m, t - 1 ≤ k'.val → k' < β' →
      m * (β'.val - k'.val) + k'.val < m * (β.val - k₀.val) + k₀.val →
      Y k' β' = Y_prev k' β')
    (hprev0 : Y_prev k₀ β = 0) :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    ∑ a : Fin d, (FreeAlgebra.lift K (residueTuple v idx ht a Y) p : Matrix (Fin m) (Fin m) K)
        γ β =
      MvPolynomial.eval (Function.uncurry (v ∘ etaStar ht hk₀ hkβ)) (mipPoly p idx) * Y k₀ β +
        ∑ a : Fin d,
          (FreeAlgebra.lift K (residueTuple v idx ht a Y_prev) p : Matrix (Fin m) (Fin m) K)
            γ β := by
  intro γ
  have hγ : γ.val = k₀.val - (t - 1) := rfl
  have hγ_lt : γ.val < m - t := by
    have : k₀.val < β.val := hkβ
    have : β.val < m := β.isLt
    omega
  have ha₀_lt : γ.val % t < d := by
    rw [hdm]
    exact lt_min (Nat.mod_lt _ ht) (lt_of_le_of_lt (Nat.mod_le _ _) hγ_lt)
  let a₀ : Fin d := ⟨γ.val % t, ha₀_lt⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have hother : ∑ a ∈ Finset.univ.erase a₀,
      (FreeAlgebra.lift K (residueTuple v idx ht a Y) p : Matrix (Fin m) (Fin m) K) γ β =
      ∑ a ∈ Finset.univ.erase a₀,
        (FreeAlgebra.lift K (residueTuple v idx ht a Y_prev) p : Matrix (Fin m) (Fin m) K) γ β := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have hmod_ne : (k₀.val + 1) % t ≠ a.val := by
      have hrew : k₀.val + 1 = γ.val + t := by omega
      rw [hrew, Nat.add_mod_right]
      exact fun h ↦ hane (Fin.ext h.symm)
    exact lift_residueTuple_congr_of_ne_residue hp ht hsat v idx hk₀ hkβ hmod_ne hagree
  rw [hother, ← add_assoc]
  congr 1
  have h := lift_entry_add_etaStar_eq_of_lt_rank hp ht hsat hk₀ hkβ
    (u₁ := residueTuple v idx ht a₀ Y) (u₂ := residueTuple v idx ht a₀ Y_prev)
    (fun i α ↦ by rw [residueTuple_apply_diag, residueTuple_apply_diag])
    (fun i _ _ hlt hrk ↦ residueTuple_congr_of_lt hlt (fun hle _ ↦ hagree _ _ hle hlt hrk) i)
  dsimp only at h
  rw [polyWeightEntry_residueTuple_etaStar_term p v idx ht hk₀ hkβ rfl Y,
    polyWeightEntry_residueTuple_etaStar_term p v idx ht hk₀ hkβ rfl Y_prev,
    hprev0, mul_zero, add_zero] at h
  exact h

private noncomputable def residueYStep (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (idx : Fin t → Fin n) (ht : 1 ≤ t) (d : ℕ) (X : UpperTriangularAlg K m) :
    ℕ → Fin m → Fin m → K
  | 0, _, _ => 0
  | N + 1, k, β =>
    if h : t - 1 ≤ k.val ∧ k < β ∧ m * (β.val - k.val) + k.val = N then
      let γ : Fin m := ⟨k.val - (t - 1), by omega⟩
      (MvPolynomial.eval (Function.uncurry (v ∘ etaStar ht h.1 h.2.1)) (mipPoly p idx))⁻¹ *
        ((X : Matrix (Fin m) (Fin m) K) γ β -
          ∑ a : Fin d,
            (FreeAlgebra.lift K (residueTuple v idx ht a (residueYStep p v idx ht d X N)) p :
              Matrix (Fin m) (Fin m) K) γ β)
    else residueYStep p v idx ht d X N k β

private lemma residueYStep_eq_of_lt (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (idx : Fin t → Fin n) (ht : 1 ≤ t) (d : ℕ) (X : UpperTriangularAlg K m)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {k β : Fin m}
    (hrank : m * (β.val - k.val) + k.val < M₁) :
    residueYStep p v idx ht d X M₂ k β = residueYStep p v idx ht d X M₁ k β := by
  induction M₂, hM using Nat.le_induction with
  | base => rfl
  | succ N hMN ih =>
    rw [residueYStep]
    have hne : ¬ (t - 1 ≤ k.val ∧ k < β ∧ m * (β.val - k.val) + k.val = N) := fun h ↦ by omega
    simp only [hne, ↓reduceDIte]
    exact ih

private lemma residueYStep_eq_zero_of_le (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (idx : Fin t → Fin n) (ht : 1 ≤ t) (d : ℕ) (X : UpperTriangularAlg K m)
    (N : ℕ) {k β : Fin m} (hrank : N ≤ m * (β.val - k.val) + k.val) :
    residueYStep p v idx ht d X N k β = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [residueYStep]
    have hne : ¬ (t - 1 ≤ k.val ∧ k < β ∧ m * (β.val - k.val) + k.val = N) := fun h ↦ by omega
    simp only [hne, ↓reduceDIte]
    exact ih (by omega)

/-- **General Waring theorem** for upper-triangular matrix algebras: over any infinite field `K`,
if `p` has zero constant term and positive order `t ≥ 1`, then the `min t (m - t)`-fold sumset of
`polyImage m p` equals `Matrix.upperTriangularFilter K m (t - 1)`. -/
theorem kFoldSum_polyImage_eq_upperTriangularFilter [Infinite K]
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hord : HasPolyOrder K p t) :
    kFoldSum (polyImage m p) (min t (m - t)) =
      (Matrix.upperTriangularFilter K m (t - 1) : Set (UpperTriangularAlg K m)) := by
  have hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p :=
    hord.satisfiesPoly_of_le hp ht le_rfl
  by_cases hmt : m ≤ t
  · have hmin : min t (m - t) = 0 := by omega
    rw [hmin, kFoldSum_zero, Matrix.upperTriangularFilter_eq_bot (by omega)]
    ext A
    simp only [Set.mem_singleton_iff, SetLike.mem_coe, TwoSidedIdeal.mem_bot]
  · push Not at hmt
    set d : ℕ := min t (m - t) with hd_def
    refine Set.Subset.antisymm
      (kFoldSum_subset_of_twoSidedIdeal
        (polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp ht hsat) d)
      fun X hX ↦ ?_
    rw [mem_kFoldSum_iff]
    obtain ⟨idx, hidx⟩ := exists_mipPoly_ne_zero_of_hasPolyOrder hp ht hord
    obtain ⟨v, hv'⟩ := exists_forall_inj_eval_ne_zero_finset {mipPoly p idx} (by simpa using hidx) m
    have hv : ∀ σ : Fin (t + 1) ↪ Fin m,
        MvPolynomial.eval (Function.uncurry (v ∘ σ)) (mipPoly p idx) ≠ 0 :=
      fun σ ↦ hv' (mipPoly p idx) (Finset.mem_singleton_self _) σ
    let Y := residueYStep p v idx ht d X (m * m)
    refine ⟨fun a : Fin d ↦ FreeAlgebra.lift K (residueTuple v idx ht a Y) p,
      fun a ↦ ⟨residueTuple v idx ht a Y, rfl⟩, ?_⟩
    apply Subtype.ext
    ext γ β
    rw [show ((∑ a : Fin d, FreeAlgebra.lift K (residueTuple v idx ht a Y) p :
          UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K) =
        ∑ a : Fin d, (FreeAlgebra.lift K (residueTuple v idx ht a Y) p :
          Matrix (Fin m) (Fin m) K) from
      map_sum (UpperTriangularAlg K m).val _ _, Matrix.sum_apply]
    by_cases hgap : β.val < γ.val + t
    · have hX0 := Matrix.mem_upperTriangularFilter_iff.mp hX γ β (by omega)
      rw [hX0]
      exact Finset.sum_eq_zero fun a _ ↦
        Matrix.mem_upperTriangularFilter_iff.mp
          (lift_mem_upperTriangularFilter_of_satisfiesPoly hp ht hsat (residueTuple v idx ht a Y))
          γ β (by omega)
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
      have hcongr : ∑ a : Fin d,
          (FreeAlgebra.lift K (residueTuple v idx ht a Y) p : Matrix (Fin m) (Fin m) K) γ β =
          ∑ a : Fin d,
            (FreeAlgebra.lift K
              (residueTuple v idx ht a (residueYStep p v idx ht d X (N + 1))) p :
                Matrix (Fin m) (Fin m) K) γ β := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h := lift_residueTuple_congr_of_le_rank hp ht hsat v idx a hk₀ hkβ
          (Y₁ := Y) (Y₂ := residueYStep p v idx ht d X (N + 1))
          fun k' β' _ _ hrk ↦ residueYStep_eq_of_lt p v idx ht d X (Nat.succ_le_of_lt hN_lt)
            (Nat.lt_succ_of_le hrk)
        rwa [hγeq] at h
      rw [hcongr]
      have hstep := sum_lift_residueTuple_eq_mul_add_prev hp ht hsat v idx hd_def hk₀ hkβ
        (Y := residueYStep p v idx ht d X (N + 1)) (Y_prev := residueYStep p v idx ht d X N)
        (fun k' β' _ _ hrk ↦ residueYStep_eq_of_lt p v idx ht d X (Nat.le_succ N) hrk)
        (residueYStep_eq_zero_of_le p v idx ht d X N le_rfl)
      rw [hγeq] at hstep
      rw [hstep]
      have hcond : t - 1 ≤ k₀.val ∧ k₀ < β ∧ m * (β.val - k₀.val) + k₀.val = N := ⟨hk₀, hkβ, rfl⟩
      have hYval : residueYStep p v idx ht d X (N + 1) k₀ β =
          (MvPolynomial.eval (Function.uncurry (v ∘ etaStar ht hk₀ hkβ)) (mipPoly p idx))⁻¹ *
            ((X : Matrix (Fin m) (Fin m) K) γ β -
              ∑ a : Fin d,
                (FreeAlgebra.lift K
                  (residueTuple v idx ht a (residueYStep p v idx ht d X N)) p :
                    Matrix (Fin m) (Fin m) K) γ β) := by
        rw [residueYStep]
        split_ifs
        dsimp only
        rw [hγeq]
      have hlam : MvPolynomial.eval (Function.uncurry (v ∘ etaStar ht hk₀ hkβ))
          (mipPoly p idx) ≠ 0 :=
        hv ⟨etaStar ht hk₀ hkβ, (strictMono_etaStar ht hk₀ hkβ).injective⟩
      rw [hYval, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul, sub_add_cancel]

end GeneralWaring

/-! ### 2. Order-2 proposition and direct-evaluation repair -/

section OrderTwo

variable {K : Type*} [Field K] {n m : ℕ}

/-- Every order-`2` zero-constant-term polynomial over an infinite field `K` satisfies
`p(T_m(K)) + p(T_m(K)) = T_m(K)^{(1)}`. -/
theorem waring_two_of_hasPolyOrder_two [Infinite K] {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (hord : HasPolyOrder K p 2) :
    Set.image2 (· + ·) (polyImage m p) (polyImage m p) =
      (Matrix.upperTriangularFilter K m 1 : Set (UpperTriangularAlg K m)) := by
  have hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p :=
    hord.satisfiesPoly_of_le hp (by decide) le_rfl
  rw [← kFoldSum_two]
  refine Set.Subset.antisymm
    (kFoldSum_subset_of_twoSidedIdeal
      (polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat) 2) ?_
  rw [← kFoldSum_polyImage_eq_upperTriangularFilter (m := m) hp (by decide : 1 ≤ 2) hord]
  exact kFoldSum_mono_right (zero_mem_polyImage_of_hasZeroConstTerm hp) (Nat.min_le_left 2 (m - 2))

private def asymTuple (v : Fin m → Fin n → K) (i₀ j₀ : Fin n) (Y : Fin m → Fin m → K) :
    Fin n → UpperTriangularAlg K m :=
  fun i ↦
    ⟨Matrix.of fun α β ↦
      if α = β then v α i
      else if α < β then
        if i = i₀ then
          if β.val = α.val + 1 then 1 else 0
        else if i = j₀ then Y α β
        else 0
      else 0,
    by
      intro α β hβα
      change β < α at hβα
      have hne : α ≠ β := ne_of_gt hβα
      have hnotlt : ¬ α < β := not_lt_of_gt hβα
      simp [hne, hnotlt]⟩

private lemma asymTuple_apply_diag (v : Fin m → Fin n → K) (i₀ j₀ : Fin n)
    (Y : Fin m → Fin m → K) (i : Fin n) (α : Fin m) :
    (asymTuple v i₀ j₀ Y i : Matrix (Fin m) (Fin m) K) α α = v α i := by
  simp [asymTuple]

private lemma asymTuple_apply_of_lt (v : Fin m → Fin n → K) (i₀ j₀ : Fin n)
    (Y : Fin m → Fin m → K) (i : Fin n) {α β : Fin m} (hαβ : α < β) :
    (asymTuple v i₀ j₀ Y i : Matrix (Fin m) (Fin m) K) α β =
      if i = i₀ then
        if β.val = α.val + 1 then 1 else 0
      else if i = j₀ then Y α β
      else 0 := by
  have hne : α ≠ β := ne_of_lt hαβ
  simp [asymTuple, hne, hαβ]

private lemma polyWeightEntry_asymTuple_two {p : FreeAlgebra K (Fin n)}
    (v : Fin m → Fin n → K) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀)
    (h10 : mipPoly p ![j₀, i₀] = 0) (h00 : mipPoly p ![i₀, i₀] = 0)
    (h11 : mipPoly p ![j₀, j₀] = 0) (Y : Fin m → Fin m → K)
    {γ β : Fin m} (hγβ : γ.val + 2 ≤ β.val) :
    let k₀ : Fin m := ⟨γ.val + 1, by omega⟩
    polyWeightEntry (asymTuple v i₀ j₀ Y) p γ β 2 =
      MvPolynomial.eval (Function.uncurry (v ∘ ![γ, k₀, β])) (mipPoly p ![i₀, j₀]) * Y k₀ β := by
  intro k₀
  rw [polyWeightEntry_def]
  have hη_mem : ![γ, k₀, β] ∈ strictChains m γ β 2 := by
    rw [mem_strictChains_iff]
    refine ⟨Fin.strictMono_iff_lt_succ.mpr fun s ↦ ?_, rfl, rfl⟩
    fin_cases s
    · exact Fin.mk_lt_mk.mpr (by omega)
    · exact Fin.mk_lt_mk.mpr (by omega)
  have hinner : ∀ η ∈ strictChains m γ β 2,
      ∑ idx' : Fin 2 → Fin n,
        MvPolynomial.eval
          (fun q : Fin 3 × Fin n ↦
            (asymTuple v i₀ j₀ Y q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1))
          (mipPoly p idx') *
        ∏ s : Fin 2,
          (asymTuple v i₀ j₀ Y (idx' s) : Matrix (Fin m) (Fin m) K) (η s.castSucc) (η s.succ) =
      MvPolynomial.eval (Function.uncurry (v ∘ η)) (mipPoly p ![i₀, j₀]) *
        ((if (η 1).val = γ.val + 1 then 1 else 0) * Y (η 1) β) := by
    intro η hη
    have hη' := mem_strictChains_iff.mp hη
    have h01 : η 0 < η 1 := hη'.1 (by decide)
    have h12 : η 1 < η 2 := hη'.1 (by decide)
    rw [Finset.sum_eq_single ![i₀, j₀]]
    · have hdiag : (fun q : Fin 3 × Fin n ↦
          (asymTuple v i₀ j₀ Y q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1)) =
          Function.uncurry (v ∘ η) :=
        funext fun ⟨a, i⟩ ↦ by simp [asymTuple_apply_diag]
      rw [hdiag, Fin.prod_univ_two]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [asymTuple_apply_of_lt _ _ _ _ _ h01, asymTuple_apply_of_lt _ _ _ _ _ h12]
      have h2 : η 2 = β := hη'.2.2
      simp only [↓reduceIte, hij.symm, hη'.2.1, h2]
    · intro idx' _ hne
      by_cases h0 : idx' 0 = i₀ ∨ idx' 0 = j₀
      · by_cases h1 : idx' 1 = i₀ ∨ idx' 1 = j₀
        · rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
          · have : idx' = ![i₀, i₀] := funext fun s ↦ by fin_cases s <;> simp [h0a, h1a]
            rw [this, h00, map_zero, zero_mul]
          · exfalso
            exact hne (funext fun s ↦ by fin_cases s <;> simp [h0a, h1b])
          · have : idx' = ![j₀, i₀] := funext fun s ↦ by fin_cases s <;> simp [h0b, h1a]
            rw [this, h10, map_zero, zero_mul]
          · have : idx' = ![j₀, j₀] := funext fun s ↦ by fin_cases s <;> simp [h0b, h1b]
            rw [this, h11, map_zero, zero_mul]
        · push Not at h1
          rw [Fin.prod_univ_two]
          simp only [Fin.castSucc_one, Fin.succ_one_eq_two]
          rw [asymTuple_apply_of_lt _ _ _ _ _ h12]
          simp [h1.1, h1.2]
      · push Not at h0
        rw [Fin.prod_univ_two]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        rw [asymTuple_apply_of_lt _ _ _ _ _ h01]
        simp [h0.1, h0.2]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single ![γ, k₀, β]]
  · simp [k₀]
  · intro η hη hne
    have hη' := mem_strictChains_iff.mp hη
    have h1ne : (η 1).val ≠ γ.val + 1 := by
      intro h1
      apply hne
      funext s
      fin_cases s
      · exact hη'.2.1
      · exact Fin.ext h1
      · exact hη'.2.2
    simp [h1ne]
  · intro hnot
    exact absurd hη_mem hnot

private lemma polyWeightEntry_asymTuple_congr_of_three_le {p : FreeAlgebra K (Fin n)}
    (v : Fin m → Fin n → K) (i₀ j₀ : Fin n) {Y₁ Y₂ : Fin m → Fin m → K}
    {γ β : Fin m} {r : ℕ} (hr : 3 ≤ r)
    (hagree : ∀ a b : Fin m, a < b → b.val - a.val < β.val - (γ.val + 1) → Y₁ a b = Y₂ a b) :
    polyWeightEntry (asymTuple v i₀ j₀ Y₁) p γ β r =
      polyWeightEntry (asymTuple v i₀ j₀ Y₂) p γ β r := by
  rw [polyWeightEntry_def, polyWeightEntry_def]
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun idx' _ ↦ ?_
  congr 1
  · exact congrArg (fun f ↦ MvPolynomial.eval f (mipPoly p idx'))
      (funext fun ⟨a, i⟩ ↦ by simp [asymTuple_apply_diag])
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hη' := mem_strictChains_iff.mp hη
    have hlt : η s.castSucc < η s.succ := hη'.1 Fin.castSucc_lt_succ
    have hlo := strictMono_fin_diff_le hη'.1 (Fin.zero_le s.castSucc)
    have hhi := strictMono_fin_diff_le hη'.1 (Fin.le_last s.succ)
    rw [hη'.2.1] at hlo
    rw [hη'.2.2] at hhi
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at hlo hhi
    have hgap : (η s.succ).val - (η s.castSucc).val < β.val - (γ.val + 1) := by omega
    rw [asymTuple_apply_of_lt _ _ _ _ _ hlt, asymTuple_apply_of_lt _ _ _ _ _ hlt]
    by_cases hi : idx' s = i₀
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      by_cases hj : idx' s = j₀
      · simp only [hj, ↓reduceIte, hagree _ _ hlt hgap]
      · simp only [hj, ↓reduceIte]

private noncomputable def asymYStep (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (i₀ j₀ : Fin n) (X : UpperTriangularAlg K m) : ℕ → Fin m → Fin m → K
  | 0, _, _ => 0
  | d + 1, k, β =>
    if h : 1 ≤ k.val ∧ k < β ∧ β.val - k.val = d + 1 then
      let γ : Fin m := ⟨k.val - 1, by omega⟩
      (MvPolynomial.eval (Function.uncurry (v ∘ ![γ, k, β])) (mipPoly p ![i₀, j₀]))⁻¹ *
        ((X : Matrix (Fin m) (Fin m) K) γ β -
          (FreeAlgebra.lift K (asymTuple v i₀ j₀ (asymYStep p v i₀ j₀ X d)) p :
            Matrix (Fin m) (Fin m) K) γ β)
    else asymYStep p v i₀ j₀ X d k β

private lemma asymYStep_eq_of_le (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (i₀ j₀ : Fin n) (X : UpperTriangularAlg K m) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {k β : Fin m}
    (hgap : β.val - k.val ≤ d₁) :
    asymYStep p v i₀ j₀ X d₂ k β = asymYStep p v i₀ j₀ X d₁ k β := by
  induction d₂, hd using Nat.le_induction with
  | base => rfl
  | succ d hdd ih =>
    rw [asymYStep]
    have hne : ¬ (1 ≤ k.val ∧ k < β ∧ β.val - k.val = d + 1) := fun h ↦ by omega
    simp only [hne, ↓reduceDIte]
    exact ih

private lemma asymYStep_eq_zero_of_lt (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K)
    (i₀ j₀ : Fin n) (X : UpperTriangularAlg K m) (d : ℕ) {k β : Fin m}
    (hgap : d < β.val - k.val) :
    asymYStep p v i₀ j₀ X d k β = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [asymYStep]
    have hne : ¬ (1 ≤ k.val ∧ k < β ∧ β.val - k.val = d + 1) := fun h ↦ by omega
    simp only [hne, ↓reduceDIte]
    exact ih (by omega)

/-- Direct single-evaluation surjectivity onto `T_m(K)^{(1)}` in the asymmetric order-`2` case:
when `p` has zero constant term, order `2`, `mipPoly p ![i₀, j₀] ≠ 0`, and
`mipPoly p ![j₀, i₀] = mipPoly p ![i₀, i₀] = mipPoly p ![j₀, j₀] = 0`, we already have
`polyImage m p = Matrix.upperTriangularFilter K m 1`. -/
theorem polyImage_eq_filter_one_of_order_two_asymmetric [Infinite K]
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (hord : HasPolyOrder K p 2)
    {i₀ j₀ : Fin n} (h01 : mipPoly p ![i₀, j₀] ≠ 0) (h10 : mipPoly p ![j₀, i₀] = 0)
    (h00 : mipPoly p ![i₀, i₀] = 0) (h11 : mipPoly p ![j₀, j₀] = 0) :
    polyImage m p =
      (Matrix.upperTriangularFilter K m 1 : Set (UpperTriangularAlg K m)) := by
  have hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p :=
    hord.satisfiesPoly_of_le hp (by decide) le_rfl
  have hij : i₀ ≠ j₀ := fun h ↦ h01 (h ▸ h11)
  refine Set.Subset.antisymm
    (polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat) fun X hX ↦ ?_
  obtain ⟨v, hv'⟩ := exists_forall_inj_eval_ne_zero_finset {mipPoly p ![i₀, j₀]}
    (by simpa using h01) m
  have hv : ∀ σ : Fin 3 ↪ Fin m,
      MvPolynomial.eval (Function.uncurry (v ∘ σ)) (mipPoly p ![i₀, j₀]) ≠ 0 :=
    fun σ ↦ hv' _ (Finset.mem_singleton_self _) σ
  let Y := asymYStep p v i₀ j₀ X m
  refine ⟨asymTuple v i₀ j₀ Y, ?_⟩
  apply Subtype.ext
  ext γ β
  by_cases hgap : β.val < γ.val + 2
  · have h1 := Matrix.mem_upperTriangularFilter_iff.mp
      (lift_mem_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat (asymTuple v i₀ j₀ Y))
      γ β (by omega)
    have h2 := Matrix.mem_upperTriangularFilter_iff.mp hX γ β (by omega)
    rw [h1, h2]
  · let k₀ : Fin m := ⟨γ.val + 1, by omega⟩
    let d : ℕ := β.val - k₀.val - 1
    have hd_succ : d + 1 = β.val - k₀.val := by dsimp [d, k₀]; omega
    have hγβ_lt : γ < β := Fin.mk_lt_mk.mpr (by omega)
    have h2mem : 2 ∈ Finset.Icc 2 (β.val - γ.val) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsplit : ∀ Y' : Fin m → Fin m → K,
        (FreeAlgebra.lift K (asymTuple v i₀ j₀ Y') p : Matrix (Fin m) (Fin m) K) γ β =
          MvPolynomial.eval (Function.uncurry (v ∘ ![γ, k₀, β])) (mipPoly p ![i₀, j₀]) *
            Y' k₀ β +
          ∑ r ∈ (Finset.Icc 2 (β.val - γ.val)).erase 2,
            polyWeightEntry (asymTuple v i₀ j₀ Y') p γ β r := fun Y' ↦ by
      rw [lift_apply_eq_sum_polyWeightEntry_of_satisfiesPoly hp (by decide) hsat _ hγβ_lt,
        ← Finset.add_sum_erase _ _ h2mem,
        polyWeightEntry_asymTuple_two v hij h10 h00 h11 Y' (by omega)]
    rw [hsplit Y]
    have htail : ∑ r ∈ (Finset.Icc 2 (β.val - γ.val)).erase 2,
        polyWeightEntry (asymTuple v i₀ j₀ Y) p γ β r =
        ∑ r ∈ (Finset.Icc 2 (β.val - γ.val)).erase 2,
          polyWeightEntry (asymTuple v i₀ j₀ (asymYStep p v i₀ j₀ X d)) p γ β r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
      have hrge : 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1
      refine polyWeightEntry_asymTuple_congr_of_three_le v i₀ j₀ (by omega) fun a b _ hlt ↦ ?_
      exact asymYStep_eq_of_le p v i₀ j₀ X (by omega) (by dsimp [d, k₀]; omega)
    have hprev0 : asymYStep p v i₀ j₀ X d k₀ β = 0 :=
      asymYStep_eq_zero_of_lt p v i₀ j₀ X d (by omega)
    have hprev_eq := hsplit (asymYStep p v i₀ j₀ X d)
    rw [hprev0, mul_zero, zero_add] at hprev_eq
    rw [htail, ← hprev_eq]
    have hYm : Y k₀ β = asymYStep p v i₀ j₀ X (d + 1) k₀ β :=
      asymYStep_eq_of_le p v i₀ j₀ X (by have := β.isLt; dsimp [d, k₀]; omega) (by omega)
    have hcond : 1 ≤ k₀.val ∧ k₀ < β ∧ β.val - k₀.val = d + 1 :=
      ⟨by dsimp [k₀]; omega, Fin.mk_lt_mk.mpr (by omega), hd_succ.symm⟩
    have hγeq : (⟨k₀.val - 1, by omega⟩ : Fin m) = γ := Fin.ext (by dsimp [k₀])
    have hYval : Y k₀ β =
        (MvPolynomial.eval (Function.uncurry (v ∘ ![γ, k₀, β])) (mipPoly p ![i₀, j₀]))⁻¹ *
          ((X : Matrix (Fin m) (Fin m) K) γ β -
            (FreeAlgebra.lift K (asymTuple v i₀ j₀ (asymYStep p v i₀ j₀ X d)) p :
              Matrix (Fin m) (Fin m) K) γ β) := by
      rw [hYm, asymYStep]
      split_ifs
      dsimp only
      rw [hγeq]
    rw [hYval]
    have hmono : StrictMono (![γ, k₀, β] : Fin 3 → Fin m) :=
      Fin.strictMono_iff_lt_succ.mpr fun s ↦ by
        fin_cases s
        · exact Fin.mk_lt_mk.mpr (by omega)
        · exact Fin.mk_lt_mk.mpr (by omega)
    have hlam : MvPolynomial.eval (Function.uncurry (v ∘ ![γ, k₀, β]))
        (mipPoly p ![i₀, j₀]) ≠ 0 := hv ⟨![γ, k₀, β], hmono.injective⟩
    rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul, sub_add_cancel]

end OrderTwo

end Papers.arxiv_2206_08827
