module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import Papers.arxiv_2206_06859.Defs
public import Papers.arxiv_2206_06859.Delta03Unsolvability
public import Papers.arxiv_2206_06859.Pi03WeakApartness
public import TauCeti.Computability.Hierarchy.Basic

/-!
# Unsolvabilities Without Weak Apartness

This module formalizes Section 4 of Yuke Liao's paper (`arXiv:2206.06859v1`), removing the weak
apartness hypothesis from both the $\Delta^0_3$ unsolvability of $\mathrm{HT}^{\le 3}$ and the
$\Pi^0_3$ unsolvability of Hindman's theorem, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `removeWeakApartnessColoring`: the primitive-recursive four-coloring
  `x ↦ (mu x % 2, lam x % 2)` into `Fin 2 × Fin 2`.
- `lem_remove` and `lem_remove_fin`: any set without weak apartness fails to be a `2`-restricted
  Hindman solution for `removeWeakApartnessColoring` (and its `Fin 4` encoding).
- `delta03RestrictedColoring`, `delta03_ht_le_three_unsolvability`, and
  `delta03_ht_le_three_unsolvability_fin`: computable `8`-coloring (`Fin 2 × Fin 2 × Fin 2` and
  `Fin 8`) without any $\Delta^0_3$ `3`-restricted Hindman solution.
- `pi03FullColoring`, `pi03_ht_unsolvability`, and `pi03_ht_unsolvability_fin`: computable
  `8`-coloring (`Fin 2 × Fin 2 × Fin 2` and `Fin 8`) without any $\Pi^0_3$ Hindman solution.

## Main declarations

- `Papers.arxiv_2206_06859.finProdFin2Equiv`,
  `Papers.arxiv_2206_06859.fin2TripleEquiv`: computable product-to-`Fin` equivalences
  `Fin 2 × Fin 2 ≃ Fin 4` and `Fin 2 × Fin 2 × Fin 2 ≃ Fin 8`.
- `Papers.arxiv_2206_06859.removeWeakApartnessColoring`,
  `Papers.arxiv_2206_06859.computable_removeWeakApartnessColoring`,
  `Papers.arxiv_2206_06859.lem_remove`,
  `Papers.arxiv_2206_06859.lem_remove_fin`: computable four-coloring refuting `2`-restricted
  Hindman solutions without weak apartness.
- `Papers.arxiv_2206_06859.delta03RestrictedColoring`,
  `Papers.arxiv_2206_06859.computable_delta03RestrictedColoring`,
  `Papers.arxiv_2206_06859.delta03_ht_le_three_unsolvability`,
  `Papers.arxiv_2206_06859.delta03_ht_le_three_unsolvability_fin`: unconditional $\Delta^0_3$
  unsolvability for $\mathrm{HT}^{\le 3}_8$.
- `Papers.arxiv_2206_06859.pi03FullColoring`,
  `Papers.arxiv_2206_06859.computable_pi03FullColoring`,
  `Papers.arxiv_2206_06859.pi03_ht_unsolvability`,
  `Papers.arxiv_2206_06859.pi03_ht_unsolvability_fin`: unconditional $\Pi^0_3$ unsolvability
  for $\mathrm{HT}_8$.

## Source correspondence

- Lemma 4.1 (`\label{lem:remove}`, `mypaper_test.tex:734–751`, `arXiv:2206.06859v1`):
  `removeWeakApartnessColoring`, `primrec_removeWeakApartnessColoring`,
  `computable_removeWeakApartnessColoring`, `lem_remove`, `lem_remove_exists`, `lem_remove_fin`.
- Theorem 4.2 (`mypaper_test.tex:756–767`, `arXiv:2206.06859v1`):
  `delta03RestrictedColoring`, `computable_delta03RestrictedColoring`,
  `not_isRestrictedHindmanSolution_delta03RestrictedColoring`,
  `delta03_ht_le_three_unsolvability`, `delta03_ht_le_three_unsolvability_fin`.
- Theorem 4.3 (`mypaper_test.tex:769–779`, `arXiv:2206.06859v1`):
  `pi03FullColoring`, `computable_pi03FullColoring`,
  `not_isHindmanSolution_pi03FullColoring`, `pi03_ht_unsolvability`,
  `pi03_ht_unsolvability_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

/-! ### Finite-product color encodings and computability -/

/-- Canonical equivalence `Fin 2 × Fin 2 ≃ Fin 4` sending `(a, b)` to `2 * a + b`. -/
def finProdFin2Equiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun n := (⟨n.1 / 2, by omega⟩, ⟨n.1 % 2, by omega⟩)
  left_inv p := by
    ext <;> simp <;> omega
  right_inv n := by
    ext
    simp
    omega

/-- Unapplied unfolding identity for `finProdFin2Equiv`. -/
theorem finProdFin2Equiv_def :
    (finProdFin2Equiv : Fin 2 × Fin 2 → Fin 4) = fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `finProdFin2Equiv`. -/
theorem finProdFin2Equiv_apply (p : Fin 2 × Fin 2) :
    finProdFin2Equiv p = ⟨2 * p.1.1 + p.2.1, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `finProdFin2Equiv.symm`. -/
theorem finProdFin2Equiv_symm_apply (n : Fin 4) :
    finProdFin2Equiv.symm n = (⟨n.1 / 2, by omega⟩, ⟨n.1 % 2, by omega⟩) := by
  rfl

/-- Underlying natural-number value of `finProdFin2Equiv p`. -/
@[simp]
theorem val_finProdFin2Equiv (p : Fin 2 × Fin 2) :
    (finProdFin2Equiv p).1 = 2 * p.1.1 + p.2.1 := by
  rfl

/-- First coordinate value of `finProdFin2Equiv.symm n`. -/
@[simp]
theorem val_fst_finProdFin2Equiv_symm (n : Fin 4) :
    (finProdFin2Equiv.symm n).1.1 = n.1 / 2 := by
  rfl

/-- Second coordinate value of `finProdFin2Equiv.symm n`. -/
@[simp]
theorem val_snd_finProdFin2Equiv_symm (n : Fin 4) :
    (finProdFin2Equiv.symm n).2.1 = n.1 % 2 := by
  rfl

/-- `finProdFin2Equiv` is primitive recursive. -/
theorem primrec_finProdFin2Equiv : Primrec (finProdFin2Equiv : Fin 2 × Fin 2 → Fin 4) := by
  rw [← Primrec.fin_val_iff]
  refine (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fin_val.comp Primrec.fst))
    (Primrec.fin_val.comp Primrec.snd)).of_eq fun p ↦ ?_
  exact (val_finProdFin2Equiv p).symm

/-- `finProdFin2Equiv.symm` is primitive recursive. -/
theorem primrec_finProdFin2Equiv_symm :
    Primrec (finProdFin2Equiv.symm : Fin 4 → Fin 2 × Fin 2) := by
  refine Primrec.pair ?_ ?_
  · rw [← Primrec.fin_val_iff]
    exact (Primrec.nat_div.comp Primrec.fin_val (Primrec.const 2)).of_eq fun n ↦
      (val_fst_finProdFin2Equiv_symm n).symm
  · rw [← Primrec.fin_val_iff]
    exact (Primrec.nat_mod.comp Primrec.fin_val (Primrec.const 2)).of_eq fun n ↦
      (val_snd_finProdFin2Equiv_symm n).symm

/-- `finProdFin2Equiv` is total computable. -/
theorem computable_finProdFin2Equiv : Computable (finProdFin2Equiv : Fin 2 × Fin 2 → Fin 4) :=
  primrec_finProdFin2Equiv.to_comp

/-- `finProdFin2Equiv.symm` is total computable. -/
theorem computable_finProdFin2Equiv_symm :
    Computable (finProdFin2Equiv.symm : Fin 4 → Fin 2 × Fin 2) :=
  primrec_finProdFin2Equiv_symm.to_comp

/-- Canonical equivalence `Fin 2 × Fin 2 × Fin 2 ≃ Fin 8` sending `(a, b, c)` to
`4 * a + 2 * b + c`. -/
def fin2TripleEquiv : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 where
  toFun p := ⟨4 * p.1.1 + 2 * p.2.1.1 + p.2.2.1, by omega⟩
  invFun n := (⟨n.1 / 4, by omega⟩, ⟨(n.1 / 2) % 2, by omega⟩, ⟨n.1 % 2, by omega⟩)
  left_inv p := by
    ext <;> simp <;> omega
  right_inv n := by
    ext
    simp
    omega

/-- Unapplied unfolding identity for `fin2TripleEquiv`. -/
theorem fin2TripleEquiv_def :
    (fin2TripleEquiv : Fin 2 × Fin 2 × Fin 2 → Fin 8) =
      fun p ↦ ⟨4 * p.1.1 + 2 * p.2.1.1 + p.2.2.1, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `fin2TripleEquiv`. -/
theorem fin2TripleEquiv_apply (p : Fin 2 × Fin 2 × Fin 2) :
    fin2TripleEquiv p = ⟨4 * p.1.1 + 2 * p.2.1.1 + p.2.2.1, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `fin2TripleEquiv.symm`. -/
theorem fin2TripleEquiv_symm_apply (n : Fin 8) :
    fin2TripleEquiv.symm n =
      (⟨n.1 / 4, by omega⟩, ⟨(n.1 / 2) % 2, by omega⟩, ⟨n.1 % 2, by omega⟩) := by
  rfl

/-- Underlying natural-number value of `fin2TripleEquiv p`. -/
@[simp]
theorem val_fin2TripleEquiv (p : Fin 2 × Fin 2 × Fin 2) :
    (fin2TripleEquiv p).1 = 4 * p.1.1 + 2 * p.2.1.1 + p.2.2.1 := by
  rfl

/-- First coordinate value of `fin2TripleEquiv.symm n`. -/
@[simp]
theorem val_fst_fin2TripleEquiv_symm (n : Fin 8) :
    (fin2TripleEquiv.symm n).1.1 = n.1 / 4 := by
  rfl

/-- Second coordinate value of `fin2TripleEquiv.symm n`. -/
@[simp]
theorem val_fst_snd_fin2TripleEquiv_symm (n : Fin 8) :
    (fin2TripleEquiv.symm n).2.1.1 = (n.1 / 2) % 2 := by
  rfl

/-- Third coordinate value of `fin2TripleEquiv.symm n`. -/
@[simp]
theorem val_snd_snd_fin2TripleEquiv_symm (n : Fin 8) :
    (fin2TripleEquiv.symm n).2.2.1 = n.1 % 2 := by
  rfl

/-- `fin2TripleEquiv` is primitive recursive. -/
theorem primrec_fin2TripleEquiv :
    Primrec (fin2TripleEquiv : Fin 2 × Fin 2 × Fin 2 → Fin 8) := by
  rw [← Primrec.fin_val_iff]
  have p1 : Primrec fun p : Fin 2 × Fin 2 × Fin 2 ↦ 4 * p.1.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.fin_val.comp Primrec.fst)
  have p2 : Primrec fun p : Fin 2 × Fin 2 × Fin 2 ↦ 2 * p.2.1.1 :=
    Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd))
  have p3 : Primrec fun p : Fin 2 × Fin 2 × Fin 2 ↦ p.2.2.1 :=
    Primrec.fin_val.comp (Primrec.snd.comp Primrec.snd)
  exact ((Primrec.nat_add.comp (Primrec.nat_add.comp p1 p2) p3)).of_eq fun p ↦
    (val_fin2TripleEquiv p).symm

/-- `fin2TripleEquiv.symm` is primitive recursive. -/
theorem primrec_fin2TripleEquiv_symm :
    Primrec (fin2TripleEquiv.symm : Fin 8 → Fin 2 × Fin 2 × Fin 2) := by
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_)
  · rw [← Primrec.fin_val_iff]
    exact (Primrec.nat_div.comp Primrec.fin_val (Primrec.const 4)).of_eq fun n ↦
      (val_fst_fin2TripleEquiv_symm n).symm
  · rw [← Primrec.fin_val_iff]
    exact (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fin_val (Primrec.const 2)) (Primrec.const 2)).of_eq fun n ↦
      (val_fst_snd_fin2TripleEquiv_symm n).symm
  · rw [← Primrec.fin_val_iff]
    exact (Primrec.nat_mod.comp Primrec.fin_val (Primrec.const 2)).of_eq fun n ↦
      (val_snd_snd_fin2TripleEquiv_symm n).symm

/-- `fin2TripleEquiv` is total computable. -/
theorem computable_fin2TripleEquiv :
    Computable (fin2TripleEquiv : Fin 2 × Fin 2 × Fin 2 → Fin 8) :=
  primrec_fin2TripleEquiv.to_comp

/-- `fin2TripleEquiv.symm` is total computable. -/
theorem computable_fin2TripleEquiv_symm :
    Computable (fin2TripleEquiv.symm : Fin 8 → Fin 2 × Fin 2 × Fin 2) :=
  primrec_fin2TripleEquiv_symm.to_comp

/-! ### Lemma 4.1: Removing weak apartness via $(\mu(x) \bmod 2, \lambda(x) \bmod 2)$ -/

/-- The primitive-recursive four-coloring $c_0(x) = (\mu(x) \bmod 2, \lambda(x) \bmod 2)$ into
`Fin 2 × Fin 2` used to eliminate the weak apartness assumption. -/
def removeWeakApartnessColoring (x : ℕ) : Fin 2 × Fin 2 :=
  (⟨mu x % 2, Nat.mod_lt _ Nat.zero_lt_two⟩, ⟨lam x % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)

/-- Unapplied unfolding identity for `removeWeakApartnessColoring`. -/
theorem removeWeakApartnessColoring_def :
    removeWeakApartnessColoring = fun x ↦
      (⟨mu x % 2, Nat.mod_lt _ Nat.zero_lt_two⟩, ⟨lam x % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) := by
  rfl

/-- Pointwise evaluation of `removeWeakApartnessColoring`. -/
theorem removeWeakApartnessColoring_apply (x : ℕ) :
    removeWeakApartnessColoring x =
      (⟨mu x % 2, Nat.mod_lt _ Nat.zero_lt_two⟩, ⟨lam x % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) := by
  rfl

/-- Underlying natural-number value of the first coordinate of
`removeWeakApartnessColoring x`. -/
@[simp]
theorem val_fst_removeWeakApartnessColoring (x : ℕ) :
    (removeWeakApartnessColoring x).1.1 = mu x % 2 := by
  rfl

/-- Underlying natural-number value of the second coordinate of
`removeWeakApartnessColoring x`. -/
@[simp]
theorem val_snd_removeWeakApartnessColoring (x : ℕ) :
    (removeWeakApartnessColoring x).2.1 = lam x % 2 := by
  rfl

/-- Evaluation of `removeWeakApartnessColoring` at `0`. -/
@[simp]
theorem removeWeakApartnessColoring_zero :
    removeWeakApartnessColoring 0 = (0, 0) := by
  ext <;> simp

/-- Evaluation of `removeWeakApartnessColoring` at `1`. -/
@[simp]
theorem removeWeakApartnessColoring_one :
    removeWeakApartnessColoring 1 = (0, 0) := by
  ext <;> simp

/-- `removeWeakApartnessColoring` is primitive recursive. -/
theorem primrec_removeWeakApartnessColoring : Primrec removeWeakApartnessColoring := by
  refine Primrec.pair ?_ ?_
  · rw [← Primrec.fin_val_iff]
    exact Primrec.nat_mod.comp primrec_mu (Primrec.const 2)
  · rw [← Primrec.fin_val_iff]
    exact Primrec.nat_mod.comp primrec_lam (Primrec.const 2)

/-- `removeWeakApartnessColoring` is total computable (recursive). -/
theorem computable_removeWeakApartnessColoring : Computable removeWeakApartnessColoring :=
  primrec_removeWeakApartnessColoring.to_comp

private theorem mu_add_eq_succ_of_mem_bitBlock {m x₁ x₂ : ℕ}
    (hx₁ : x₁ ∈ bitBlock m) (hx₂ : x₂ ∈ bitBlock m) :
    mu (x₁ + x₂) = m + 1 := by
  obtain ⟨hx₁_le, hx₁_lt⟩ := mem_bitBlock_iff_Ico.1 hx₁
  obtain ⟨hx₂_le, hx₂_lt⟩ := mem_bitBlock_iff_Ico.1 hx₂
  have hpos : 0 < x₁ + x₂ :=
    lt_of_lt_of_le (by positivity) (Nat.le_add_right_of_le hx₁_le)
  refine (mu_eq_iff hpos).2 ⟨?_, ?_⟩
  · rw [pow_succ']
    omega
  · rw [pow_succ' 2 (m + 1)]
    omega

private theorem div_two_pow_mod_four_mem {l x : ℕ} (hx : 0 < x) (hl : lam x = l) :
    (x / 2 ^ l) % 4 = 1 ∨ (x / 2 ^ l) % 4 = 3 := by
  obtain ⟨hdvd, hndvd⟩ := (lam_eq_iff hx).1 hl
  have hmul : 2 ^ l * (x / 2 ^ l) = x := Nat.mul_div_cancel' hdvd
  have hpow : 2 ^ (l + 1) = 2 ^ l * 2 := pow_succ 2 l
  rw [← hmul, hpow, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ l)] at hndvd
  omega

private theorem lam_add_eq_succ_of_lam_eq {l u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hlu : lam u = l) (hlv : lam v = l)
    (hmod : (u / 2 ^ l) % 4 = (v / 2 ^ l) % 4) :
    lam (u + v) = l + 1 := by
  have hqu := div_two_pow_mod_four_mem hu hlu
  have hqv := div_two_pow_mod_four_mem hv hlv
  have hdvd_u : 2 ^ l ∣ u := ((lam_eq_iff hu).1 hlu).1
  have hdvd_v : 2 ^ l ∣ v := ((lam_eq_iff hv).1 hlv).1
  let qu := u / 2 ^ l
  let qv := v / 2 ^ l
  have hsum_mod : (qu + qv) % 4 = 2 := by omega
  have hsum_eq : u + v = 2 ^ l * (qu + qv) := by
    rw [mul_add, Nat.mul_div_cancel' hdvd_u, Nat.mul_div_cancel' hdvd_v]
  refine (lam_eq_iff (add_pos hu hv)).2 ⟨?_, ?_⟩
  · have h2 : 2 ∣ qu + qv := Nat.dvd_of_mod_eq_zero (by omega)
    rw [hsum_eq, pow_succ 2 l]
    exact Nat.mul_dvd_mul_left (2 ^ l) h2
  · intro hdvd
    have hpow : 2 ^ (l + 2) = 2 ^ l * 4 := by
      rw [pow_add]
      norm_num
    rw [hsum_eq, hpow, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ l)] at hdvd
    omega

/-- **Lemma 4.1**: no set `A : Set ℕ` lacking weak apartness can be a
`2`-restricted Hindman solution for `removeWeakApartnessColoring`. -/
theorem lem_remove {A : Set ℕ} (hw : ¬ HasWeakApartness A) :
    ¬ Combinatorics.IsRestrictedHindmanSolution 2 removeWeakApartnessColoring A := by
  rcases not_hasWeakApartness_iff.1 hw with
    ⟨m, x₁, x₂, hx₁_blk, hx₁A, hx₂_blk, hx₂A, hne⟩ |
    ⟨l, x₁, x₂, x₃, hx₁A, hx₂A, hx₃A, hp₁, hp₂, hp₃, hl₁, hl₂, hl₃, h12, h13, h23⟩
  · have hmu₁ : mu x₁ = m := (mem_bitBlock_iff.1 hx₁_blk).2
    have hmu_sum : mu (x₁ + x₂) = m + 1 := mu_add_eq_succ_of_mem_bitBlock hx₁_blk hx₂_blk
    have hcol_ne :
        removeWeakApartnessColoring x₁ ≠ removeWeakApartnessColoring (x₁ + x₂) := by
      intro heq
      have hval : (removeWeakApartnessColoring x₁).1.1 =
          (removeWeakApartnessColoring (x₁ + x₂)).1.1 :=
        congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.1) heq
      rw [val_fst_removeWeakApartnessColoring, val_fst_removeWeakApartnessColoring,
        hmu₁, hmu_sum] at hval
      omega
    have hx₁_mem : x₁ ∈ A.finiteSumsLe 2 :=
      Set.mem_finiteSumsLe_of_mem (by decide : 1 ≤ 2) hx₁A
    have hsum_mem : x₁ + x₂ ∈ A.finiteSumsLe 2 :=
      Set.add_mem_finiteSumsLe (le_refl 2) hx₁A hx₂A hne
    exact Combinatorics.not_isRestrictedHindmanSolution_of_ne hx₁_mem hsum_mem hcol_ne
  · have hm₁ := div_two_pow_mod_four_mem hp₁ hl₁
    have hm₂ := div_two_pow_mod_four_mem hp₂ hl₂
    have hm₃ := div_two_pow_mod_four_mem hp₃ hl₃
    have hpair :
        ∃ u v : ℕ, u ∈ A ∧ v ∈ A ∧ u ≠ v ∧ 0 < u ∧ 0 < v ∧ lam u = l ∧ lam v = l ∧
          (u / 2 ^ l) % 4 = (v / 2 ^ l) % 4 := by
      by_cases h12_mod : (x₁ / 2 ^ l) % 4 = (x₂ / 2 ^ l) % 4
      · exact ⟨x₁, x₂, hx₁A, hx₂A, h12, hp₁, hp₂, hl₁, hl₂, h12_mod⟩
      · by_cases h13_mod : (x₁ / 2 ^ l) % 4 = (x₃ / 2 ^ l) % 4
        · exact ⟨x₁, x₃, hx₁A, hx₃A, h13, hp₁, hp₃, hl₁, hl₃, h13_mod⟩
        · exact ⟨x₂, x₃, hx₂A, hx₃A, h23, hp₂, hp₃, hl₂, hl₃, by omega⟩
    obtain ⟨u, v, huA, hvA, huv_ne, hu_pos, hv_pos, hlu, hlv, hmod⟩ := hpair
    have hlam_sum : lam (u + v) = l + 1 :=
      lam_add_eq_succ_of_lam_eq hu_pos hv_pos hlu hlv hmod
    have hcol_ne :
        removeWeakApartnessColoring u ≠ removeWeakApartnessColoring (u + v) := by
      intro heq
      have hval : (removeWeakApartnessColoring u).2.1 =
          (removeWeakApartnessColoring (u + v)).2.1 :=
        congrArg (fun p : Fin 2 × Fin 2 ↦ p.2.1) heq
      rw [val_snd_removeWeakApartnessColoring, val_snd_removeWeakApartnessColoring,
        hlu, hlam_sum] at hval
      omega
    have hu_mem : u ∈ A.finiteSumsLe 2 :=
      Set.mem_finiteSumsLe_of_mem (by decide : 1 ≤ 2) huA
    have hsum_mem : u + v ∈ A.finiteSumsLe 2 :=
      Set.add_mem_finiteSumsLe (le_refl 2) huA hvA huv_ne
    exact Combinatorics.not_isRestrictedHindmanSolution_of_ne hu_mem hsum_mem hcol_ne

/-- Existential formulation of `lem_remove` for `Fin 2 × Fin 2`-colorings. -/
theorem lem_remove_exists :
    ∃ c₀ : ℕ → Fin 2 × Fin 2, Computable c₀ ∧
      ∀ A : Set ℕ, ¬ HasWeakApartness A →
        ¬ Combinatorics.IsRestrictedHindmanSolution 2 c₀ A :=
  ⟨removeWeakApartnessColoring, computable_removeWeakApartnessColoring, fun _ hw ↦ lem_remove hw⟩

/-- Concrete `Fin 4` version of `lem_remove` via `finProdFin2Equiv`. -/
theorem not_isRestrictedHindmanSolution_removeWeakApartnessColoring_fin {A : Set ℕ}
    (hw : ¬ HasWeakApartness A) :
    ¬ Combinatorics.IsRestrictedHindmanSolution 2
        (finProdFin2Equiv ∘ removeWeakApartnessColoring) A := by
  rw [Combinatorics.isRestrictedHindmanSolution_comp_equiv]
  exact lem_remove hw

/-- `Fin 4` form of Lemma 4.1: there exists a computable `4`-coloring
admitting no `2`-restricted Hindman solution lacking weak apartness. -/
theorem lem_remove_fin :
    ∃ c₀ : ℕ → Fin 4, Computable c₀ ∧
      ∀ A : Set ℕ, ¬ HasWeakApartness A →
        ¬ Combinatorics.IsRestrictedHindmanSolution 2 c₀ A :=
  ⟨finProdFin2Equiv ∘ removeWeakApartnessColoring,
    computable_finProdFin2Equiv.comp computable_removeWeakApartnessColoring,
    fun _ hw ↦ not_isRestrictedHindmanSolution_removeWeakApartnessColoring_fin hw⟩

/-! ### Theorem 4.2: Unconditional $\Delta^0_3$ unsolvability for $\mathrm{HT}^{\le 3}$ -/

/-- Product `8`-coloring combining `delta03Coloring` with `removeWeakApartnessColoring`. -/
def delta03RestrictedColoring (x : ℕ) : Fin 2 × Fin 2 × Fin 2 :=
  (delta03Coloring x, removeWeakApartnessColoring x)

/-- Unapplied unfolding identity for `delta03RestrictedColoring`. -/
theorem delta03RestrictedColoring_def :
    delta03RestrictedColoring = fun x ↦ (delta03Coloring x, removeWeakApartnessColoring x) := by
  rfl

/-- Pointwise evaluation of `delta03RestrictedColoring`. -/
theorem delta03RestrictedColoring_apply (x : ℕ) :
    delta03RestrictedColoring x = (delta03Coloring x, removeWeakApartnessColoring x) := by
  rfl

/-- First coordinate of `delta03RestrictedColoring` in terms of `delta03Coloring`. -/
theorem fst_delta03RestrictedColoring_eq (x : ℕ) :
    (delta03RestrictedColoring x).1 = delta03Coloring x := by
  rfl

/-- First coordinate of `delta03RestrictedColoring` in simplified form. -/
@[simp]
theorem fst_delta03RestrictedColoring (x : ℕ) :
    (delta03RestrictedColoring x).1 = treeColoring 2 delta03Request x := by
  exact delta03Coloring_apply x

/-- Second coordinate of `delta03RestrictedColoring`. -/
@[simp]
theorem snd_delta03RestrictedColoring (x : ℕ) :
    (delta03RestrictedColoring x).2 = removeWeakApartnessColoring x := by
  rfl

/-- `delta03RestrictedColoring` is total computable (recursive). -/
theorem computable_delta03RestrictedColoring : Computable delta03RestrictedColoring :=
  computable_delta03Coloring.pair computable_removeWeakApartnessColoring

/-- `delta03RestrictedColoring` admits no $\Delta^0_3$ `3`-restricted Hindman solution. -/
theorem not_isRestrictedHindmanSolution_delta03RestrictedColoring {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A)) :
    ¬ Combinatorics.IsRestrictedHindmanSolution 3 delta03RestrictedColoring A := by
  intro hsol
  rw [delta03RestrictedColoring_def, Combinatorics.isRestrictedHindmanSolution_prod_iff] at hsol
  by_cases hw : HasWeakApartness A
  · exact not_isRestrictedHindmanSolution_delta03Coloring hA hw hsol.1
  · exact lem_remove hw (hsol.2.mono_card (by decide : 2 ≤ 3))

/-- **Theorem 4.2**: there exists a computable `Fin 2 × Fin 2 × Fin 2`-coloring without any
$\Delta^0_3$ `3`-restricted Hindman solution. -/
theorem delta03_ht_le_three_unsolvability :
    ∃ c : ℕ → Fin 2 × Fin 2 × Fin 2, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) →
        ¬ Combinatorics.IsRestrictedHindmanSolution 3 c A :=
  ⟨delta03RestrictedColoring, computable_delta03RestrictedColoring,
    fun _ hA ↦ not_isRestrictedHindmanSolution_delta03RestrictedColoring hA⟩

/-- **Theorem 4.2 (`Fin 8` form)**: there exists a computable `8`-coloring `c : ℕ → Fin 8`
without any $\Delta^0_3$ `3`-restricted Hindman solution. -/
theorem delta03_ht_le_three_unsolvability_fin :
    ∃ c : ℕ → Fin 8, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) →
        ¬ Combinatorics.IsRestrictedHindmanSolution 3 c A := by
  refine ⟨fin2TripleEquiv ∘ delta03RestrictedColoring,
    computable_fin2TripleEquiv.comp computable_delta03RestrictedColoring, fun A hA ↦ ?_⟩
  rw [Combinatorics.isRestrictedHindmanSolution_comp_equiv]
  exact not_isRestrictedHindmanSolution_delta03RestrictedColoring hA

/-! ### Theorem 4.3: Unconditional $\Pi^0_3$ unsolvability for Hindman's theorem -/

/-- Product `8`-coloring combining `pi03Coloring` with `removeWeakApartnessColoring`. -/
def pi03FullColoring (x : ℕ) : Fin 2 × Fin 2 × Fin 2 :=
  (pi03Coloring x, removeWeakApartnessColoring x)

/-- Unapplied unfolding identity for `pi03FullColoring`. -/
theorem pi03FullColoring_def :
    pi03FullColoring = fun x ↦ (pi03Coloring x, removeWeakApartnessColoring x) := by
  rfl

/-- Pointwise evaluation of `pi03FullColoring`. -/
theorem pi03FullColoring_apply (x : ℕ) :
    pi03FullColoring x = (pi03Coloring x, removeWeakApartnessColoring x) := by
  rfl

/-- First coordinate of `pi03FullColoring`. -/
@[simp]
theorem fst_pi03FullColoring (x : ℕ) :
    (pi03FullColoring x).1 = pi03Coloring x := by
  rfl

/-- Second coordinate of `pi03FullColoring`. -/
@[simp]
theorem snd_pi03FullColoring (x : ℕ) :
    (pi03FullColoring x).2 = removeWeakApartnessColoring x := by
  rfl

/-- `pi03FullColoring` is total computable (recursive). -/
theorem computable_pi03FullColoring : Computable pi03FullColoring :=
  computable_pi03Coloring.pair computable_removeWeakApartnessColoring

/-- `pi03FullColoring` admits no $\Pi^0_3$ Hindman solution. -/
theorem not_isHindmanSolution_pi03FullColoring {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A)) :
    ¬ Combinatorics.IsHindmanSolution pi03FullColoring A := by
  intro hsol
  rw [pi03FullColoring_def, Combinatorics.isHindmanSolution_prod_iff] at hsol
  by_cases hw : HasWeakApartness A
  · obtain ⟨i, rfl⟩ := exists_eq_pi03Set hA
    exact thm_c2s3_main1 i hsol.1.infinite hw hsol.1
  · exact lem_remove hw (hsol.2.isRestrictedHindmanSolution 2)

/-- **Theorem 4.3**: there exists a computable `Fin 2 × Fin 2 × Fin 2`-coloring without any
$\Pi^0_3$ Hindman solution. -/
theorem pi03_ht_unsolvability :
    ∃ c : ℕ → Fin 2 × Fin 2 × Fin 2, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) →
        ¬ Combinatorics.IsHindmanSolution c A :=
  ⟨pi03FullColoring, computable_pi03FullColoring,
    fun _ hA ↦ not_isHindmanSolution_pi03FullColoring hA⟩

/-- **Theorem 4.3 (`Fin 8` form)**: there exists a computable `8`-coloring `c : ℕ → Fin 8` without
any $\Pi^0_3$ Hindman solution. -/
theorem pi03_ht_unsolvability_fin :
    ∃ c : ℕ → Fin 8, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) →
        ¬ Combinatorics.IsHindmanSolution c A := by
  refine ⟨fin2TripleEquiv ∘ pi03FullColoring,
    computable_fin2TripleEquiv.comp computable_pi03FullColoring, fun A hA ↦ ?_⟩
  rw [Combinatorics.isHindmanSolution_comp_equiv]
  exact not_isHindmanSolution_pi03FullColoring hA

end Papers.arxiv_2206_06859
