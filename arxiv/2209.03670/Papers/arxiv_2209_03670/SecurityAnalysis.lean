module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. K. Sharma, Ritumoni Sarma, Neha Arora,
   Vidya Sagar, "Multisecret-sharing scheme with two-level security and its applications in
   Blockchain", arXiv:2209.03670, https://arxiv.org/abs/2209.03670. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03670.Defs
public import Papers.arxiv_2209_03670.MultiSecret
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Security Analysis and Perfection Refutation (`arXiv:2209.03670`)

This module formalizes Section 5.1 (`main.tex:648-687`) of Sharma, Sarma, Arora, and Sagar
(`arXiv:2209.03670`), establishing:

1. **Positive Vandermonde linear-algebra results (`main.tex:650-687`):**
   - `evalMatrix_rank`: the `r × t` evaluation matrix `A_{i,j} = a_i^j` on `r ≤ t` distinct
     nodes has rank `r` (in particular, `rank A = t - 1` for `t - 1` participants).
   - `existsUnique_tail_of_evalMatrix`: for `r = t - 1` distinct nonzero nodes, every choice of
     constant coefficient `H₀ ∈ ZMod p` admits a unique continuation `(H₁, ..., H_{t-1})`
     satisfying `A X = B`.
   - `card_evalMatrix_solutions`: the linear system `A X = B` has exactly `p` solutions for
     `t - 1` participants, and `p ^ (t - r) ≥ p` solutions for `r ≤ t - 1` participants.

2. **General share-size lower bound (Karnin–Greene–Hellman):**
   - `card_secret_le_card_share_of_viewIndist`, `card_secret_le_card_localShare_of_public`:
     in any perfectly private secret-sharing scheme, adding one share to a maximal unauthorized
     coalition must carry at least as many distinct values as the secret space.

3. **Formal refutation of the Section 5.1 perfection claim for Section 3.2 (`main.tex:687`):**
   - `multiSecret_linear_leakage`: for every `MultiSecretSetup p t m k` (`1 < k ≤ t < m < p`),
     every coalition `S` with `t - k + 1 ≤ |S| ≤ t - 1` (in particular `|S| = t - 1`), and
     every `H : ZMod p → ZMod p`, there is a nonzero linear combination of level-1 shares
     canceling all parity coordinates and depending solely on `s̃` and the `k`-element message.
   - `multiSecret_level1_not_viewIndist`, `multiSecret_level1_not_posteriorPrivate`,
     `multiSecret_level2_not_viewIndist`: refutes perfect privacy of Section 3.2 under ALL
     standing hypotheses and EVERY non-constant `H` (even with uniform random parity entries
     and bijective `H`).
   - `multiSecret_refutation_nonvacuous`: unconditional non-degenerate witness showing that
     `ex1Setup` and `ex1Hash` satisfy all hypotheses of the refutation.

4. **Sharp boundary theorem (`k = 1`):**
   - `multiSecret_singleMessage_viewIndist`, `multiSecret_singleMessage_posteriorPrivate`:
     when `k = 1`, `1 < t < m`, parity entries are uniform, and `H` is bijective, the
     Section 3.2 construction *is* perfectly private.
-/

public section

namespace Papers.arxiv_2209_03670

open Matrix Polynomial
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF

/-! ### Part 1: Section 5.1 Vandermonde Evaluation Matrix (`main.tex:650-687`) -/

section VandermondeAnalysis

/-- The `r × t` evaluation matrix `A_{i,j} = a_i^j` from Section 5.1 (`main.tex:661-668`). -/
def evalMatrix {p r t : ℕ} (a : Fin r → ZMod p) : Matrix (Fin r) (Fin t) (ZMod p) :=
  Matrix.of fun i j => a i ^ (j : ℕ)

/-- Entry formula for `evalMatrix`. -/
@[simp]
theorem evalMatrix_apply {p r t : ℕ} (a : Fin r → ZMod p) (i : Fin r) (j : Fin t) :
    evalMatrix a i j = a i ^ (j : ℕ) := by
  rfl

/-- Multiplying `evalMatrix a` by a coefficient vector `c` evaluates `polyOfCoeffs c` at each
node `a i` (`main.tex:651-686`). -/
theorem evalMatrix_mulVec_eq_eval {p r t : ℕ} (a : Fin r → ZMod p) (c : Fin t → ZMod p)
    (i : Fin r) :
    (evalMatrix a).mulVec c i = (polyOfCoeffs c).eval (a i) := by
  rw [eval_polyOfCoeffs, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalMatrix_apply, mul_comm]

private theorem mulVecLin_bijective_of_isUnit_det {p r : ℕ} (hp : p.Prime)
    {M : Matrix (Fin r) (Fin r) (ZMod p)} (hunit : IsUnit M.det) :
    Function.Bijective M.mulVecLin := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hmul : M⁻¹ *ᵥ (M *ᵥ x) = M⁻¹ *ᵥ (M *ᵥ y) := congrArg (M⁻¹ *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] using hmul
  · intro y
    refine ⟨M⁻¹ *ᵥ y, ?_⟩
    change M *ᵥ (M⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]

/-- **Section 5.1 Rank Claim (`main.tex:687`)**: for any prime `p`, `r ≤ t`, and `r` distinct
evaluation points `a : Fin r → ZMod p`, the `r × t` evaluation matrix `evalMatrix a` has
rank `r`. In particular, for `r = t - 1` participants, `rank A = t - 1`. -/
theorem evalMatrix_rank {p r t : ℕ} (hp : p.Prime) (hrt : r ≤ t)
    {a : Fin r → ZMod p} (ha : Function.Injective a) :
    (evalMatrix (t := t) a).rank = r := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · exact (Matrix.rank_le_height (evalMatrix (t := t) a)).trans (by simp)
  · let V : Matrix (Fin r) (Fin r) (ZMod p) :=
      (evalMatrix (t := t) a).submatrix id (Fin.castLE hrt)
    have hV_eq : V = Matrix.vandermonde a := by
      ext i j
      simp [V, Matrix.vandermonde_apply]
    have hdet : V.det ≠ 0 := by
      rw [hV_eq]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr ha
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
    have hV_rank : V.rank = r := by
      have hbij : Function.Bijective V.mulVecLin := mulVecLin_bijective_of_isUnit_det hp hunit
      unfold Matrix.rank
      rw [LinearMap.range_eq_top.mpr hbij.2, finrank_top, Module.finrank_fin_fun]
    calc r = V.rank := hV_rank.symm
      _ ≤ (evalMatrix (t := t) a).rank := Matrix.rank_submatrix_le _ id (Fin.castLE hrt)

/-- The shifted `r × r` Vandermonde matrix `(a_i^{j+1})_{i, j}` equals
`diagonal a * vandermonde a` and is invertible whenever `a` is injective and nonzero. -/
private def shiftedVandermonde {p r : ℕ} (a : Fin r → ZMod p) :
    Matrix (Fin r) (Fin r) (ZMod p) :=
  Matrix.diagonal a * Matrix.vandermonde a

private theorem shiftedVandermonde_apply {p r : ℕ} (a : Fin r → ZMod p) (i j : Fin r) :
    shiftedVandermonde a i j = a i ^ ((j : ℕ) + 1) := by
  rw [shiftedVandermonde, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ']

private theorem isUnit_det_shiftedVandermonde {p r : ℕ} (hp : p.Prime)
    {a : Fin r → ZMod p} (ha : Function.Injective a) (hnz : ∀ i, a i ≠ 0) :
    IsUnit (shiftedVandermonde a).det := by
  have : Fact p.Prime := ⟨hp⟩
  rw [shiftedVandermonde, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : ∏ i : Fin r, a i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hnz i
  have hvan : (Matrix.vandermonde a).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr ha
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprod hvan)

/-- **Section 5.1 Unique Continuation Claim (`main.tex:687`)**: for `r` distinct nonzero
public keys `a : Fin r → ZMod p` (`r = t - 1`), any share vector `B : Fin r → ZMod p`, and
every candidate constant coefficient `H₀ ∈ ZMod p`, there exists a unique tail vector
`tail : Fin r → ZMod p` such that `evalMatrix a *ᵥ Fin.cons H₀ tail = B`. -/
theorem existsUnique_tail_of_evalMatrix {p r : ℕ} (hp : p.Prime)
    {a : Fin r → ZMod p} (ha : Function.Injective a) (hnz : ∀ i, a i ≠ 0)
    (B : Fin r → ZMod p) (H₀ : ZMod p) :
    ∃! tail : Fin r → ZMod p, (evalMatrix (t := r + 1) a).mulVec (Fin.cons H₀ tail) = B := by
  have : Fact p.Prime := ⟨hp⟩
  have hbij : Function.Bijective (shiftedVandermonde a).mulVecLin :=
    mulVecLin_bijective_of_isUnit_det hp (isUnit_det_shiftedVandermonde hp ha hnz)
  have heq (tail : Fin r → ZMod p) :
      (evalMatrix (t := r + 1) a).mulVec (Fin.cons H₀ tail) = B ↔
        (shiftedVandermonde a).mulVecLin tail = fun i => B i - H₀ := by
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hi
      simp only [evalMatrix_apply, Fin.val_zero, pow_zero, Fin.cons_zero, one_mul, Fin.val_succ,
        Fin.cons_succ] at hi
      change (shiftedVandermonde a).mulVec tail i = B i - H₀
      rw [Matrix.mulVec, dotProduct]
      have hsum : ∑ j : Fin r, shiftedVandermonde a i j * tail j =
          ∑ j : Fin r, a i ^ ((j : ℕ) + 1) * tail j :=
        Finset.sum_congr rfl fun j _ => by rw [shiftedVandermonde_apply]
      rw [hsum]
      exact eq_sub_of_add_eq' hi
    · have hi := congrFun h i
      change (shiftedVandermonde a).mulVec tail i = B i - H₀ at hi
      rw [Matrix.mulVec, dotProduct] at hi
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [evalMatrix_apply, Fin.val_zero, pow_zero, Fin.cons_zero, one_mul, Fin.val_succ,
        Fin.cons_succ]
      have hsum : ∑ j : Fin r, a i ^ ((j : ℕ) + 1) * tail j =
          ∑ j : Fin r, shiftedVandermonde a i j * tail j :=
        Finset.sum_congr rfl fun j _ => by rw [shiftedVandermonde_apply]
      rw [hsum, hi]
      ring
  obtain ⟨tail, htail, huniq⟩ := hbij.existsUnique (fun i => B i - H₀)
  refine ⟨tail, (heq tail).mpr htail, fun tail' htail' => huniq tail' ((heq tail').mp htail')⟩

/-- **Section 5.1 Solution-Count Claim for `t - 1` Participants (`main.tex:687`)**: the set
of coefficient vectors `X : Fin (r + 1) → ZMod p` solving `evalMatrix a *ᵥ X = B` has
cardinality exactly `p` (in particular, at least `p`). -/
theorem card_evalMatrix_solutions {p r : ℕ} (hp : p.Prime)
    {a : Fin r → ZMod p} (ha : Function.Injective a) (hnz : ∀ i, a i ≠ 0)
    (B : Fin r → ZMod p) :
    Nat.card { X : Fin (r + 1) → ZMod p // (evalMatrix (t := r + 1) a).mulVec X = B } = p := by
  have : Fact p.Prime := ⟨hp⟩
  let e : { X : Fin (r + 1) → ZMod p // (evalMatrix (t := r + 1) a).mulVec X = B } ≃ ZMod p :=
    { toFun := fun X => X.1 0
      invFun := fun H₀ =>
        ⟨Fin.cons H₀ (existsUnique_tail_of_evalMatrix hp ha hnz B H₀).choose,
          (existsUnique_tail_of_evalMatrix hp ha hnz B H₀).choose_spec.1⟩
      left_inv := fun ⟨X, hX⟩ => by
        apply Subtype.ext
        have hcons : Fin.cons (X 0) (Fin.tail X) = X := Fin.cons_self_tail X
        have htail : Fin.tail X =
            (existsUnique_tail_of_evalMatrix hp ha hnz B (X 0)).choose := by
          apply (existsUnique_tail_of_evalMatrix hp ha hnz B (X 0)).choose_spec.2
          rwa [hcons]
        dsimp only
        rw [← htail, hcons]
      right_inv := fun H₀ => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card p]

/-- Generalized solution count for `r < t` participants: for any `r < t` distinct nonzero
public keys `a : Fin r → ZMod p` and any share vector `B : Fin r → ZMod p`, every candidate
constant term `H₀` admits exactly `p ^ (t - 1 - r)` solutions, and the total number of
solutions is `p ^ (t - r) ≥ p` (`main.tex:687`). -/
theorem card_evalMatrix_solutions_general {p r t : ℕ} (hp : p.Prime) (hrt : r < t)
    {a : Fin r → ZMod p} (ha : Function.Injective a) (hnz : ∀ i, a i ≠ 0)
    (B : Fin r → ZMod p) :
    Nat.card { X : Fin t → ZMod p // (evalMatrix (t := t) a).mulVec X = B } =
      p ^ (t - r) := by
  have : Fact p.Prime := ⟨hp⟩
  let d := t - 1 - r
  have hsum_dim : r + 1 + d = t := by omega
  let idxEquiv : Fin (r + 1) ⊕ Fin d ≃ Fin t :=
    (finSumFinEquiv).trans (finCongr hsum_dim)
  let tailSum (free : Fin d → ZMod p) (i : Fin r) : ZMod p :=
    ∑ q : Fin d, a i ^ (r + 1 + (q : ℕ)) * free q
  let splitVec (X : Fin t → ZMod p) : (Fin (r + 1) → ZMod p) × (Fin d → ZMod p) :=
    (fun j => X (idxEquiv (Sum.inl j)), fun q => X (idxEquiv (Sum.inr q)))
  let mergeVec (u : Fin (r + 1) → ZMod p) (free : Fin d → ZMod p) : Fin t → ZMod p :=
    fun j => Sum.elim u free (idxEquiv.symm j)
  have hmul (u : Fin (r + 1) → ZMod p) (free : Fin d → ZMod p) :
      (evalMatrix (t := t) a).mulVec (mergeVec u free) = B ↔
        (evalMatrix (t := r + 1) a).mulVec u = fun i => B i - tailSum free i := by
    have hrow (i : Fin r) :
        (evalMatrix (t := t) a).mulVec (mergeVec u free) i =
          (evalMatrix (t := r + 1) a).mulVec u i + tailSum free i := by
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idxEquiv, Fintype.sum_sum_type]
      congr 1
      · rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hval : (idxEquiv (Sum.inl j) : ℕ) = (j : ℕ) := by simp [idxEquiv]
        simp [mergeVec, evalMatrix_apply, hval]
      · refine Finset.sum_congr rfl fun q _ => ?_
        have hval : (idxEquiv (Sum.inr q) : ℕ) = r + 1 + (q : ℕ) := by simp [idxEquiv]
        simp [mergeVec, evalMatrix_apply, hval]
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      rw [hrow i] at hi
      exact eq_sub_of_add_eq hi
    · rw [hrow i, congrFun h i]
      ring
  let e :
      { X : Fin t → ZMod p // (evalMatrix (t := t) a).mulVec X = B } ≃
        ZMod p × (Fin d → ZMod p) :=
    { toFun := fun X => ((splitVec X.1).1 0, (splitVec X.1).2)
      invFun := fun p0 =>
        let H₀ := p0.1
        let free := p0.2
        let tail := (existsUnique_tail_of_evalMatrix hp ha hnz
          (fun i => B i - tailSum free i) H₀).choose
        ⟨mergeVec (Fin.cons H₀ tail) free,
          (hmul (Fin.cons H₀ tail) free).mpr
            (existsUnique_tail_of_evalMatrix hp ha hnz
              (fun i => B i - tailSum free i) H₀).choose_spec.1⟩
      left_inv := fun ⟨X, hX⟩ => by
        apply Subtype.ext
        let u := (splitVec X).1
        let free := (splitVec X).2
        have hXmerge : mergeVec u free = X := by
          funext j
          rcases h : idxEquiv.symm j with j1 | q
          · have hj : idxEquiv (Sum.inl j1) = j := by rw [← h, Equiv.apply_symm_apply]
            simp [mergeVec, h, u, splitVec, hj]
          · have hj : idxEquiv (Sum.inr q) = j := by rw [← h, Equiv.apply_symm_apply]
            simp [mergeVec, h, free, splitVec, hj]
        have hu : (evalMatrix (t := r + 1) a).mulVec u = fun i => B i - tailSum free i :=
          (hmul u free).mp (hXmerge.symm ▸ hX)
        have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
        have htail : Fin.tail u =
            (existsUnique_tail_of_evalMatrix hp ha hnz
              (fun i => B i - tailSum free i) (u 0)).choose := by
          apply (existsUnique_tail_of_evalMatrix hp ha hnz
            (fun i => B i - tailSum free i) (u 0)).choose_spec.2
          rwa [hcons]
        dsimp only
        rw [← htail, hcons, hXmerge]
      right_inv := fun ⟨H₀, free⟩ => by
        ext
        · simp [splitVec, mergeVec]
        · simp [splitVec, mergeVec] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card p]
  have hexp : 1 + d = t - r := by omega
  rw [← pow_succ', Nat.add_comm 1 d |>.symm]
  rw [hexp]

end VandermondeAnalysis

/-! ### Part 2: General Karnin–Greene–Hellman Share-Size Lower Bound -/

section ShareSizeBound

/-- **Karnin–Greene–Hellman Share-Size Lower Bound**: in any perfectly correct and perfectly
private (`ViewIndist`) secret-sharing scheme over an access structure, if `S` is authorized
and removing party `i ∈ S` makes `S.erase i` unauthorized, then party `i`'s share alphabet
must be at least as large as the secret space. -/
theorem card_secret_le_card_share_of_viewIndist
    {Secret Key Party : Type*} {Share : Party → Type*}
    [DecidableEq Party] [Fintype Secret] {i : Party} [Fintype (Share i)]
    {access : AccessStructure Party} {sources : SourceClass Key}
    {share : Key → Secret → (j : Party) → Share j}
    {reconstruct : (s : Finset Party) → ((j : s) → Share j.1) → Secret}
    (hcorr : PerfectlyCorrect access share reconstruct)
    (hpriv : ViewIndist access sources share)
    {P : PMF Key} (hP : P ∈ sources)
    {S : Finset Party} (hi : i ∈ S)
    (hauth : access.authorized S) (hunauth : ¬ access.authorized (S.erase i)) :
    Fintype.card Secret ≤ Fintype.card (Share i) := by
  classical
  by_cases hne : Nonempty Secret
  · obtain ⟨secret₀⟩ := hne
    obtain ⟨k₀, hk₀⟩ := P.support_nonempty
    let S' : Finset Party := S.erase i
    let v₀ : (j : S') → Share j.1 := fun j => share k₀ secret₀ j.1
    have hv₀_mem : v₀ ∈ (AccessStructure.viewDistOf P share S' secret₀).support := by
      rw [AccessStructure.viewDistOf, PMF.mem_support_map_iff]
      exact ⟨k₀, hk₀, rfl⟩
    have hexists (secret : Secret) :
        ∃ k : Key, (fun j : S' => share k secret j.1) = v₀ := by
      have hv_mem : v₀ ∈ (AccessStructure.viewDistOf P share S' secret).support := by
        rw [hpriv P hP S' hunauth secret secret₀]
        exact hv₀_mem
      rw [AccessStructure.viewDistOf, PMF.mem_support_map_iff] at hv_mem
      obtain ⟨k, _, hk⟩ := hv_mem
      exact ⟨k, hk⟩
    let ψ : Secret → Share i := fun secret => share (hexists secret).choose secret i
    have hψ_inj : Function.Injective ψ := by
      intro s₁ s₂ hEq
      let k₁ := (hexists s₁).choose
      let k₂ := (hexists s₂).choose
      have hk₁ : (fun j : S' => share k₁ s₁ j.1) = v₀ := (hexists s₁).choose_spec
      have hk₂ : (fun j : S' => share k₂ s₂ j.1) = v₀ := (hexists s₂).choose_spec
      have hviews : (fun j : S => share k₁ s₁ j.1) = (fun j : S => share k₂ s₂ j.1) := by
        funext ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji
          exact hEq
        · have hj' : j ∈ S' := Finset.mem_erase.mpr ⟨hji, hj⟩
          have h1 := congrFun hk₁ ⟨j, hj'⟩
          have h2 := congrFun hk₂ ⟨j, hj'⟩
          exact h1.trans h2.symm
      have h1 := hcorr k₁ s₁ S hauth
      have h2 := hcorr k₂ s₂ S hauth
      rw [hviews] at h1
      exact h1.symm.trans h2
    exact Fintype.card_le_of_injective ψ hψ_inj
  · have hzero : Fintype.card Secret = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    rw [hzero]
    exact Nat.zero_le _

/-- Share-size lower bound with a common public component: when every party's view pairs a
common public value `pub k secret : Public` with a local share `localShare k secret j`, and
`S.erase i` is nonempty (so it already observes `pub`), perfect privacy forces
`Fintype.card Secret ≤ Fintype.card (LocalShare i)`. -/
theorem card_secret_le_card_localShare_of_public
    {Secret Key Party Public : Type*} {LocalShare : Party → Type*}
    [DecidableEq Party] [Fintype Secret] {i : Party} [Fintype (LocalShare i)]
    {access : AccessStructure Party} {sources : SourceClass Key}
    {pub : Key → Secret → Public}
    {localShare : Key → Secret → (j : Party) → LocalShare j}
    {reconstruct : (s : Finset Party) → ((j : s) → Public × LocalShare j.1) → Secret}
    (hcorr : PerfectlyCorrect access (fun k s j => (pub k s, localShare k s j)) reconstruct)
    (hpriv : ViewIndist access sources (fun k s j => (pub k s, localShare k s j)))
    {P : PMF Key} (hP : P ∈ sources)
    {S : Finset Party} (hi : i ∈ S) (hcard : 2 ≤ S.card)
    (hauth : access.authorized S) (hunauth : ¬ access.authorized (S.erase i)) :
    Fintype.card Secret ≤ Fintype.card (LocalShare i) := by
  classical
  by_cases hne : Nonempty Secret
  · obtain ⟨secret₀⟩ := hne
    obtain ⟨k₀, hk₀⟩ := P.support_nonempty
    let S' : Finset Party := S.erase i
    have hS'_ne : S'.Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j₀, hj₀⟩ := hS'_ne
    let share : Key → Secret → (j : Party) → Public × LocalShare j :=
      fun k s j => (pub k s, localShare k s j)
    let v₀ : (j : S') → Public × LocalShare j.1 := fun j => share k₀ secret₀ j.1
    have hv₀_mem : v₀ ∈ (AccessStructure.viewDistOf P share S' secret₀).support := by
      rw [AccessStructure.viewDistOf, PMF.mem_support_map_iff]
      exact ⟨k₀, hk₀, rfl⟩
    have hexists (secret : Secret) :
        ∃ k : Key, (fun j : S' => share k secret j.1) = v₀ := by
      have hv_mem : v₀ ∈ (AccessStructure.viewDistOf P share S' secret).support := by
        rw [hpriv P hP S' hunauth secret secret₀]
        exact hv₀_mem
      rw [AccessStructure.viewDistOf, PMF.mem_support_map_iff] at hv_mem
      obtain ⟨k, _, hk⟩ := hv_mem
      exact ⟨k, hk⟩
    let ψ : Secret → LocalShare i := fun secret => localShare (hexists secret).choose secret i
    have hψ_inj : Function.Injective ψ := by
      intro s₁ s₂ hEq
      let k₁ := (hexists s₁).choose
      let k₂ := (hexists s₂).choose
      have hk₁ : (fun j : S' => share k₁ s₁ j.1) = v₀ := (hexists s₁).choose_spec
      have hk₂ : (fun j : S' => share k₂ s₂ j.1) = v₀ := (hexists s₂).choose_spec
      have hpub : pub k₁ s₁ = pub k₂ s₂ := by
        have h1 := congrArg Prod.fst (congrFun hk₁ ⟨j₀, hj₀⟩)
        have h2 := congrArg Prod.fst (congrFun hk₂ ⟨j₀, hj₀⟩)
        exact h1.trans h2.symm
      have hviews : (fun j : S => share k₁ s₁ j.1) = (fun j : S => share k₂ s₂ j.1) := by
        funext ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji
          exact Prod.ext hpub hEq
        · have hj' : j ∈ S' := Finset.mem_erase.mpr ⟨hji, hj⟩
          exact (congrFun hk₁ ⟨j, hj'⟩).trans (congrFun hk₂ ⟨j, hj'⟩).symm
      have h1 := hcorr k₁ s₁ S hauth
      have h2 := hcorr k₂ s₂ S hauth
      rw [hviews] at h1
      exact h1.symm.trans h2
    exact Fintype.card_le_of_injective ψ hψ_inj
  · have hzero : Fintype.card Secret = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    rw [hzero]
    exact Nat.zero_le _

/-- Corollary for `Cslib.Crypto.Protocols.SecretSharing.Scheme`: any perfectly private scheme
with a minimal authorized coalition `S` containing `i` satisfies `|Secret| ≤ |Share|`. -/
theorem scheme_card_secret_le_card_share
    {Secret Randomness Party Share : Type*}
    [DecidableEq Party] [Fintype Secret] [Fintype Share]
    (scheme : SecretSharingScheme Secret Randomness Party Share)
    {S : Finset Party} {i : Party} (hi : i ∈ S)
    (hauth : scheme.authorized S) (hunauth : ¬ scheme.authorized (S.erase i)) :
    Fintype.card Secret ≤ Fintype.card Share := by
  let as := AccessScheme.ofCslibScheme scheme
  exact card_secret_le_card_share_of_viewIndist as.perfectlyCorrect as.viewIndist
    (Set.mem_singleton scheme.gen) hi hauth hunauth

end ShareSizeBound

/-! ### Part 3: Refutation of Section 5.1 Perfection for Section 3.2 (`main.tex:687`) -/

section MultiSecretRefutation

variable {p t m k : ℕ}

/-- Uniform distribution over the `m - k` parity coordinates `Fin (m - k) → ZMod p`. -/
noncomputable def uniformParityDist {p m k : ℕ} (hp : p.Prime) :
    PMF (Fin (m - k) → ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  uniformOfFintype (Fin (m - k) → ZMod p)

/-- Level-1 share paired with the public sum `s̃` observed by participant `i` in Section 3.2
when the secret message is `msg : Fin k → ZMod p` and the parity entries are
`par : Fin (m - k) → ZMod p` (`main.tex:371, 382`). -/
noncomputable def multiSecretLevel1View (setup : TwoLevelSetup p t m) (hk : k ≤ m)
    (H : ZMod p → ZMod p)
    (par : Fin (m - k) → ZMod p) (msg : Fin k → ZMod p) (i : Fin m) : ZMod p × ZMod p :=
  let s := combineMessageParity hk msg par
  (publicSum s, multiSecretLevel1Share setup H s i)

/-- Level-2 share paired with the public sum `s̃` observed by participant `i` in Section 3.2. -/
noncomputable def multiSecretLevel2View (setup : TwoLevelSetup p t m) (hk : k ≤ m)
    (par : Fin (m - k) → ZMod p) (msg : Fin k → ZMod p) (i : Fin m) : ZMod p × ZMod p :=
  let s := combineMessageParity hk msg par
  (publicSum s, multiSecretLevel2Share setup s i)

/-- **Linear-Algebraic Leakage Theorem for Section 3.2**: for every `MultiSecretSetup p t m k`
(`1 < k ≤ t < m < p`), every coalition `S` with `t - k + 1 ≤ S.card` and `S.card ≤ t - 1`
(in particular every coalition of size `t - 1`), and every `H : ZMod p → ZMod p`, there exist
weights `w : S → ZMod p` and a nonzero message-coefficient vector `c : Fin k → ZMod p` such
that `∑ i : S, w i * h(a_i) = ∑ j : Fin k, c j * H (s̃ - msg j)` identically for all messages
`msg` and all parity vectors `par` (eliminating all parity randomness conditioned on `s̃`). -/
theorem multiSecret_linear_leakage (setup : MultiSecretSetup p t m k)
    (H : ZMod p → ZMod p) {S : Finset (Fin m)}
    (hlo : t - k + 1 ≤ S.card) (hhi : S.card ≤ t - 1) :
    ∃ (w : S → ZMod p) (c : Fin k → ZMod p), c ≠ 0 ∧
      ∀ (msg : Fin k → ZMod p) (par : Fin (m - k) → ZMod p),
        let s := combineMessageParity setup.k_le_m msg par
        ∑ i : S, w i * multiSecretLevel1Share setup.toTwoLevelSetup H s i =
          ∑ j : Fin k, c j * H (publicSum s - msg j) := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  let r := S.card
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let aS : Fin r → ZMod p := fun idx => setup.a (e idx)
  have haS : Function.Injective aS := fun x y hxy =>
    e.injective (Subtype.ext (setup.a_injective hxy))
  let L : (Fin r → ZMod p) →ₗ[ZMod p] (Fin (t - k) → ZMod p) :=
    { toFun := fun u q => ∑ idx : Fin r, u idx * aS idx ^ (k + (q : ℕ))
      map_add' := fun u v => by
        funext q
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext q
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker L) := by
    have hrank_null := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod p) (Fin r → ZMod p) = r := Module.finrank_fin_fun (ZMod p)
    have hcod : Module.finrank (ZMod p) (LinearMap.range L) ≤ t - k :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let w : S → ZMod p := fun i => u (e.symm i)
  let c : Fin k → ZMod p := fun j => ∑ idx : Fin r, u idx * aS idx ^ (j : ℕ)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hpar0 : ∀ q : Fin (t - k), ∑ idx : Fin r, u idx * aS idx ^ (k + (q : ℕ)) = 0 :=
      fun q => congrFun (LinearMap.mem_ker.mp hu_ker) q
    have hall : ∀ d : Fin r, ∑ idx : Fin r, u idx * aS idx ^ (d : ℕ) = 0 := by
      intro d
      by_cases hdk : (d : ℕ) < k
      · exact congrFun hc0 ⟨d.1, hdk⟩
      · have hdt : (d : ℕ) < t := by
          have hd := d.isLt
          have ht := setup.one_lt_t
          omega
        let q : Fin (t - k) := ⟨d.1 - k, by omega⟩
        have hq := hpar0 q
        have hadd : k + (q : ℕ) = (d : ℕ) := by
          change k + (d.1 - k) = d.1
          omega
        rwa [hadd] at hq
    exact hu_ne (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero haS hall)
  refine ⟨w, c, hc_ne, fun msg par => ?_⟩
  intro s
  have hreidx :
      ∑ i : S, w i * multiSecretLevel1Share setup.toTwoLevelSetup H s i =
        ∑ idx : Fin r, u idx * (multiSecretHashPoly t setup.t_le_m H s).eval (aS idx) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [multiSecretLevel1Share_eq_eval]
    simp [w, aS]
  rw [hreidx]
  simp_rw [eval_multiSecretHashPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  let splitT : Fin k ⊕ Fin (t - k) ≃ Fin t :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le setup.k_le_t))
  rw [← Equiv.sum_comp splitT, Fintype.sum_sum_type]
  have hpar_zero :
      ∑ q : Fin (t - k),
          ∑ idx : Fin r,
            u idx * (H (alphaCoeff s ⟨(splitT (Sum.inr q)).1,
              lt_of_lt_of_le (splitT (Sum.inr q)).isLt setup.t_le_m⟩) *
              aS idx ^ (splitT (Sum.inr q) : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    have hval : (splitT (Sum.inr q) : ℕ) = k + (q : ℕ) := by simp [splitT]
    have hfac :
        (∑ idx : Fin r,
            u idx * (H (alphaCoeff s ⟨(splitT (Sum.inr q)).1,
              lt_of_lt_of_le (splitT (Sum.inr q)).isLt setup.t_le_m⟩) *
              aS idx ^ (splitT (Sum.inr q) : ℕ))) =
          (∑ idx : Fin r, u idx * aS idx ^ (k + (q : ℕ))) *
            H (alphaCoeff s ⟨(splitT (Sum.inr q)).1,
              lt_of_lt_of_le (splitT (Sum.inr q)).isLt setup.t_le_m⟩) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hpow : aS idx ^ (splitT (Sum.inr q) : ℕ) = aS idx ^ (k + (q : ℕ)) := by rw [hval]
      rw [hpow]
      ring
    have hLq : ∑ idx : Fin r, u idx * aS idx ^ (k + (q : ℕ)) = 0 :=
      congrFun (LinearMap.mem_ker.mp hu_ker) q
    rw [hfac, hLq, zero_mul]
  rw [hpar_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hval : (splitT (Sum.inl j) : ℕ) = (j : ℕ) := by simp [splitT]
  have hα :
      alphaCoeff s ⟨(splitT (Sum.inl j)).1,
        lt_of_lt_of_le (splitT (Sum.inl j)).isLt setup.t_le_m⟩ = publicSum s - msg j := by
    rw [alphaCoeff_eq_publicSum_sub]
    congr 1
    have hidx :
        (⟨(splitT (Sum.inl j)).1,
            lt_of_lt_of_le (splitT (Sum.inl j)).isLt setup.t_le_m⟩ : Fin m) =
          ⟨j.1, lt_of_lt_of_le j.isLt setup.k_le_m⟩ := by
      ext
      exact hval
    rw [hidx]
    exact combineMessageParity_lt setup.k_le_m msg par j
  rw [hα]
  change (∑ idx : Fin r, u idx * (H (publicSum s - msg j) * aS idx ^ (splitT (Sum.inl j) : ℕ))) =
    (∑ idx : Fin r, u idx * aS idx ^ (j : ℕ)) * H (publicSum s - msg j)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [hval]
  ring

/-- **Formal Disproof of Section 5.1 Perfection for Section 3.2 Level 1 (`main.tex:687`)**:
for EVERY `MultiSecretSetup p t m k` satisfying all Section 3.2 standing hypotheses
(`p` prime, `1 < k ≤ t ≤ m - 1 < p`, distinct nonzero public keys `a_i ∈ 𝔽_p*`) and EVERY
non-constant map `H : ZMod p → ZMod p` (even if `H` is bijective!), the Section 3.2 level-1
scheme with uniform random parity coordinates is NOT view-indistinguishable (`¬ ViewIndist`). -/
theorem multiSecret_level1_not_viewIndist (setup : MultiSecretSetup p t m k)
    (H : ZMod p → ZMod p) (hH : ∃ x y : ZMod p, H x ≠ H y) :
    ¬ AccessViewIndist (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformParityDist (m := m) (k := k) setup.prime_p))
        (multiSecretLevel1View setup.toTwoLevelSetup setup.k_le_m H) := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  intro hpriv
  rcases hH with ⟨x, y, hxy⟩
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (i : ℕ) < t - 1
  have hScard : S.card = t - 1 := by
    have hbij : S = Finset.univ.image (fun j : Fin (t - 1) =>
        (⟨j.1, by have hj := j.isLt; have hm := setup.t_lt_m; omega⟩ : Fin m)) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hlo : t - k + 1 ≤ S.card := by
    rw [hScard]
    have h1 := setup.one_lt_k
    have h2 := setup.k_le_t
    omega
  have hhi : S.card ≤ t - 1 := le_of_eq hScard
  have hSunauth : ¬ (ThresholdAccessStructure (Fin m) t).authorized S := by
    change ¬ t ≤ S.card
    rw [hScard]
    have ht := setup.one_lt_t
    omega
  obtain ⟨w, c, hc_ne, hleak⟩ := multiSecret_linear_leakage setup H hlo hhi
  have hex_j₀ : ∃ j₀ : Fin k, c j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc_ne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let msg₀ : Fin k → ZMod p := fun _ => -x
  let msg₁ : Fin k → ZMod p := Function.update msg₀ j₀ (-y)
  have hdist := hpriv (uniformParityDist (m := m) (k := k) setup.prime_p)
    (Set.mem_singleton _) S hSunauth msg₀ msg₁
  have hS_pos : 0 < S.card := by
    rw [hScard]
    have ht := setup.one_lt_t
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hS_pos
  let Φ : (S → ZMod p × ZMod p) → ZMod p × ZMod p :=
    fun v => ((v ⟨i₀, hi₀⟩).1, ∑ i : S, w i * (v i).2)
  have hΦ_eq :
      (AccessStructure.viewDistOf (uniformParityDist (m := m) (k := k) setup.prime_p)
          (multiSecretLevel1View setup.toTwoLevelSetup setup.k_le_m H) S msg₀).map Φ =
        (AccessStructure.viewDistOf (uniformParityDist (m := m) (k := k) setup.prime_p)
          (multiSecretLevel1View setup.toTwoLevelSetup setup.k_le_m H) S msg₁).map Φ :=
    congrArg (PMF.map Φ) hdist
  have hmk_pos : 0 < m - k := Nat.sub_pos_of_lt setup.k_lt_m
  let par₀ : Fin (m - k) → ZMod p :=
    Pi.single ⟨0, hmk_pos⟩ (-(∑ j : Fin k, msg₀ j))
  have hpar₀_sum :
      publicSum (combineMessageParity setup.k_le_m msg₀ par₀) = 0 := by
    rw [publicSum_combineMessageParity]
    have hsingle : ∑ r : Fin (m - k), par₀ r = -(∑ j : Fin k, msg₀ j) := by
      simp [par₀]
    rw [hsingle, add_neg_cancel]
  let target : ZMod p × ZMod p := (0, ∑ j : Fin k, c j * H (-msg₀ j))
  have hmem₀ :
      target ∈ ((AccessStructure.viewDistOf (uniformParityDist (m := m) (k := k) setup.prime_p)
          (multiSecretLevel1View setup.toTwoLevelSetup setup.k_le_m H) S msg₀).map Φ).support := by
    rw [AccessStructure.viewDistOf, PMF.map_comp, PMF.mem_support_map_iff]
    refine ⟨par₀, ?_, ?_⟩
    · simp [uniformParityDist, uniformOfFintype]
    · ext
      · change publicSum (combineMessageParity setup.k_le_m msg₀ par₀) = 0
        exact hpar₀_sum
      · change (∑ i : S, w i *
            multiSecretLevel1Share setup.toTwoLevelSetup H
              (combineMessageParity setup.k_le_m msg₀ par₀) i) =
          ∑ j : Fin k, c j * H (-msg₀ j)
        rw [hleak msg₀ par₀, hpar₀_sum]
        simp
  rw [hΦ_eq, AccessStructure.viewDistOf, PMF.map_comp, PMF.mem_support_map_iff] at hmem₀
  obtain ⟨par₁, _, hpar₁⟩ := hmem₀
  have hsum₁ : publicSum (combineMessageParity setup.k_le_m msg₁ par₁) = 0 :=
    congrArg Prod.fst hpar₁
  have hval₁ :
      (∑ i : S, w i * multiSecretLevel1Share setup.toTwoLevelSetup H
          (combineMessageParity setup.k_le_m msg₁ par₁) i) =
        ∑ j : Fin k, c j * H (-msg₀ j) :=
    congrArg Prod.snd hpar₁
  rw [hleak msg₁ par₁, hsum₁] at hval₁
  have hdiff :
      (∑ j : Fin k, c j * H (0 - msg₁ j)) - (∑ j : Fin k, c j * H (-msg₀ j)) =
        c j₀ * (H y - H x) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · simp only [zero_sub, msg₁, Function.update_self, neg_neg, msg₀]
      ring
    · intro j _ hne
      simp only [zero_sub, msg₁, Function.update_of_ne hne, sub_self]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  have hzero : c j₀ * (H y - H x) = 0 := by
    rw [← hdiff, hval₁, sub_self]
  exact mul_ne_zero hj₀ (sub_ne_zero.mpr hxy.symm) hzero

/-- Equivalent posterior-privacy refutation of Section 3.2 level 1 (`main.tex:147-149, 687`). -/
theorem multiSecret_level1_not_posteriorPrivate (setup : MultiSecretSetup p t m k)
    (H : ZMod p → ZMod p) (hH : ∃ x y : ZMod p, H x ≠ H y) :
    ¬ AccessPosteriorPrivate (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformParityDist (m := m) (k := k) setup.prime_p))
        (multiSecretLevel1View setup.toTwoLevelSetup setup.k_le_m H) := by
  change ¬ PosteriorPrivate _ _ _
  rw [posteriorPrivate_iff_viewIndist]
  exact multiSecret_level1_not_viewIndist setup H hH

/-- **Formal Disproof of Section 5.1 Perfection for Section 3.2 Level 2 (`main.tex:687`)**:
even the level-2 shares paired with the public sum `s̃` fail perfect privacy under uniform
random parity entries for every `MultiSecretSetup p t m k`. -/
theorem multiSecret_level2_not_viewIndist (setup : MultiSecretSetup p t m k) :
    ¬ AccessViewIndist (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformParityDist (m := m) (k := k) setup.prime_p))
        (multiSecretLevel2View setup.toTwoLevelSetup setup.k_le_m) := by
  have : Fact p.Prime := ⟨setup.prime_p⟩
  have hid : multiSecretLevel2View setup.toTwoLevelSetup setup.k_le_m =
      multiSecretLevel1View setup.toTwoLevelSetup setup.k_le_m id := by
    funext par msg i
    ext
    · rfl
    · simp only [multiSecretLevel2View, multiSecretLevel1View,
        multiSecretLevel2Share_eq_eval, multiSecretLevel1Share_eq_eval,
        eval_multiSecretPoly, eval_multiSecretHashPoly, id_eq]
  rw [hid]
  exact multiSecret_level1_not_viewIndist setup id ⟨0, 1, zero_ne_one⟩

/-- **Standing-Hypothesis Non-Vacuity Witness**: the concrete parameters of Example 3.1
(`p = 199`, `t = 5`, `m = 11`, `k = 5`, `H(n) = 3^n mod 199`) unconditionally inhabit all
hypotheses of `multiSecret_level1_not_viewIndist`. -/
theorem multiSecret_refutation_nonvacuous :
    ∃ x y : ZMod 199, ex1Hash x ≠ ex1Hash y ∧
      ¬ AccessViewIndist (ThresholdAccessStructure (Fin 11) 5)
          (SourceClass.singleton (uniformParityDist (m := 11) (k := 5) ex1Setup.prime_p))
          (multiSecretLevel1View ex1Setup.toTwoLevelSetup ex1Setup.k_le_m ex1Hash) :=
  ⟨0, 1, ex1Hash_zero_ne_one,
    multiSecret_level1_not_viewIndist ex1Setup ex1Hash ⟨0, 1, ex1Hash_zero_ne_one⟩⟩

/-- **Share-Size Obstruction for Section 3.2**: because `1 < k` implies `p < p ^ k`, NO
perfectly private `(t, m)`-threshold scheme over `ZMod p` sharing a `k`-element secret
`Fin k → ZMod p` with a common public scalar `s̃ : ZMod p` and single-element shares in
`ZMod p` can exist for any `MultiSecretSetup p t m k`. -/
theorem multiSecret_no_perfect_singleField_scheme (setup : MultiSecretSetup p t m k)
    {Key : Type*} {sources : SourceClass Key} {P : PMF Key} (hP : P ∈ sources)
    (pub : Key → (Fin k → ZMod p) → ZMod p)
    (localShare : Key → (Fin k → ZMod p) → Fin m → ZMod p)
    (reconstruct : (S : Finset (Fin m)) → (S → ZMod p × ZMod p) → (Fin k → ZMod p))
    (hcorr : PerfectlyCorrect (ThresholdAccessStructure (Fin m) t)
      (fun r s i => (pub r s, localShare r s i)) reconstruct) :
    ¬ ViewIndist (ThresholdAccessStructure (Fin m) t) sources
        (fun r s i => (pub r s, localShare r s i)) := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  intro hpriv
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (i : ℕ) < t
  have hScard : S.card = t := by
    have hbij : S = Finset.univ.image (fun j : Fin t =>
        (⟨j.1, lt_of_lt_of_le j.isLt setup.t_le_m⟩ : Fin m)) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  let i₀ : Fin m := ⟨0, lt_of_lt_of_le setup.t_pos setup.t_le_m⟩
  have hi₀ : i₀ ∈ S := by
    simp [S, i₀, setup.t_pos]
  have hauth : (ThresholdAccessStructure (Fin m) t).authorized S := by
    change t ≤ S.card
    exact le_of_eq hScard.symm
  have hunauth : ¬ (ThresholdAccessStructure (Fin m) t).authorized (S.erase i₀) := by
    change ¬ t ≤ (S.erase i₀).card
    rw [Finset.card_erase_of_mem hi₀, hScard]
    have ht := setup.one_lt_t
    omega
  have hle := card_secret_le_card_localShare_of_public hcorr hpriv hP hi₀
    (by rw [hScard]; exact setup.one_lt_t) hauth hunauth
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card p] at hle
  have hp2 : 1 < p := setup.prime_p.one_lt
  have hk2 : 1 < k := setup.one_lt_k
  have hlt : p < p ^ k := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ k := Nat.pow_lt_pow_right hp2 hk2
  omega

end MultiSecretRefutation

/-! ### Part 4: Sharp Boundary Theorem (`k = 1`, `t < m`, Bijective `H`) -/

section SharpBoundary

/-- **Sharp Boundary Theorem**: when `k = 1` (a single secret element in `Fin 1 → ZMod p`),
`1 < t < m`, the `m - 1` parity coordinates are uniformly random, and `H : ZMod p → ZMod p`
is bijective, the Section 3.2 level-1 construction *is* perfectly private (`ViewIndist` and
`PosteriorPrivate`). This proves that the counterexample threshold `1 < k` in
`multiSecret_level1_not_viewIndist` is sharp. -/
theorem multiSecret_singleMessage_viewIndist {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (htm : t < m)
    (H : ZMod p → ZMod p) (hH : Function.Bijective H) :
    AccessViewIndist (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformParityDist (m := m) (k := 1) setup.prime_p))
        (multiSecretLevel1View setup (by have := setup.one_lt_t; omega : 1 ≤ m) H) := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  have h1m : 1 ≤ m := by have := setup.one_lt_t; omega
  have ht1_lt : t - 1 < m - 1 := by have := setup.one_lt_t; omega
  let eH : ZMod p ≃ ZMod p := Equiv.ofBijective H hH
  intro P hP S hS msg₀ msg₁
  rw [Set.mem_singleton_iff.mp hP]
  have hScard : S.card ≤ t - 1 := by
    change ¬ t ≤ S.card at hS
    have ht := setup.one_lt_t
    omega
  let s₀ : ZMod p := msg₀ 0
  let s₁ : ZMod p := msg₁ 0
  let lastIdx : Fin (m - 1) := ⟨m - 2, by have := setup.one_lt_t; omega⟩
  have hS_inj : Set.InjOn (fun i : S => setup.a i) (S.attach : Finset S) := by
    intro i _ j _ hij
    exact Subtype.ext (setup.a_injective hij)
  let corrPoly (a b sTilde : ZMod p) : Polynomial (ZMod p) :=
    Lagrange.interpolate S.attach (fun i : S => setup.a i)
      (fun i : S => (H (sTilde - a) - H (sTilde - b)) / setup.a i)
  let shift (a b sTilde : ZMod p) : Fin (t - 1) → ZMod p :=
    fun u => (corrPoly a b sTilde).coeff u
  have hcorr_deg (a b sTilde : ZMod p) : (corrPoly a b sTilde).degree < (t - 1 : ℕ) := by
    refine (Lagrange.degree_interpolate_lt _ hS_inj).trans_le ?_
    simpa [Finset.card_attach] using (show (S.card : WithBot ℕ) ≤ (t - 1 : ℕ) from mod_cast hScard)
  have hcorr_eq_poly (a b sTilde : ZMod p) :
      corrPoly a b sTilde = polyOfCoeffs (shift a b sTilde) := by
    ext n
    rw [coeff_polyOfCoeffs]
    split_ifs with hn
    · rfl
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (hcorr_deg a b sTilde) (by exact_mod_cast Nat.le_of_not_lt hn))
  have hshift_zero (a b sTilde : ZMod p) (i : S) :
      H (sTilde - b) +
          ∑ u : Fin (t - 1), shift a b sTilde u * setup.a i ^ ((u : ℕ) + 1) =
        H (sTilde - a) := by
    have hev : (corrPoly a b sTilde).eval (setup.a i) =
        (H (sTilde - a) - H (sTilde - b)) / setup.a i :=
      Lagrange.eval_interpolate_at_node _ hS_inj (Finset.mem_attach S i)
    rw [hcorr_eq_poly, eval_polyOfCoeffs] at hev
    have hmul := congrArg (· * setup.a i) hev
    rw [div_mul_cancel₀ _ (setup.a_nonzero i), Finset.sum_mul] at hmul
    have hsum :
        ∑ u : Fin (t - 1), shift a b sTilde u * setup.a i ^ ((u : ℕ) + 1) =
          H (sTilde - a) - H (sTilde - b) := by
      rw [← hmul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pow_succ]
      ring
    rw [hsum]
    ring
  have hshift_add (a b sTilde : ZMod p) :
      shift a b sTilde + shift b a sTilde = 0 := by
    have hcorr_add : corrPoly a b sTilde + corrPoly b a sTilde = 0 := by
      dsimp only [corrPoly]
      rw [← map_add]
      have hfun_zero :
          (fun i : S => (H (sTilde - a) - H (sTilde - b)) / setup.a i) +
            (fun i : S => (H (sTilde - b) - H (sTilde - a)) / setup.a i) = 0 := by
        funext i
        simp only [Pi.add_apply, Pi.zero_apply]
        ring
      rw [hfun_zero, map_zero]
    funext u
    change (corrPoly a b sTilde).coeff u + (corrPoly b a sTilde).coeff u = 0
    rw [← coeff_add, hcorr_add, coeff_zero]
  let stepFun (a b : ZMod p) (par : Fin (m - 1) → ZMod p) : Fin (m - 1) → ZMod p :=
    let sTilde := a + ∑ r : Fin (m - 1), par r
    let mid : Fin (m - 1) → ZMod p := fun r =>
      if h : (r : ℕ) < t - 1 then
        sTilde - eH.symm (H (sTilde - par r) + shift a b sTilde ⟨r.1, h⟩)
      else par r
    Function.update mid lastIdx ((sTilde - b) - ∑ r ∈ Finset.univ.erase lastIdx, mid r)
  have hstep_ne (a b : ZMod p) (par : Fin (m - 1) → ZMod p)
      (r : Fin (m - 1)) (hr : r ≠ lastIdx) :
      stepFun a b par r =
        if h : (r : ℕ) < t - 1 then
          (a + ∑ q : Fin (m - 1), par q) -
            eH.symm (H ((a + ∑ q : Fin (m - 1), par q) - par r) +
              shift a b (a + ∑ q : Fin (m - 1), par q) ⟨r.1, h⟩)
        else par r := by
    dsimp only [stepFun]
    rw [Function.update_of_ne hr]
  have hstep_sum (a b : ZMod p) (par : Fin (m - 1) → ZMod p) :
      b + ∑ r : Fin (m - 1), stepFun a b par r = a + ∑ r : Fin (m - 1), par r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    have herase :
        ∑ r ∈ Finset.univ.erase lastIdx, stepFun a b par r =
          ∑ r ∈ Finset.univ.erase lastIdx,
            (if h : (r : ℕ) < t - 1 then
              (a + ∑ x, par x) -
                eH.symm (H (a + ∑ x, par x - par r) + shift a b (a + ∑ x, par x) ⟨r.1, h⟩)
            else par r) :=
      Finset.sum_congr rfl fun r hr => hstep_ne a b par r (Finset.ne_of_mem_erase hr)
    rw [herase]
    dsimp only [stepFun]
    rw [Function.update_self]
    ring
  have hstep_inv (a b : ZMod p) (par : Fin (m - 1) → ZMod p) :
      stepFun b a (stepFun a b par) = par := by
    let sTilde := a + ∑ r : Fin (m - 1), par r
    have hs : b + ∑ r : Fin (m - 1), stepFun a b par r = sTilde := hstep_sum a b par
    have hcoord (r : Fin (m - 1)) (hr : r ≠ lastIdx) :
        stepFun b a (stepFun a b par) r = par r := by
      rw [hstep_ne b a (stepFun a b par) r hr, hs]
      split_ifs with hlt
      · have hstep_r :
            stepFun a b par r =
              sTilde - eH.symm (H (sTilde - par r) + shift a b sTilde ⟨r.1, hlt⟩) := by
          rw [hstep_ne a b par r hr]
          simp only [hlt, ↓reduceDIte, sTilde]
        rw [hstep_r]
        have hsub : sTilde - (sTilde - eH.symm (H (sTilde - par r) +
            shift a b sTilde ⟨r.1, hlt⟩)) =
            eH.symm (H (sTilde - par r) + shift a b sTilde ⟨r.1, hlt⟩) := by ring
        rw [hsub]
        have hHe : H (eH.symm (H (sTilde - par r) + shift a b sTilde ⟨r.1, hlt⟩)) =
            H (sTilde - par r) + shift a b sTilde ⟨r.1, hlt⟩ :=
          eH.apply_symm_apply _
        rw [hHe, add_assoc]
        have hsh0 : shift a b sTilde ⟨r.1, hlt⟩ + shift b a sTilde ⟨r.1, hlt⟩ = 0 :=
          congrFun (hshift_add a b sTilde) ⟨r.1, hlt⟩
        rw [hsh0, add_zero]
        have heH_symm : eH.symm (H (sTilde - par r)) = sTilde - par r :=
          eH.symm_apply_apply (sTilde - par r)
        rw [heH_symm]
        ring
      · rw [hstep_ne a b par r hr]
        simp only [hlt, ↓reduceDIte]
    funext r
    by_cases hr : r = lastIdx
    · subst hr
      have htot := hstep_sum b a (stepFun a b par)
      rw [hs] at htot
      have hsum_eq :
          ∑ x : Fin (m - 1), stepFun b a (stepFun a b par) x = ∑ x : Fin (m - 1), par x :=
        add_left_cancel htot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)] at hsum_eq
      have her :
          ∑ x ∈ Finset.univ.erase lastIdx, stepFun b a (stepFun a b par) x =
            ∑ x ∈ Finset.univ.erase lastIdx, par x :=
        Finset.sum_congr rfl fun x hx => hcoord x (Finset.ne_of_mem_erase hx)
      rw [her] at hsum_eq
      exact add_right_cancel hsum_eq
    · exact hcoord r hr
  let Ψ : (Fin (m - 1) → ZMod p) ≃ (Fin (m - 1) → ZMod p) :=
    { toFun := stepFun s₀ s₁
      invFun := stepFun s₁ s₀
      left_inv := hstep_inv s₀ s₁
      right_inv := hstep_inv s₁ s₀ }
  have hview_eq (par : Fin (m - 1) → ZMod p) :
      (fun i : S => multiSecretLevel1View setup h1m H par msg₀ i) =
        (fun i : S => multiSecretLevel1View setup h1m H (Ψ par) msg₁ i) := by
    let sTilde := s₀ + ∑ r : Fin (m - 1), par r
    have hpub₀ : publicSum (combineMessageParity h1m msg₀ par) = sTilde := by
      rw [publicSum_combineMessageParity]
      simp [sTilde, s₀]
    have hpub₁ : publicSum (combineMessageParity h1m msg₁ (Ψ par)) = sTilde := by
      rw [publicSum_combineMessageParity]
      simpa [s₁, Ψ, sTilde] using hstep_sum s₀ s₁ par
    funext i
    ext
    · change publicSum (combineMessageParity h1m msg₀ par) =
        publicSum (combineMessageParity h1m msg₁ (Ψ par))
      rw [hpub₀, hpub₁]
    · change multiSecretLevel1Share setup H (combineMessageParity h1m msg₀ par) i =
        multiSecretLevel1Share setup H (combineMessageParity h1m msg₁ (Ψ par)) i
      rw [multiSecretLevel1Share_eq_eval, multiSecretLevel1Share_eq_eval,
        eval_multiSecretHashPoly, eval_multiSecretHashPoly]
      have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel setup.t_pos
      let eT : Fin ((t - 1) + 1) ≃ Fin t := finCongr ht_eq
      rw [← Equiv.sum_comp eT, ← Equiv.sum_comp eT, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0_lhs :
          H (alphaCoeff (combineMessageParity h1m msg₀ par)
              ⟨(eT 0).1, lt_of_lt_of_le (eT 0).isLt setup.t_le_m⟩) *
            setup.a i ^ (eT 0 : ℕ) = H (sTilde - s₀) := by
        rw [alphaCoeff_eq_publicSum_sub, hpub₀]
        have hidx : (⟨(eT 0).1, lt_of_lt_of_le (eT 0).isLt setup.t_le_m⟩ : Fin m) =
            ⟨(0 : Fin 1).1, lt_of_lt_of_le (0 : Fin 1).isLt h1m⟩ := by
          ext; simp [eT]
        have hcmp : combineMessageParity h1m msg₀ par
            ⟨(0 : Fin 1).1, lt_of_lt_of_le (0 : Fin 1).isLt h1m⟩ = msg₀ 0 :=
          combineMessageParity_lt h1m msg₀ par 0
        rw [hidx, hcmp]
        simp [eT, s₀]
      have h0_rhs :
          H (alphaCoeff (combineMessageParity h1m msg₁ (Ψ par))
              ⟨(eT 0).1, lt_of_lt_of_le (eT 0).isLt setup.t_le_m⟩) *
            setup.a i ^ (eT 0 : ℕ) = H (sTilde - s₁) := by
        rw [alphaCoeff_eq_publicSum_sub, hpub₁]
        have hidx : (⟨(eT 0).1, lt_of_lt_of_le (eT 0).isLt setup.t_le_m⟩ : Fin m) =
            ⟨(0 : Fin 1).1, lt_of_lt_of_le (0 : Fin 1).isLt h1m⟩ := by
          ext; simp [eT]
        have hcmp : combineMessageParity h1m msg₁ (Ψ par)
            ⟨(0 : Fin 1).1, lt_of_lt_of_le (0 : Fin 1).isLt h1m⟩ = msg₁ 0 :=
          combineMessageParity_lt h1m msg₁ (Ψ par) 0
        rw [hidx, hcmp]
        simp [eT, s₁]
      rw [h0_lhs, h0_rhs]
      have htail_rhs :
          ∑ u : Fin (t - 1),
              H (alphaCoeff (combineMessageParity h1m msg₁ (Ψ par))
                ⟨(eT u.succ).1, lt_of_lt_of_le (eT u.succ).isLt setup.t_le_m⟩) *
                setup.a i ^ (eT u.succ : ℕ) =
            (∑ u : Fin (t - 1),
              H (alphaCoeff (combineMessageParity h1m msg₀ par)
                ⟨(eT u.succ).1, lt_of_lt_of_le (eT u.succ).isLt setup.t_le_m⟩) *
                setup.a i ^ (eT u.succ : ℕ)) +
            ∑ u : Fin (t - 1), shift s₀ s₁ sTilde u * setup.a i ^ ((u : ℕ) + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu_val : (eT u.succ : ℕ) = (u : ℕ) + 1 := by simp [eT]
        have hge : 1 ≤ (eT u.succ : ℕ) := by omega
        have hpar_idx : (⟨(eT u.succ).1 - 1, by omega⟩ : Fin (m - 1)) =
            ⟨u.1, lt_trans u.isLt ht1_lt⟩ := by
          ext; simp [hu_val]
        have hne_last : (⟨u.1, lt_trans u.isLt ht1_lt⟩ : Fin (m - 1)) ≠ lastIdx := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [lastIdx] at hv
          have hu_lt := u.isLt
          omega
        have hα₁ :
            alphaCoeff (combineMessageParity h1m msg₁ (Ψ par))
              ⟨(eT u.succ).1, lt_of_lt_of_le (eT u.succ).isLt setup.t_le_m⟩ =
              eH.symm (H (sTilde - par ⟨u.1, lt_trans u.isLt ht1_lt⟩) +
                shift s₀ s₁ sTilde u) := by
          rw [alphaCoeff_eq_publicSum_sub, hpub₁,
            combineMessageParity_ge h1m msg₁ (Ψ par) _ hge, hpar_idx]
          change sTilde - stepFun s₀ s₁ par ⟨u.1, lt_trans u.isLt ht1_lt⟩ = _
          rw [hstep_ne s₀ s₁ par ⟨u.1, lt_trans u.isLt ht1_lt⟩ hne_last]
          simp only [u.isLt, ↓reduceDIte, sTilde]
          ring
        have hα₀ :
            alphaCoeff (combineMessageParity h1m msg₀ par)
              ⟨(eT u.succ).1, lt_of_lt_of_le (eT u.succ).isLt setup.t_le_m⟩ =
              sTilde - par ⟨u.1, lt_trans u.isLt ht1_lt⟩ := by
          rw [alphaCoeff_eq_publicSum_sub, hpub₀,
            combineMessageParity_ge h1m msg₀ par _ hge, hpar_idx]
        rw [hα₁, hα₀, hu_val]
        have hHe :
            H (eH.symm (H (sTilde - par ⟨u.1, lt_trans u.isLt ht1_lt⟩) + shift s₀ s₁ sTilde u)) =
              H (sTilde - par ⟨u.1, lt_trans u.isLt ht1_lt⟩) + shift s₀ s₁ sTilde u :=
          eH.apply_symm_apply _
        rw [hHe, add_mul]
      rw [htail_rhs, ← hshift_zero s₀ s₁ sTilde i]
      ring
  change PMF.map (fun par : Fin (m - 1) → ZMod p =>
        (fun i : S => multiSecretLevel1View setup h1m H par msg₀ i : S → ZMod p × ZMod p))
        (uniformOfFintype (Fin (m - 1) → ZMod p)) =
      PMF.map (fun par' : Fin (m - 1) → ZMod p =>
        (fun i : S => multiSecretLevel1View setup h1m H par' msg₁ i : S → ZMod p × ZMod p))
        (uniformOfFintype (Fin (m - 1) → ZMod p))
  have hfun :
      (fun par : Fin (m - 1) → ZMod p =>
          (fun i : S => multiSecretLevel1View setup h1m H par msg₀ i : S → ZMod p × ZMod p)) =
        (fun par' : Fin (m - 1) → ZMod p =>
          (fun i : S => multiSecretLevel1View setup h1m H par' msg₁ i :
            S → ZMod p × ZMod p)) ∘ Ψ := by
    funext par
    exact hview_eq par
  rw [hfun, ← PMF.map_comp, uniformOfFintype_map_equiv Ψ]

/-- Equivalent posterior-privacy statement for the sharp `k = 1` boundary. -/
theorem multiSecret_singleMessage_posteriorPrivate {p t m : ℕ}
    (setup : TwoLevelSetup p t m) (htm : t < m)
    (H : ZMod p → ZMod p) (hH : Function.Bijective H) :
    AccessPosteriorPrivate (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformParityDist (m := m) (k := 1) setup.prime_p))
        (multiSecretLevel1View setup (by have := setup.one_lt_t; omega : 1 ≤ m) H) := by
  change PosteriorPrivate _ _ _
  rw [posteriorPrivate_iff_viewIndist]
  exact multiSecret_singleMessage_viewIndist setup htm H hH

end SharpBoundary

end Papers.arxiv_2209_03670
