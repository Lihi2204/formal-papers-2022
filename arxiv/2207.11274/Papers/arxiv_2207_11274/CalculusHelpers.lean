module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Ceroni, Alain Delgado, Soran
   Jahangiri, Juan Miguel Arrazola, "Tailgating quantum circuits for high-order energy
   derivatives", arXiv:2207.11274, https://arxiv.org/abs/2207.11274. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11274.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Multivariate Calculus, Leibniz Rule, Polarization, and Taylor Helpers (`arXiv:2207.11274`)

This module supplies the reusable multivariate differential-calculus machinery used throughout the
proofs of Lemma 1, Corollary 1, Lemma 2, Theorem 1, and Appendix B of `arXiv:2207.11274`:

* `sublistSplits` and `properSublistSplits`: combinatorial partitions of a direction list `vs`
  for the exact multivariate bilinear Leibniz rule (`iteratedFDerivAlong_bilinear` and
  `iteratedFDerivAlong_bilinear_split`).
* Local `ContDiffAt` analogues of `TauCeti.iteratedFDerivAlong` lemmas (Schwarz symmetry,
  agreement with `iteratedFDeriv`, linearity, and composition with continuous linear maps).
* `symmetric_multilinear_eq_zero_of_diag_eq_zero`: algebraic polarization identity for symmetric
  multilinear maps over `ℝ`.
* `isLittleO_of_iteratedFDeriv_eq_zero`, `iteratedFDeriv_eq_zero_of_isLittleO`, and
  `iteratedFDeriv_eq_of_norm_sub_le_punctured`: equivalence between vanishing derivatives up to
  order `k` and `o(‖R - R₀‖^k)` flatness, plus the norm-comparison transfer step of Theorem 1.
* Smoothness, self-adjointness, coordinate expansion (Eq. 10 / `eqn:taylor`), and
  derivative-matching properties of `taylorHamiltonian`.
-/

public section

namespace Papers.arxiv_2207_11274

open scoped ComplexInnerProductSpace InnerProductSpace ContDiff Topology
open Filter

section SublistSplits

/-- All ordered partitions of a list `vs` into two complementary order-preserving sublists
`(us, ws)`, used to index the multivariate bilinear Leibniz rule. -/
def sublistSplits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | v :: vs =>
    (sublistSplits vs).map (fun p ↦ (v :: p.1, p.2)) ++
      (sublistSplits vs).map (fun p ↦ (p.1, v :: p.2))

/-- The proper (both halves nonempty) partitions of `vs` into two complementary sublists. -/
def properSublistSplits {α : Type*} (vs : List α) : List (List α × List α) :=
  (sublistSplits vs).filter fun p ↦ !p.1.isEmpty && !p.2.isEmpty

/-- Every split `(us, ws)` of `vs` preserves total length: `us.length + ws.length = vs.length`. -/
theorem sublistSplits_length {α : Type*} {vs : List α} {p : List α × List α}
    (hp : p ∈ sublistSplits vs) :
    p.1.length + p.2.length = vs.length := by
  induction vs generalizing p with
  | nil =>
    simp only [sublistSplits, List.mem_singleton] at hp
    subst hp
    rfl
  | cons v vs ih =>
    simp only [sublistSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := ih hq; simp only [List.length_cons]; omega
    · have := ih hq; simp only [List.length_cons]; omega

/-- In a split `(us, ws)` of `vs`, both halves have length at most `vs.length`. -/
theorem sublistSplits_length_le {α : Type*} {vs : List α} {p : List α × List α}
    (hp : p ∈ sublistSplits vs) :
    p.1.length ≤ vs.length ∧ p.2.length ≤ vs.length := by
  have h := sublistSplits_length hp
  omega

/-- Every proper split `(us, ws)` of `vs` has both halves strictly shorter than `vs` and
nonempty. -/
theorem properSublistSplits_length {α : Type*} {vs : List α} {p : List α × List α}
    (hp : p ∈ properSublistSplits vs) :
    1 ≤ p.1.length ∧ p.1.length < vs.length ∧ 1 ≤ p.2.length ∧ p.2.length < vs.length := by
  simp only [properSublistSplits, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hp
  have hsum := sublistSplits_length hp.1
  have h1 : 1 ≤ p.1.length := List.length_pos_of_ne_nil hp.2.1
  have h2 : 1 ≤ p.2.length := List.length_pos_of_ne_nil hp.2.2
  omega

private theorem sublistSplits_filter_snd_empty {α : Type*} (vs : List α) :
    (sublistSplits vs).filter (fun p ↦ p.2.isEmpty) = [(vs, [])] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sublistSplits, List.filter_append, List.filter_map, List.filter_map]
    simp [Function.comp_def, ih]

/-- Filtering `sublistSplits vs` for splits with empty first component leaves only `([], vs)`. -/
theorem sublistSplits_filter_fst_empty {α : Type*} (vs : List α) :
    (sublistSplits vs).filter (fun p ↦ p.1.isEmpty) = [([], vs)] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sublistSplits, List.filter_append, List.filter_map, List.filter_map]
    simp [Function.comp_def, ih]

/-- For a two-element list `[a, b]`, the proper splits are `[([a], [b]), ([b], [a])]`. -/
theorem properSublistSplits_pair {α : Type*} (a b : α) :
    properSublistSplits [a, b] = [([a], [b]), ([b], [a])] := by
  rfl

private theorem list_sum_eq_filter_add_filter_not {α M : Type*} [AddCommMonoid M]
    (L : List α) (P : α → Bool) (f : α → M) :
    (L.map f).sum = ((L.filter P).map f).sum + ((L.filter fun x ↦ !P x).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hPa : P a
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hPa, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, ih]
      rw [add_left_comm]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hPa, ↓reduceIte,
        Bool.not_true, Bool.false_eq_true, ih]
      rw [add_assoc]

/-- For a nonempty direction list `vs`, summing `F p.1 p.2` over `sublistSplits vs` separates into
the two endpoint terms `F vs [] + F [] vs` plus the sum over `properSublistSplits vs`. -/
theorem sum_sublistSplits_eq_ends_add_proper {α M : Type*} [AddCommMonoid M] {vs : List α}
    (hvs : vs ≠ []) (F : List α → List α → M) :
    ((sublistSplits vs).map fun p ↦ F p.1 p.2).sum =
      F vs [] + F [] vs + ((properSublistSplits vs).map fun p ↦ F p.1 p.2).sum := by
  rw [list_sum_eq_filter_add_filter_not (sublistSplits vs)
    (fun p ↦ p.1.isEmpty || p.2.isEmpty) (fun p ↦ F p.1 p.2)]
  have hnot : (sublistSplits vs).filter (fun p ↦ !(p.1.isEmpty || p.2.isEmpty)) =
      properSublistSplits vs := by
    simp only [properSublistSplits, Bool.not_or]
  rw [hnot]
  congr 1
  rw [list_sum_eq_filter_add_filter_not
    ((sublistSplits vs).filter fun p ↦ p.1.isEmpty || p.2.isEmpty)
    (fun p ↦ p.2.isEmpty) (fun p ↦ F p.1 p.2)]
  have h1 : ((sublistSplits vs).filter fun p ↦ p.1.isEmpty || p.2.isEmpty).filter
      (fun p ↦ p.2.isEmpty) = [(vs, [])] := by
    rw [List.filter_filter]
    have hpred : (fun p : List α × List α ↦ p.2.isEmpty && (p.1.isEmpty || p.2.isEmpty)) =
        fun p ↦ p.2.isEmpty := by
      funext p; cases p.1.isEmpty <;> cases p.2.isEmpty <;> rfl
    rw [hpred, sublistSplits_filter_snd_empty]
  have h2 : ((sublistSplits vs).filter fun p ↦ p.1.isEmpty || p.2.isEmpty).filter
      (fun p ↦ !p.2.isEmpty) = [([], vs)] := by
    rw [List.filter_filter]
    have hpred : ∀ p ∈ sublistSplits vs,
        (!p.2.isEmpty && (p.1.isEmpty || p.2.isEmpty)) = p.1.isEmpty := by
      intro p hp
      have hlen := sublistSplits_length hp
      have hpos : 0 < vs.length := List.length_pos_of_ne_nil hvs
      cases h1p : p.1.isEmpty <;> cases h2p : p.2.isEmpty
      · rfl
      · rfl
      · rfl
      · simp only [List.isEmpty_iff] at h1p h2p
        rw [h1p, h2p] at hlen
        simp at hlen
        omega
    rw [List.filter_congr hpred, sublistSplits_filter_fst_empty]
  rw [h1, h2]
  simp

end SublistSplits

section LocalIteratedFDerivAlong

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local `ContDiffAt` regularity of `TauCeti.iteratedFDerivAlong`. -/
theorem contDiffAt_iteratedFDerivAlong {n m : WithTop ℕ∞} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) (vs : List E) (hvs : m + (vs.length : ℕ∞ω) ≤ n) :
    ContDiffAt ℝ m (TauCeti.iteratedFDerivAlong ℝ vs f) x := by
  induction vs generalizing m with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, add_zero] at hvs
    simpa only [TauCeti.iteratedFDerivAlong_nil] using hf.of_le hvs
  | cons v vs ih =>
    have hvs' : (m + 1) + (vs.length : ℕ∞ω) ≤ n := by
      have heq : m + 1 + (vs.length : ℕ∞ω) = m + ((v :: vs).length : ℕ∞ω) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [add_assoc, add_comm (1 : ℕ∞ω)]
      exact heq ▸ hvs
    have hprev : ContDiffAt ℝ (m + 1) (TauCeti.iteratedFDerivAlong ℝ vs f) x := ih hvs'
    have hfderiv : ContDiffAt ℝ m (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) x :=
      hprev.fderiv_right le_rfl
    have heval : ContDiffAt ℝ m (fun y ↦ fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) y v) x :=
      (ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt.comp x hfderiv
    simpa only [TauCeti.iteratedFDerivAlong_cons] using heval

/-- Local differentiability of `TauCeti.iteratedFDerivAlong`. -/
theorem differentiableAt_iteratedFDerivAlong {n : WithTop ℕ∞} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) (vs : List E) (hvs : (vs.length : ℕ∞ω) < n) :
    DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x := by
  have h1 : (1 : ℕ∞ω) + (vs.length : ℕ∞ω) ≤ n := by
    match n with
    | ⊤ => exact le_top
    | ((⊤ : ℕ∞) : ℕ∞ω) => exact WithTop.coe_le_coe.mpr le_top
    | ((k : ℕ) : ℕ∞ω) =>
      have hlt : vs.length < k := by exact_mod_cast hvs
      have hle : 1 + vs.length ≤ k := by omega
      exact_mod_cast hle
  exact (contDiffAt_iteratedFDerivAlong hf vs h1).differentiableAt one_ne_zero

/-- Local linearity of `TauCeti.iteratedFDerivAlong` under composition on the left with a
continuous linear map `L`. -/
theorem iteratedFDerivAlong_clm_comp_left (L : F →L[ℝ] G) {f : E → F} {x : E} (vs : List E)
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ L (f y)) x =
      L (TauCeti.iteratedFDerivAlong ℝ vs f x) := by
  induction vs generalizing x with
  | nil => simp only [TauCeti.iteratedFDerivAlong_nil]
  | cons v vs ih =>
    have hprev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (vs.length : ℕ) f y :=
      (hf.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)
    have hev : TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ L (f y)) =ᶠ[𝓝 x]
        fun y ↦ L (TauCeti.iteratedFDerivAlong ℝ vs f y) :=
      hprev.mono fun y hy ↦ ih hy
    have hdiff : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x :=
      differentiableAt_iteratedFDerivAlong hf vs (by exact_mod_cast Nat.lt_succ_self _)
    have hcomp : HasFDerivAt (fun y ↦ L (TauCeti.iteratedFDerivAlong ℝ vs f y))
        (L.comp (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x)) x :=
      L.hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, TauCeti.iteratedFDerivAlong_cons_apply]

/-- Local additivity of `TauCeti.iteratedFDerivAlong`. -/
theorem iteratedFDerivAlong_add_at {f g : E → F} {x : E} (vs : List E)
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) (hg : ContDiffAt ℝ (vs.length : ℕ) g x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f y + g y) x =
      TauCeti.iteratedFDerivAlong ℝ vs f x + TauCeti.iteratedFDerivAlong ℝ vs g x := by
  induction vs generalizing x with
  | nil => simp only [TauCeti.iteratedFDerivAlong_nil]
  | cons v vs ih =>
    have hprev_f : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (vs.length : ℕ) f y :=
      (hf.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)
    have hprev_g : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (vs.length : ℕ) g y :=
      (hg.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)
    have hev : TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f y + g y) =ᶠ[𝓝 x]
        fun y ↦ TauCeti.iteratedFDerivAlong ℝ vs f y + TauCeti.iteratedFDerivAlong ℝ vs g y := by
      filter_upwards [hprev_f, hprev_g] with y hyf hyg using ih hyf hyg
    have hdf := differentiableAt_iteratedFDerivAlong hf vs (by exact_mod_cast Nat.lt_succ_self _)
    have hdg := differentiableAt_iteratedFDerivAlong hg vs (by exact_mod_cast Nat.lt_succ_self _)
    have hadd : HasFDerivAt
        (fun y ↦ TauCeti.iteratedFDerivAlong ℝ vs f y + TauCeti.iteratedFDerivAlong ℝ vs g y)
        (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x +
          fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs g) x) x :=
      hdf.hasFDerivAt.add hdg.hasFDerivAt
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq, hadd.fderiv,
      add_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_cons_apply]

/-- Local subtraction formula for `TauCeti.iteratedFDerivAlong`. -/
theorem iteratedFDerivAlong_sub_at {f g : E → F} {x : E} (vs : List E)
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) (hg : ContDiffAt ℝ (vs.length : ℕ) g x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f y - g y) x =
      TauCeti.iteratedFDerivAlong ℝ vs f x - TauCeti.iteratedFDerivAlong ℝ vs g x := by
  have heq : (fun y ↦ f y - g y) = fun y ↦ f y + (-g) y := by
    funext y; simp [sub_eq_add_neg]
  have hneg : ContDiffAt ℝ (vs.length : ℕ) (-g) x := hg.neg
  rw [heq, iteratedFDerivAlong_add_at vs hf hneg, TauCeti.iteratedFDerivAlong_neg, Pi.neg_apply,
    sub_eq_add_neg]

/-- Local finite-sum linearity of `TauCeti.iteratedFDerivAlong`. -/
theorem iteratedFDerivAlong_finset_sum_at {ι : Type*} (s : Finset ι) (f : ι → E → F) {x : E}
    (vs : List E) (hf : ∀ i ∈ s, ContDiffAt ℝ (vs.length : ℕ) (f i) x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, TauCeti.iteratedFDerivAlong ℝ vs (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change TauCeti.iteratedFDerivAlong ℝ vs (0 : E → F) x = 0
    rw [TauCeti.iteratedFDerivAlong_zero]
    rfl
  | @insert a s ha ih =>
    have hfa : ContDiffAt ℝ (vs.length : ℕ) (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ (vs.length : ℕ) (fun y ↦ ∑ i ∈ s, f i y) x :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, iteratedFDerivAlong_add_at vs hfa hfs, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Local constant-scalar linearity of `TauCeti.iteratedFDerivAlong`. -/
theorem iteratedFDerivAlong_const_smul_at (c : ℝ) {f : E → F} {x : E} (vs : List E)
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ c • f y) x =
      c • TauCeti.iteratedFDerivAlong ℝ vs f x :=
  iteratedFDerivAlong_clm_comp_left (c • ContinuousLinearMap.id ℝ F) vs hf

/-- Local identification of `TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) f x` with
`iteratedFDeriv ℝ k f x m` under `ContDiffAt ℝ k f x`. -/
theorem iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at {f : E → F} {k : ℕ} {x : E}
    (hf : ContDiffAt ℝ k f x) (m : Fin k → E) :
    TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) f x = iteratedFDeriv ℝ k f x m := by
  induction k generalizing x with
  | zero =>
    simp [Subsingleton.elim m Fin.elim0]
  | succ k ih =>
    have hprev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y :=
      (hf.of_le (by exact_mod_cast Nat.le_succ k)).eventually (by simp)
    have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin k ↦ m i.succ) f =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ k f y (fun i : Fin k ↦ m i.succ) :=
      hprev.mono fun y hy ↦ ih hy (fun i ↦ m i.succ)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hdiff, iteratedFDeriv_succ_apply_left]
    rfl

/-- Local symmetry of adjacent directions in `TauCeti.iteratedFDerivAlong` (Schwarz theorem). -/
theorem iteratedFDerivAlong_swap_at {f : E → F} {x : E} (v w : E) (vs : List E)
    (hf : ContDiffAt ℝ ((v :: w :: vs).length : ℕ) f x) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) f x =
      TauCeti.iteratedFDerivAlong ℝ (w :: v :: vs) f x := by
  have h2 : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs f) x :=
    contDiffAt_iteratedFDerivAlong hf vs (by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring))
  have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hstep (a b : E) : TauCeti.iteratedFDerivAlong ℝ (a :: b :: vs) f x =
      fderiv ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) x a b := by
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
      fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [hstep v w, hstep w v]
  exact (h2.isSymmSndFDerivAt (by simp)) v w

/-- Local invariance of `TauCeti.iteratedFDerivAlong` under arbitrary permutations of the
direction list. -/
theorem iteratedFDerivAlong_perm_at {vs ws : List E} (h : vs.Perm ws) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) :
    TauCeti.iteratedFDerivAlong ℝ vs f x = TauCeti.iteratedFDerivAlong ℝ ws f x := by
  induction h generalizing x with
  | nil => rfl
  | @cons v l₁ l₂ hperm ih =>
    have hprev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (l₁.length : ℕ) f y :=
      (hf.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)
    have hev : TauCeti.iteratedFDerivAlong ℝ l₁ f =ᶠ[𝓝 x] TauCeti.iteratedFDerivAlong ℝ l₂ f :=
      hprev.mono fun y hy ↦ ih hy
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      hev.fderiv_eq]
  | swap v w l =>
    exact iteratedFDerivAlong_swap_at w v l hf
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hf).trans (ih₂ (h₁₂.length_eq ▸ hf))

/-- Local symmetry of `iteratedFDeriv ℝ k f x` under permutations of its `k` vector arguments. -/
theorem iteratedFDeriv_perm_at {f : E → F} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x)
    (σ : Equiv.Perm (Fin k)) (m : Fin k → E) :
    iteratedFDeriv ℝ k f x (m ∘ σ) = iteratedFDeriv ℝ k f x m := by
  rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at hf (m ∘ σ),
    ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at hf m]
  have hperm : (List.ofFn (m ∘ σ)).Perm (List.ofFn m) := by
    classical
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_ofFn]
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i₁ _ i₂ _ hEq
      exact σ.injective hEq
    · intro j hj
      exact ⟨σ.symm j, by simpa using hj, by simp⟩
  exact iteratedFDerivAlong_perm_at hperm (by simpa using hf)

/-- **Exact multivariate bilinear Leibniz rule**: the iterated directional derivative along `vs`
of `y ↦ B (f y) (g y)` is the sum over all complementary sublist splits `(us, ws)` of
`B (D_us f x) (D_ws g x)`. -/
theorem iteratedFDerivAlong_bilinear {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {f : E → X} {g : E → Y} {x : E} (vs : List E)
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) (hg : ContDiffAt ℝ (vs.length : ℕ) g x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ B (f y) (g y)) x =
      ((sublistSplits vs).map fun p ↦
        B (TauCeti.iteratedFDerivAlong ℝ p.1 f x) (TauCeti.iteratedFDerivAlong ℝ p.2 g x)).sum := by
  induction vs generalizing x with
  | nil =>
    simp [sublistSplits]
  | cons v vs ih =>
    have hprev_f : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (vs.length : ℕ) f y :=
      (hf.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)
    have hprev_g : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (vs.length : ℕ) g y :=
      (hg.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)
    have hev : TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ B (f y) (g y)) =ᶠ[𝓝 x]
        fun y ↦ ((sublistSplits vs).map fun p ↦
          B (TauCeti.iteratedFDerivAlong ℝ p.1 f y)
            (TauCeti.iteratedFDerivAlong ℝ p.2 g y)).sum := by
      filter_upwards [hprev_f, hprev_g] with y hyf hyg using ih hyf hyg
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq]
    have hterm : ∀ p ∈ sublistSplits vs,
        HasFDerivAt
          (fun y ↦ B (TauCeti.iteratedFDerivAlong ℝ p.1 f y)
            (TauCeti.iteratedFDerivAlong ℝ p.2 g y))
          (B.isBoundedBilinearMap.deriv
              (TauCeti.iteratedFDerivAlong ℝ p.1 f x, TauCeti.iteratedFDerivAlong ℝ p.2 g x) ∘L
            (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.1 f) x).prod
              (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.2 g) x)) x := by
      intro p hp
      have hlen := sublistSplits_length_le hp
      have hdf : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ p.1 f) x :=
        differentiableAt_iteratedFDerivAlong hf p.1
          (by exact_mod_cast Nat.lt_succ_of_le hlen.1)
      have hdg : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ p.2 g) x :=
        differentiableAt_iteratedFDerivAlong hg p.2
          (by exact_mod_cast Nat.lt_succ_of_le hlen.2)
      exact (B.isBoundedBilinearMap.hasFDerivAt _).comp x (hdf.hasFDerivAt.prodMk hdg.hasFDerivAt)
    have hsum_has : ∀ L : List (List E × List E), (∀ p ∈ L, p ∈ sublistSplits vs) →
        HasFDerivAt
          (fun y ↦ (L.map fun p ↦
            B (TauCeti.iteratedFDerivAlong ℝ p.1 f y)
              (TauCeti.iteratedFDerivAlong ℝ p.2 g y)).sum)
          ((L.map fun p ↦
            B.isBoundedBilinearMap.deriv
                (TauCeti.iteratedFDerivAlong ℝ p.1 f x, TauCeti.iteratedFDerivAlong ℝ p.2 g x) ∘L
              (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.1 f) x).prod
                (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.2 g) x)).sum) x := by
      intro L hL
      induction L with
      | nil => simpa using hasFDerivAt_const (0 : Z) x
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons]
        exact (hterm p (hL p (List.mem_cons_self ..))).add
          (ihL fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    rw [(hsum_has (sublistSplits vs) (fun _ h ↦ h)).fderiv]
    have hmap_apply : ∀ L : List (E →L[ℝ] Z), (L.sum) v = (L.map fun T ↦ T v).sum := by
      intro L
      induction L with
      | nil => simp
      | cons T L ihL => simp [ihL]
    rw [hmap_apply, List.map_map]
    simp only [sublistSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, TauCeti.iteratedFDerivAlong_cons_apply]
    have hsplit_sum : ∀ L : List (List E × List E),
        (L.map fun p ↦
          B (TauCeti.iteratedFDerivAlong ℝ p.1 f x)
            (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.2 g) x v) +
          B (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.1 f) x v)
            (TauCeti.iteratedFDerivAlong ℝ p.2 g x)).sum =
        (L.map fun p ↦
          B (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.1 f) x v)
            (TauCeti.iteratedFDerivAlong ℝ p.2 g x)).sum +
        (L.map fun p ↦
          B (TauCeti.iteratedFDerivAlong ℝ p.1 f x)
            (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ p.2 g) x v)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        abel
    exact hsplit_sum (sublistSplits vs)

/-- Endpoint-separated multivariate bilinear Leibniz rule for nonempty `vs`. -/
theorem iteratedFDerivAlong_bilinear_split {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {f : E → X} {g : E → Y} {x : E} {vs : List E} (hvs : vs ≠ [])
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) (hg : ContDiffAt ℝ (vs.length : ℕ) g x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ B (f y) (g y)) x =
      B (TauCeti.iteratedFDerivAlong ℝ vs f x) (g x) +
      B (f x) (TauCeti.iteratedFDerivAlong ℝ vs g x) +
      ((properSublistSplits vs).map fun p ↦
        B (TauCeti.iteratedFDerivAlong ℝ p.1 f x) (TauCeti.iteratedFDerivAlong ℝ p.2 g x)).sum := by
  rw [iteratedFDerivAlong_bilinear B vs hf hg,
    sum_sublistSplits_eq_ends_add_proper hvs
      (fun a b ↦ B (TauCeti.iteratedFDerivAlong ℝ a f x) (TauCeti.iteratedFDerivAlong ℝ b g x))]
  simp

private noncomputable def innerBilinH {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : ℋ →L[ℝ] ℋ →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ inner ℂ u v
          map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
          map_smul' := fun r v ↦ by
            simp only [RingHom.id_apply, ← Complex.coe_smul, inner_smul_right, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_eq_mul] }
    1 (fun u v ↦ by rw [one_mul]; exact norm_inner_le_norm u v)

private noncomputable def clmApplyBilinH {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : (ℋ →L[ℂ] ℋ) →L[ℝ] ℋ →L[ℝ] ℋ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun v ↦ A v
          map_add' := fun v₁ v₂ ↦ A.map_add v₁ v₂
          map_smul' := fun r v ↦ A.map_smul_of_tower r v }
      map_add' := fun A₁ A₂ ↦ by ext v; rfl
      map_smul' := fun r A ↦ by ext v; rfl }
    1 (fun A v ↦ by rw [one_mul]; exact A.le_opNorm v)

private noncomputable def realSmulBilinH {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : ℝ →L[ℝ] ℋ →L[ℝ] ℋ :=
  LinearMap.mkContinuous₂
    { toFun := fun r ↦
        { toFun := fun v ↦ (r : ℂ) • v
          map_add' := fun v₁ v₂ ↦ smul_add _ v₁ v₂
          map_smul' := fun s v ↦ smul_comm (r : ℂ) s v }
      map_add' := fun r₁ r₂ ↦ by
        ext v; simp [Complex.ofReal_add, add_smul]
      map_smul' := fun s r ↦ by
        ext v
        change ((s * r : ℝ) : ℂ) • v = s • ((r : ℂ) • v)
        rw [Complex.ofReal_mul, mul_smul, Complex.coe_smul] }
    1 (fun r v ↦ by
      rw [one_mul]
      change ‖(r : ℂ) • v‖ ≤ ‖r‖ * ‖v‖
      rw [norm_smul, Complex.norm_real])

/-- Multivariate Leibniz rule for complex inner products `y ↦ ⟪φ y, ψ y⟫_ℂ`. -/
theorem iteratedFDerivAlong_inner {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {φ ψ : E → ℋ} {x : E} (vs : List E)
    (hφ : ContDiffAt ℝ (vs.length : ℕ) φ x) (hψ : ContDiffAt ℝ (vs.length : ℕ) ψ x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ inner ℂ (φ y) (ψ y)) x =
      ((sublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ x)
          (TauCeti.iteratedFDerivAlong ℝ p.2 ψ x)).sum :=
  iteratedFDerivAlong_bilinear (innerBilinH (ℋ := ℋ)) vs hφ hψ

/-- Endpoint-separated multivariate Leibniz rule for `y ↦ ⟪φ y, ψ y⟫_ℂ` with `vs ≠ []`. -/
theorem iteratedFDerivAlong_inner_split {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {φ ψ : E → ℋ} {x : E} {vs : List E} (hvs : vs ≠ [])
    (hφ : ContDiffAt ℝ (vs.length : ℕ) φ x) (hψ : ContDiffAt ℝ (vs.length : ℕ) ψ x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ inner ℂ (φ y) (ψ y)) x =
      inner ℂ (TauCeti.iteratedFDerivAlong ℝ vs φ x) (ψ x) +
      inner ℂ (φ x) (TauCeti.iteratedFDerivAlong ℝ vs ψ x) +
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ x)
          (TauCeti.iteratedFDerivAlong ℝ p.2 ψ x)).sum :=
  iteratedFDerivAlong_bilinear_split (innerBilinH (ℋ := ℋ)) hvs hφ hψ

/-- Multivariate Leibniz rule for operator application `y ↦ H y (φ y)`. -/
theorem iteratedFDerivAlong_clm_apply_at {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {x : E} (vs : List E)
    (hH : ContDiffAt ℝ (vs.length : ℕ) H x) (hφ : ContDiffAt ℝ (vs.length : ℕ) φ x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ H y (φ y)) x =
      ((sublistSplits vs).map fun p ↦
        TauCeti.iteratedFDerivAlong ℝ p.1 H x (TauCeti.iteratedFDerivAlong ℝ p.2 φ x)).sum :=
  iteratedFDerivAlong_bilinear (clmApplyBilinH (ℋ := ℋ)) vs hH hφ

/-- Endpoint-separated multivariate Leibniz rule for `y ↦ H y (φ y)` with `vs ≠ []`. -/
theorem iteratedFDerivAlong_clm_apply_split {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {x : E} {vs : List E} (hvs : vs ≠ [])
    (hH : ContDiffAt ℝ (vs.length : ℕ) H x) (hφ : ContDiffAt ℝ (vs.length : ℕ) φ x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ H y (φ y)) x =
      TauCeti.iteratedFDerivAlong ℝ vs H x (φ x) +
      H x (TauCeti.iteratedFDerivAlong ℝ vs φ x) +
      ((properSublistSplits vs).map fun p ↦
        TauCeti.iteratedFDerivAlong ℝ p.1 H x (TauCeti.iteratedFDerivAlong ℝ p.2 φ x)).sum :=
  iteratedFDerivAlong_bilinear_split (clmApplyBilinH (ℋ := ℋ)) hvs hH hφ

/-- Endpoint-separated multivariate Leibniz rule for `y ↦ (c y : ℂ) • φ y` with `vs ≠ []`. -/
theorem iteratedFDerivAlong_real_smul_split {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {c : E → ℝ} {φ : E → ℋ} {x : E} {vs : List E} (hvs : vs ≠ [])
    (hc : ContDiffAt ℝ (vs.length : ℕ) c x) (hφ : ContDiffAt ℝ (vs.length : ℕ) φ x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ (c y : ℂ) • φ y) x =
      ((TauCeti.iteratedFDerivAlong ℝ vs c x : ℝ) : ℂ) • φ x +
      (c x : ℂ) • TauCeti.iteratedFDerivAlong ℝ vs φ x +
      ((properSublistSplits vs).map fun p ↦
        ((TauCeti.iteratedFDerivAlong ℝ p.1 c x : ℝ) : ℂ) •
          TauCeti.iteratedFDerivAlong ℝ p.2 φ x).sum :=
  iteratedFDerivAlong_bilinear_split (realSmulBilinH (ℋ := ℋ)) hvs hc hφ

/-- `ContDiffAt` for operator application `y ↦ H y (φ y)`. -/
@[fun_prop]
theorem contDiffAt_clm_apply_complex {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {n : WithTop ℕ∞} {x : E}
    (hH : ContDiffAt ℝ n H x) (hφ : ContDiffAt ℝ n φ x) :
    ContDiffAt ℝ n (fun y ↦ H y (φ y)) x :=
  (clmApplyBilinH (ℋ := ℋ)).isBoundedBilinearMap.contDiff.contDiffAt.comp x (hH.prodMk hφ)

/-- `ContDiffAt` for complex inner product `y ↦ ⟪φ y, ψ y⟫_ℂ`. -/
@[fun_prop]
theorem contDiffAt_inner_complex {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {φ ψ : E → ℋ} {n : WithTop ℕ∞} {x : E}
    (hφ : ContDiffAt ℝ n φ x) (hψ : ContDiffAt ℝ n ψ x) :
    ContDiffAt ℝ n (fun y ↦ inner ℂ (φ y) (ψ y)) x :=
  (innerBilinH (ℋ := ℋ)).isBoundedBilinearMap.contDiff.contDiffAt.comp x (hφ.prodMk hψ)

end LocalIteratedFDerivAlong

section PolarizationAndFlatness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Algebraic polarization identity**: a symmetric continuous `k`-multilinear map over `ℝ` that
vanishes on the diagonal `v ↦ M (fun _ ↦ v)` is identically zero. -/
theorem symmetric_multilinear_eq_zero_of_diag_eq_zero {k : ℕ} (M : E [×k]→L[ℝ] F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin k)) (m : Fin k → E), M (m ∘ σ) = M m)
    (hdiag : ∀ v : E, M (fun _ ↦ v) = 0) : M = 0 := by
  classical
  ext m
  have hzero :
      (∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) • M (fun _ ↦ ∑ i ∈ S, m i)) = 0 := by
    simp [hdiag]
  have hexpand :
      (∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) • M (fun _ ↦ ∑ i ∈ S, m i)) =
        (k.factorial : ℝ) • M m := by
    have hstep1 : ∀ S : Finset (Fin k),
        M (fun _ ↦ ∑ i ∈ S, m i) =
          ∑ f : Fin k → Fin k, if ∀ j, f j ∈ S then M (fun j ↦ m (f j)) else 0 := by
      intro S
      rw [M.map_sum_finset (fun _ i ↦ m i) (fun _ ↦ S)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext f
      simp [Fintype.mem_piFinset]
    simp_rw [hstep1, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ f : Fin k → Fin k,
        (∑ S : Finset (Fin k),
            ((-1 : ℝ) ^ (k - S.card)) • (if ∀ j, f j ∈ S then M (fun j ↦ m (f j)) else 0)) =
          if Function.Bijective f then M m else 0 := by
      intro f
      let I : Finset (Fin k) := Finset.univ.image f
      have hcond : ∀ S : Finset (Fin k), (∀ j, f j ∈ S) ↔ I ⊆ S := by
        intro S
        simp [I, Finset.subset_iff]
      simp_rw [hcond, smul_ite, smul_zero, ← Finset.sum_filter, ← Finset.sum_smul]
      have hcoeff :
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ I ⊆ S),
              (-1 : ℝ) ^ (k - S.card)) = if I = Finset.univ then 1 else 0 := by
        let C : Finset (Fin k) := Iᶜ
        have hbij :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ I ⊆ S),
                (-1 : ℝ) ^ (k - S.card)) =
              ∑ T ∈ C.powerset, (-1 : ℝ) ^ (C.card - T.card) := by
          refine Finset.sum_bij (fun S _ ↦ S \ I) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_powerset, C, Finset.subset_compl_iff_disjoint_right]
            exact disjoint_sdiff_self_left
          · intro S₁ hS₁ S₂ hS₂ hEq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
            have h1 := Finset.sdiff_union_of_subset hS₁
            have h2 := Finset.sdiff_union_of_subset hS₂
            rw [← h1, ← h2, hEq]
          · intro T hT
            refine ⟨T ∪ I, ?_, ?_⟩
            · simp
            · simp only [Finset.mem_powerset, C, Finset.subset_compl_iff_disjoint_right] at hT
              exact Finset.union_sdiff_cancel_right hT
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            have hcardS : (S \ I).card = S.card - I.card := Finset.card_sdiff_of_subset hS
            have hcardC : C.card = k - I.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            have hle1 : I.card ≤ S.card := Finset.card_le_card hS
            have hle2 : S.card ≤ k := by
              simpa [Fintype.card_fin] using Finset.card_le_univ S
            congr 1
            omega
        rw [hbij]
        by_cases hI : I = Finset.univ
        · have hC : C = ∅ := by simp [C, hI]
          simp [hI, hC]
        · have hCne : C.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hC0
            apply hI
            ext x
            have hx : x ∉ C := by simp [hC0]
            simpa [C] using hx
          simp only [hI, ↓reduceIte]
          have hpow : ∑ T ∈ C.powerset, (-1 : ℝ) ^ (C.card - T.card) =
              ∑ T ∈ C.powerset, (-1 : ℝ) ^ T.card := by
            refine Finset.sum_bij (fun T _ ↦ C \ T) ?_ ?_ ?_ ?_
            · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
            · intro T₁ hT₁ T₂ hT₂ hEq
              rw [Finset.mem_powerset] at hT₁ hT₂
              have := congrArg (fun X ↦ C \ X) hEq
              simpa [Finset.sdiff_sdiff_eq_self hT₁, Finset.sdiff_sdiff_eq_self hT₂] using this
            · intro T hT
              rw [Finset.mem_powerset] at hT
              exact ⟨C \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
                Finset.sdiff_sdiff_eq_self hT⟩
            · intro T hT
              rw [Finset.mem_powerset] at hT
              rw [Finset.card_sdiff_of_subset hT]
          rw [hpow]
          have hbinom : (∑ T ∈ C.powerset, (-1 : ℝ) ^ T.card) = ((-1 : ℝ) + 1) ^ C.card := by
            have := Finset.sum_powerset_apply_card (x := C) (fun n ↦ (-1 : ℝ) ^ n)
            rw [this, add_pow]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [mul_comm]
          rw [hbinom, neg_add_cancel, zero_pow hCne.card_pos.ne']
      rw [hcoeff]
      have hbij_iff : I = Finset.univ ↔ Function.Bijective f := by
        have hsurj : I = Finset.univ ↔ Function.Surjective f := by
          constructor
          · intro h y
            have hy : y ∈ I := h.symm ▸ Finset.mem_univ y
            simpa [I] using hy
          · intro hs
            ext y
            simpa [I] using hs y
        rw [hsurj]
        exact ⟨fun hs ↦ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, fun hb ↦ hb.2⟩
      by_cases hbij : Function.Bijective f
      · have hI : I = Finset.univ := hbij_iff.mpr hbij
        simp only [hI, ↓reduceIte, hbij, one_smul]
        let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f hbij
        exact hsymm σ m
      · have hI : I ≠ Finset.univ := fun h ↦ hbij (hbij_iff.mp h)
        simp only [hI, ↓reduceIte, hbij, zero_smul]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    congr 1
    have hcard : (Finset.univ.filter fun f : Fin k → Fin k ↦ Function.Bijective f).card =
        Fintype.card (Equiv.Perm (Fin k)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro f₁ _ f₂ _ hEq
        exact congrArg (fun e : Equiv.Perm (Fin k) ↦ (e : Fin k → Fin k)) hEq
      · intro σ _
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, Equiv.ext fun _ ↦ rfl⟩
    rw [hcard, Fintype.card_perm, Fintype.card_fin]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hexpand] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left hk0

/-- If `f` is `C^k` at `R₀` and all iterated derivatives of `f` of orders `0, …, k` vanish at `R₀`,
then `f R = o(‖R - R₀‖ ^ k)` as `R → R₀`. -/
theorem isLittleO_of_iteratedFDeriv_eq_zero {f : E → F} {R₀ : E} {k : ℕ}
    (hf : ContDiffAt ℝ k f R₀) (hzero : ∀ j ≤ k, iteratedFDeriv ℝ j f R₀ = 0) :
    f =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ k := by
  have hf0 : f R₀ = 0 := by
    have h0 := congrArg (fun M ↦ M Fin.elim0) (hzero 0 (Nat.zero_le k))
    simpa [iteratedFDeriv_zero_apply] using h0
  rcases k with _ | m
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt f R₀ := hf.continuousAt
    have hlim : Tendsto (fun R ↦ ‖f R‖) (𝓝 R₀) (𝓝 0) := by
      simpa [hf0] using hcont.norm.tendsto
    filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with R hR
    simpa [pow_zero] using hR.le
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt (iteratedFDeriv ℝ (m + 1) f) R₀ :=
      (hf.iteratedFDeriv_right (i := m + 1) (m := 0) (by simp)).continuousAt
    have hDk0 : iteratedFDeriv ℝ (m + 1) f R₀ = 0 := hzero (m + 1) le_rfl
    have hnear : ∀ᶠ z in 𝓝 R₀,
        ContDiffAt ℝ (m + 1 : ℕ) f z ∧ ‖iteratedFDeriv ℝ (m + 1) f z‖ ≤ c := by
      filter_upwards [hf.eventually (by simp),
        hcont.eventually (Metric.ball_mem_nhds _ hc)] with z hz hznorm
      refine ⟨hz, ?_⟩
      simpa [dist_eq_norm, hDk0] using hznorm.le
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
    filter_upwards [Metric.ball_mem_nhds R₀ hr] with R hR
    have hbound := TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero (s := Metric.ball R₀ r)
      (k := m) (M := c) (x := R₀) (y := R)
      (fun z hz ↦ (hball z hz).1) (convex_ball R₀ r) (Metric.mem_ball_self hr) hR
      (fun z hz ↦ (hball z hz).2)
      (fun i _ hi ↦ hzero i (Nat.le_succ_of_le hi))
    rw [hf0, sub_zero] at hbound
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hbound

/-- If a `C^k` function `f` satisfies `f R = o(‖R - R₀‖ ^ k)` as `R → R₀`, then all iterated
derivatives of `f` of order `j ≤ k` vanish at `R₀`. -/
theorem iteratedFDeriv_eq_zero_of_isLittleO {f : E → F} {R₀ : E} {k : ℕ}
    (hf : ContDiffAt ℝ k f R₀) (ho : f =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ k) :
    ∀ j ≤ k, iteratedFDeriv ℝ j f R₀ = 0 := by
  intro j hj
  refine symmetric_multilinear_eq_zero_of_diag_eq_zero _
    (fun σ m ↦ iteratedFDeriv_perm_at (hf.of_le (by exact_mod_cast hj)) σ m) (fun v ↦ ?_)
  let g : ℝ → F := fun t ↦ f (R₀ + t • v)
  have hg : ContDiffAt ℝ k g 0 :=
    (by simpa using hf : ContDiffAt ℝ k f (R₀ + (0 : ℝ) • v)).comp 0
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hline_tendsto : Tendsto (fun t : ℝ ↦ R₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 R₀) := by
    have hcont : Continuous fun t : ℝ ↦ R₀ + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  have hgo : g =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
    have h1 := ho.comp_tendsto hline_tendsto
    have h2 : (fun t : ℝ ↦ ‖(R₀ + t • v) - R₀‖ ^ k) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖v‖ ^ k, Filter.Eventually.of_forall fun t ↦ ?_⟩
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, norm_pow]
      rw [abs_of_nonneg (by positivity)]
      ring_nf
      exact le_rfl
    exact h1.trans_isBigO h2
  have hderiv_zero : ∀ i ≤ k, iteratedDeriv i g 0 = 0 := by
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ k g s := hg.eventually (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
    have hgon : ContDiffOn ℝ k g (Metric.ball 0 r) :=
      fun s hs ↦ (hball s hs).contDiffWithinAt
    have htaylor_nhds :
        (fun t : ℝ ↦ g t - taylorWithinEval g k (Metric.ball 0 r) 0 t) =o[𝓝 (0 : ℝ)]
          fun t : ℝ ↦ t ^ k := by
      have ht := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) hgon
      rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr)] at ht
      simpa only [sub_zero] using ht
    have hpoly_o : (fun t : ℝ ↦ taylorWithinEval g k (Metric.ball 0 r) 0 t) =o[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ k := by
      have := hgo.sub htaylor_nhds
      simpa [sub_sub_cancel] using this
    have hpoly_eq : ∀ t : ℝ, taylorWithinEval g k (Metric.ball 0 r) 0 t =
        ∑ i ∈ Finset.range (k + 1), ((i.factorial : ℝ)⁻¹ * t ^ i) • iteratedDeriv i g 0 := by
      intro t
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedDerivWithin_of_isOpen (Metric.isOpen_ball) (Metric.mem_ball_self hr)]
      simp only [sub_zero, mul_comm]
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ihi =>
      have hsum_o : (fun t : ℝ ↦
          ∑ l ∈ Finset.Ico i (k + 1), ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0)
          =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ i := by
        have hsub : (fun t : ℝ ↦
            ∑ l ∈ Finset.Ico i (k + 1), ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0) =
            fun t : ℝ ↦ taylorWithinEval g k (Metric.ball 0 r) 0 t := by
          funext t
          rw [hpoly_eq t, Finset.range_eq_Ico]
          symm
          rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le i) (Nat.le_succ_of_le hi)]
          have hfirst : (∑ l ∈ Finset.Ico 0 i,
              ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0) = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            rw [Finset.mem_Ico] at hl
            rw [ihi l hl.2 (le_trans hl.2.le hi), smul_zero]
          rw [hfirst, zero_add]
        rw [hsub]
        have hpow : (fun t : ℝ ↦ t ^ k) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ i := by
          refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
          have ht1 : |t| ≤ 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using ht : |t| < 1).le
          rw [one_mul, norm_pow, norm_pow, Real.norm_eq_abs]
          exact pow_le_pow_of_le_one (abs_nonneg t) ht1 hi
        exact hpoly_o.trans_isBigO hpow
      have hhigher : (fun t : ℝ ↦
          ∑ l ∈ Finset.Ico (i + 1) (k + 1), ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0)
          =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ i := by
        have hfun : (fun t : ℝ ↦
            ∑ l ∈ Finset.Ico (i + 1) (k + 1),
              ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0) =
            ∑ l ∈ Finset.Ico (i + 1) (k + 1),
              fun t : ℝ ↦ ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0 := by
          funext t; simp [Finset.sum_apply]
        rw [hfun]
        refine Asymptotics.IsLittleO.sum fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl
        have hpow : (fun t : ℝ ↦ t ^ l) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ i := by
          rw [Asymptotics.isLittleO_iff]
          intro c hc
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with t ht
          have htlt : |t| < min 1 c := by simpa [Metric.mem_ball, dist_eq_norm] using ht
          have ht1 : |t| ≤ 1 := (htlt.trans_le (min_le_left _ _)).le
          have htc : |t| ≤ c := (htlt.trans_le (min_le_right _ _)).le
          have hle : i + 1 ≤ l := hl.1
          calc ‖t ^ l‖ = |t| ^ l := by rw [norm_pow, Real.norm_eq_abs]
            _ ≤ |t| ^ (i + 1) := pow_le_pow_of_le_one (abs_nonneg t) ht1 hle
            _ = |t| * |t| ^ i := by rw [pow_succ, mul_comm]
            _ ≤ c * |t| ^ i := mul_le_mul_of_nonneg_right htc (pow_nonneg (abs_nonneg t) i)
            _ = c * ‖t ^ i‖ := by rw [norm_pow, Real.norm_eq_abs]
        have hconst : (fun t : ℝ ↦ ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0) =O[𝓝 0]
            fun t : ℝ ↦ t ^ l := by
          refine Asymptotics.isBigO_iff.mpr
            ⟨(l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l g 0‖, Filter.Eventually.of_forall fun t ↦ ?_⟩
          rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc, mul_comm ‖t ^ l‖,
            ← mul_assoc]
        exact hconst.trans_isLittleO hpow
      have hhead : (fun t : ℝ ↦ ((i.factorial : ℝ)⁻¹ * t ^ i) • iteratedDeriv i g 0)
          =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ i := by
        have hdiff := hsum_o.sub hhigher
        have hsplit : ∀ t : ℝ,
            (∑ l ∈ Finset.Ico i (k + 1), ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0) -
            (∑ l ∈ Finset.Ico (i + 1) (k + 1), ((l.factorial : ℝ)⁻¹ * t ^ l) • iteratedDeriv l g 0)
              = ((i.factorial : ℝ)⁻¹ * t ^ i) • iteratedDeriv i g 0 := by
          intro t
          rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hi), add_sub_cancel_right]
        simpa only [hsplit] using hdiff
      by_contra hne
      have hpos : 0 < (i.factorial : ℝ)⁻¹ * ‖iteratedDeriv i g 0‖ := by
        exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos i))) (norm_pos_iff.mpr hne)
      have hev := (Asymptotics.isLittleO_iff.mp hhead) (half_pos hpos)
      obtain ⟨δ, hδ, hball'⟩ := Metric.eventually_nhds_iff_ball.mp hev
      have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        linarith
      have hineq := hball' (δ / 2) ht_mem
      have hpow_pos : 0 < ‖(δ / 2) ^ i‖ := by
        rw [norm_pow, Real.norm_of_nonneg (half_pos hδ).le]
        exact pow_pos (half_pos hδ) i
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc,
        mul_comm ‖(δ / 2) ^ i‖, ← mul_assoc] at hineq
      linarith [le_of_mul_le_mul_right hineq hpow_pos]
  have hdiag_eq : iteratedDeriv j g 0 = iteratedFDeriv ℝ j f R₀ (fun _ ↦ v) := by
    have hfj : ContDiffAt ℝ (j : ℕ) f (R₀ + (0 : ℝ) • v) := by
      simpa using hf.of_le (by exact_mod_cast hj)
    simpa [g] using hfj.iteratedDeriv_comp_add_smul (y := v) (t := 0)
  rw [← hdiag_eq]
  exact hderiv_zero j hj

/-- **Norm-comparison transfer of derivatives (Proof of Theorem 1, `main.tex:539-541`)**:
on a nontrivial real normed space `E`, if `f, g, h` are `C^k` at `R₀`, `f` and `g` have matching
derivatives up to order `k` at `R₀`, and `‖h R - f R‖ ≤ ‖g R - f R‖` on a punctured neighborhood
`0 < ‖R - R₀‖ < δ`, then `h` and `f` have matching derivatives up to order `k` at `R₀`. -/
theorem iteratedFDeriv_eq_of_norm_sub_le_punctured [Nontrivial E] {f g h : E → F} {R₀ : E} {k : ℕ}
    (hf : ContDiffAt ℝ k f R₀) (hg : ContDiffAt ℝ k g R₀) (hh : ContDiffAt ℝ k h R₀)
    (hfg : ∀ j ≤ k, iteratedFDeriv ℝ j g R₀ = iteratedFDeriv ℝ j f R₀)
    (hle : ∀ᶠ R in 𝓝[≠] R₀, ‖h R - f R‖ ≤ ‖g R - f R‖) :
    ∀ j ≤ k, iteratedFDeriv ℝ j h R₀ = iteratedFDeriv ℝ j f R₀ := by
  have hgf_zero : ∀ j ≤ k, iteratedFDeriv ℝ j (fun R ↦ g R - f R) R₀ = 0 := by
    intro j hj
    change iteratedFDeriv ℝ j (g - f) R₀ = 0
    rw [iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast hj))
      (hf.of_le (by exact_mod_cast hj)), hfg j hj, sub_self]
  have hgo : (fun R ↦ g R - f R) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ k :=
    isLittleO_of_iteratedFDeriv_eq_zero (hg.sub hf) hgf_zero
  have hh0 : h R₀ = f R₀ := by
    have hcont_l : ContinuousAt (fun R ↦ ‖h R - f R‖) R₀ := (hh.sub hf).continuousAt.norm
    have hcont_r : ContinuousAt (fun R ↦ ‖g R - f R‖) R₀ := (hg.sub hf).continuousAt.norm
    have hlim_le : ‖h R₀ - f R₀‖ ≤ ‖g R₀ - f R₀‖ :=
      le_of_tendsto_of_tendsto (hcont_l.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont_r.tendsto.mono_left nhdsWithin_le_nhds) hle
    have hg0 : g R₀ = f R₀ := by
      have := congrArg (fun M ↦ M Fin.elim0) (hfg 0 (Nat.zero_le k))
      simpa [iteratedFDeriv_zero_apply] using this
    rw [hg0, sub_self, norm_zero] at hlim_le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hlim_le)
  have hle_nhds : ∀ᶠ R in 𝓝 R₀, ‖h R - f R‖ ≤ ‖g R - f R‖ := by
    rw [eventually_nhdsWithin_iff] at hle
    filter_upwards [hle] with R hR
    by_cases hEq : R = R₀
    · subst hEq; simp [hh0]
    · exact hR hEq
  have hho : (fun R ↦ h R - f R) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ k :=
    (Asymptotics.IsBigO.of_bound 1 (by simpa only [one_mul] using hle_nhds)).trans_isLittleO hgo
  have hhf_zero := iteratedFDeriv_eq_zero_of_isLittleO (hh.sub hf) hho
  intro j hj
  have hsub : iteratedFDeriv ℝ j (h - f) R₀ = 0 := hhf_zero j hj
  rw [iteratedFDeriv_sub_apply (hh.of_le (by exact_mod_cast hj))
    (hf.of_le (by exact_mod_cast hj)), sub_eq_zero] at hsub
  exact hsub

end PolarizationAndFlatness

section TaylorHamiltonianProperties

variable {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Every term `R ↦ c • M (fun _ ↦ R - R₀)` of `taylorHamiltonian` is smooth (`C^∞`). -/
@[fun_prop]
theorem contDiff_taylorHamiltonian (H : E → ℋ →L[ℂ] ℋ) (R₀ : E) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (taylorHamiltonian H R₀ m) := by
  have heq : taylorHamiltonian H R₀ m = fun R ↦ ∑ k ∈ Finset.range (m + 1),
      ((k.factorial : ℝ)⁻¹ : ℝ) • iteratedFDeriv ℝ k H R₀ (fun _ ↦ R - R₀) :=
    funext (taylorHamiltonian_eq_sum H R₀ m)
  rw [heq]
  refine ContDiff.sum fun k _ ↦ ?_
  refine ContDiff.const_smul ((k.factorial : ℝ)⁻¹ : ℝ) ?_
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun R : E ↦ fun _ : Fin k ↦ R - R₀) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const
  have hM : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k H R₀) :=
    ((iteratedFDeriv ℝ k H R₀).hasFTaylorSeriesUpTo_iteratedFDeriv.of_le
      (le_top : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ⊤)).contDiff
  exact hM.comp hsub

/-- **Derivative matching of `taylorHamiltonian`**: for every `k ≤ m`, the `k`-th iterated
Fréchet derivative of `taylorHamiltonian H R₀ m` at `R₀` equals `iteratedFDeriv ℝ k H R₀`. -/
theorem iteratedFDeriv_taylorHamiltonian_eq {H : E → ℋ →L[ℂ] ℋ} {R₀ : E} {m k : ℕ}
    (hH : ContDiffAt ℝ m H R₀) (hk : k ≤ m) :
    iteratedFDeriv ℝ k (taylorHamiltonian H R₀ m) R₀ = iteratedFDeriv ℝ k H R₀ := by
  have hTm : ContDiffAt ℝ k (taylorHamiltonian H R₀ m) R₀ :=
    (contDiff_taylorHamiltonian H R₀ m).contDiffAt.of_le (by exact_mod_cast le_top)
  have hHk : ContDiffAt ℝ k H R₀ := hH.of_le (by exact_mod_cast hk)
  refine sub_eq_zero.mp ?_
  refine symmetric_multilinear_eq_zero_of_diag_eq_zero _
    (fun σ v ↦ by
      simp only [sub_apply,
        iteratedFDeriv_perm_at hTm σ v, iteratedFDeriv_perm_at hHk σ v])
    (fun v ↦ ?_)
  simp only [sub_apply, sub_eq_zero]
  have hTm0 : ContDiffAt ℝ (k : ℕ) (taylorHamiltonian H R₀ m) (R₀ + (0 : ℝ) • v) := by
    simpa using hTm
  have hHk0 : ContDiffAt ℝ (k : ℕ) H (R₀ + (0 : ℝ) • v) := by
    simpa using hHk
  have hdiagT : iteratedDeriv k (fun s : ℝ ↦ taylorHamiltonian H R₀ m (R₀ + s • v)) 0 =
      iteratedFDeriv ℝ k (taylorHamiltonian H R₀ m) R₀ (fun _ ↦ v) := by
    simpa using hTm0.iteratedDeriv_comp_add_smul (y := v) (t := 0)
  have hdiagH : iteratedDeriv k (fun s : ℝ ↦ H (R₀ + s • v)) 0 =
      iteratedFDeriv ℝ k H R₀ (fun _ ↦ v) := by
    simpa using hHk0.iteratedDeriv_comp_add_smul (y := v) (t := 0)
  rw [← hdiagT, ← hdiagH]
  have hline_T : (fun s : ℝ ↦ taylorHamiltonian H R₀ m (R₀ + s • v)) =
      fun s : ℝ ↦ ∑ r ∈ Finset.range (m + 1),
        ((r.factorial : ℝ)⁻¹ * s ^ r) • iteratedFDeriv ℝ r H R₀ (fun _ ↦ v) := by
    funext s
    rw [taylorHamiltonian_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [add_sub_cancel_left]
    rw [ContinuousMultilinearMap.map_smul_univ (iteratedFDeriv ℝ r H R₀) (fun _ ↦ s) (fun _ ↦ v),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  rw [hline_T]
  have hsum_deriv :
      iteratedDeriv k (fun s : ℝ ↦ ∑ r ∈ Finset.range (m + 1),
        ((r.factorial : ℝ)⁻¹ * s ^ r) • iteratedFDeriv ℝ r H R₀ (fun _ ↦ v)) 0 =
      ∑ r ∈ Finset.range (m + 1),
        iteratedDeriv k (fun s : ℝ ↦
          ((r.factorial : ℝ)⁻¹ * s ^ r) • iteratedFDeriv ℝ r H R₀ (fun _ ↦ v)) 0 := by
    have hcd : ∀ r ∈ Finset.range (m + 1),
        ContDiffAt ℝ k (fun s : ℝ ↦
          ((r.factorial : ℝ)⁻¹ * s ^ r) • iteratedFDeriv ℝ r H R₀ (fun _ ↦ v)) 0 := fun r _ ↦
      ((contDiff_const.mul (contDiff_id.pow r)).smul contDiff_const).contDiffAt
    have hcl : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℋ →L[ℂ] ℋ),
        (∀ r ∈ s, ContDiffAt ℝ k (g r) 0) →
        iteratedDeriv k (fun t ↦ ∑ r ∈ s, g r t) 0 = ∑ r ∈ s, iteratedDeriv k (g r) 0 := by
      intro s g hg
      have h1 := iteratedFDerivAlong_finset_sum_at s g (x := (0 : ℝ))
        (List.ofFn fun _ : Fin k ↦ (1 : ℝ)) (by simpa using hg)
      have h2 : ∀ f : ℝ → ℋ →L[ℂ] ℋ, ContDiffAt ℝ k f 0 →
          TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun _ : Fin k ↦ (1 : ℝ)) f 0 =
            iteratedDeriv k f 0 := by
        intro f hf
        rw [iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at hf, iteratedDeriv_eq_iteratedFDeriv]
      rw [h2 _ (ContDiffAt.sum hg)] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun r hr ↦ h2 (g r) (hg r hr)
    exact hcl _ _ hcd
  have hsmul_deriv : ∀ (f : ℝ → ℝ) (A : ℋ →L[ℂ] ℋ), ContDiffAt ℝ k f 0 →
      iteratedDeriv k (fun s ↦ f s • A) 0 = iteratedDeriv k f 0 • A := by
    intro f A hf
    let L : ℝ →L[ℝ] (ℋ →L[ℂ] ℋ) := (ContinuousLinearMap.id ℝ ℝ).smulRight A
    have hL := iteratedFDerivAlong_clm_comp_left L (List.ofFn fun _ : Fin k ↦ (1 : ℝ))
      (by simpa using hf)
    have h1 : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun _ : Fin k ↦ (1 : ℝ))
        (fun s ↦ L (f s)) 0 = iteratedDeriv k (fun s ↦ f s • A) 0 := by
      have hcd : ContDiffAt ℝ k (fun s ↦ f s • A) 0 := hf.smul contDiffAt_const
      change TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun _ : Fin k ↦ (1 : ℝ))
        (fun s ↦ f s • A) 0 = _
      rw [iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at hcd, iteratedDeriv_eq_iteratedFDeriv]
    have h2 : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun _ : Fin k ↦ (1 : ℝ)) f 0 =
        iteratedDeriv k f 0 := by
      rw [iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at hf, iteratedDeriv_eq_iteratedFDeriv]
    rw [h1, h2] at hL
    simpa [L] using hL
  have hpow_zero : ∀ j r : ℕ,
      iteratedDeriv j (fun s : ℝ ↦ s ^ r) 0 = if j = r then (j.factorial : ℝ) else 0 := by
    intro j
    induction j with
    | zero =>
      intro r
      cases r <;> simp
    | succ j ih =>
      intro r
      rw [iteratedDeriv_succ']
      cases r with
      | zero =>
        have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by funext s; simp
        simp [hd]
      | succ r =>
        have hd : deriv (fun s : ℝ ↦ s ^ (r + 1)) = fun s : ℝ ↦ ((r + 1 : ℕ) : ℝ) * s ^ r := by
          funext s
          simp
        rw [hd, iteratedDeriv_const_mul_field, ih r]
        split_ifs with h1 h2
        · subst h1; simp [Nat.factorial_succ]
        · omega
        · omega
        · simp
  rw [hsum_deriv, Finset.sum_eq_single k]
  · have hfk : ContDiffAt ℝ k (fun s : ℝ ↦ (k.factorial : ℝ)⁻¹ * s ^ k) 0 :=
      (contDiffAt_const.mul (contDiffAt_id.pow k))
    rw [hsmul_deriv (fun s : ℝ ↦ (k.factorial : ℝ)⁻¹ * s ^ k) _ hfk,
      iteratedDeriv_const_mul_field, hpow_zero k k]
    simp only [↓reduceIte]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [inv_mul_cancel₀ hk0, one_smul, hdiagH]
  · intro r _ hrk
    have hfr : ContDiffAt ℝ k (fun s : ℝ ↦ (r.factorial : ℝ)⁻¹ * s ^ r) 0 :=
      (contDiffAt_const.mul (contDiffAt_id.pow r))
    rw [hsmul_deriv (fun s : ℝ ↦ (r.factorial : ℝ)⁻¹ * s ^ r) _ hfr,
      iteratedDeriv_const_mul_field, hpow_zero k r]
    simp only [hrk.symm, ↓reduceIte, mul_zero, zero_smul]
  · intro hk_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_not

/-- Directional-derivative version of `iteratedFDeriv_taylorHamiltonian_eq`. -/
theorem iteratedFDerivAlong_taylorHamiltonian_eq {H : E → ℋ →L[ℂ] ℋ} {R₀ : E} {m : ℕ}
    (hH : ContDiffAt ℝ m H R₀) (vs : List E) (hvs : vs.length ≤ m) :
    TauCeti.iteratedFDerivAlong ℝ vs (taylorHamiltonian H R₀ m) R₀ =
      TauCeti.iteratedFDerivAlong ℝ vs H R₀ := by
  have hlist : vs = List.ofFn vs.get := (List.ofFn_get vs).symm
  rw [hlist,
    iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at
      ((contDiff_taylorHamiltonian H R₀ m).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hH.of_le (by exact_mod_cast hvs)),
    iteratedFDeriv_taylorHamiltonian_eq hH hvs]

/-- Any iterated Fréchet derivative of a self-adjoint-valued `C^k` map is self-adjoint-valued. -/
theorem isSelfAdjoint_iteratedFDeriv [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {R₀ : E} {k : ℕ}
    (hH : ContDiffAt ℝ k H R₀) (hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R)) (m : Fin k → E) :
    IsSelfAdjoint (iteratedFDeriv ℝ k H R₀ m) := by
  let adjL : (ℋ →L[ℂ] ℋ) →L[ℝ] (ℋ →L[ℂ] ℋ) :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ ContinuousLinearMap.adjoint A
        map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun r A ↦ by
          change ContinuousLinearMap.adjoint (r • A) = r • ContinuousLinearMap.adjoint A
          rw [← Complex.coe_smul r A, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul] }
      1 (fun A ↦ by
        rw [one_mul]
        exact (ContinuousLinearMap.adjoint.norm_map A).le)
  have hcomp : (adjL ∘ H) =ᶠ[𝓝 R₀] H := by
    filter_upwards [hsa] with R hR
    exact (ContinuousLinearMap.isSelfAdjoint_iff').mp hR
  have hderiv := congrArg (fun M ↦ M m) ((hcomp.iteratedFDeriv ℝ k).eq_of_nhds)
  rw [adjL.iteratedFDeriv_comp_left hH le_rfl] at hderiv
  exact (ContinuousLinearMap.isSelfAdjoint_iff').mpr hderiv

/-- Any iterated directional derivative of a self-adjoint-valued `C^k` map is self-adjoint. -/
theorem isSelfAdjoint_iteratedFDerivAlong [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {R₀ : E}
    (vs : List E) (hH : ContDiffAt ℝ (vs.length : ℕ) H R₀)
    (hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R)) :
    IsSelfAdjoint (TauCeti.iteratedFDerivAlong ℝ vs H R₀) := by
  have hlist : vs = List.ofFn vs.get := (List.ofFn_get vs).symm
  rw [hlist, iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at hH]
  exact isSelfAdjoint_iteratedFDeriv hH hsa vs.get

/-- The `m`-th order Taylor approximation `taylorHamiltonian H R₀ m R` is self-adjoint for every
`R` whenever `H` is `C^m` and self-adjoint near `R₀`. -/
theorem isSelfAdjoint_taylorHamiltonian [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {R₀ : E} {m : ℕ}
    (hH : ContDiffAt ℝ m H R₀) (hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R)) (R : E) :
    IsSelfAdjoint (taylorHamiltonian H R₀ m R) := by
  rw [taylorHamiltonian_eq_sum]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℋ →L[ℂ] ℋ),
      (∀ k ∈ s, IsSelfAdjoint (f k)) → IsSelfAdjoint (∑ k ∈ s, f k) := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  refine hsum _ _ fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsa_k : IsSelfAdjoint (iteratedFDeriv ℝ k H R₀ (fun _ ↦ R - R₀)) :=
    isSelfAdjoint_iteratedFDeriv (hH.of_le (by exact_mod_cast hk_le)) hsa _
  refine (ContinuousLinearMap.isSelfAdjoint_iff').mpr ?_
  rw [← Complex.coe_smul ((k.factorial : ℝ)⁻¹ : ℝ) ((iteratedFDeriv ℝ k H R₀) (fun _ ↦ R - R₀)),
    map_smulₛₗ, Complex.conj_ofReal, (ContinuousLinearMap.isSelfAdjoint_iff').mp hsa_k]

/-- **Coordinate expansion of the Taylor Hamiltonian (Section II.A, Eq. 10 / `eqn:taylor`,
`main.tex:234-238`)**: on `EuclideanSpace ℝ (Fin N)`, `taylorHamiltonian H R₀ n R` equals
`∑_{k=0}^n (1/k!) ∑_{j_1,…,j_k} (∏_a (R_{j_a} - R_{0,j_a})) • ∂^k H(R₀) / (∂R_{j_1} ⋯ ∂R_{j_k})`. -/
theorem taylorHamiltonian_eq_coord_sum {N n : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → ℋ →L[ℂ] ℋ} {R₀ : EuclideanSpace ℝ (Fin N)}
    (hH : ContDiffAt ℝ n H R₀) (R : EuclideanSpace ℝ (Fin N)) :
    taylorHamiltonian H R₀ n R =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ : ℝ) •
        ∑ j : Fin k → Fin N,
          (∏ a : Fin k, (R (j a) - R₀ (j a))) • coordPartialDeriv H j R₀ := by
  rw [taylorHamiltonian_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hvec : R - R₀ = ∑ i : Fin N, (R i - R₀ i) • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, PiLp.sub_apply, Pi.single_apply]
  have hexp :
      iteratedFDeriv ℝ k H R₀ (fun _ ↦ R - R₀) =
        ∑ j : Fin k → Fin N,
          iteratedFDeriv ℝ k H R₀ (fun a ↦ (R (j a) - R₀ (j a)) •
            EuclideanSpace.single (j a) (1 : ℝ)) := by
    conv_lhs =>
      arg 2
      ext _
      rw [hvec]
    simpa [Fintype.piFinset_univ] using
      (iteratedFDeriv ℝ k H R₀).map_sum_finset
        (fun _ i ↦ (R i - R₀ i) • EuclideanSpace.single i (1 : ℝ))
        (fun _ : Fin k ↦ (Finset.univ : Finset (Fin N)))
  rw [hexp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  congr 1
  rw [coordPartialDeriv_eq_iteratedFDerivAlong]
  exact (iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hH.of_le (by exact_mod_cast hk_le)) _).symm

end TaylorHamiltonianProperties

end Papers.arxiv_2207_11274
