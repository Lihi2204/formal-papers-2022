module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.Preliminaries

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Off-Diagonal Simplices, Factorial Multiple Integrals, and Wiener–Itô Integrals

Formalizes the multiple-integral definitions and pathwise algebraic identities of Section 2.2.2 and
Section 3 of Hillairet and Réveillac, *On the chaotic expansion for counting processes*
(`arXiv:2209.01972`):

- Off-diagonal domains $\Delta_j$ (`offDiag`) and $\Delta_j^{T,M}$ (`offDiagTM`).
- Pathwise factorial multiple integrals `factorialIntTM` and `factorialInt` over distinct tuples of
  Poisson configuration atoms, together with permutation invariance, linearity, measurability, and
  first-order add-one difference formulas (`diffOne_factorialIntTM`,
  `diffOne_factorialIntTM_tensorPow`).
- Bounded product Lebesgue measures `rectMeasureTM`, coordinate interleaving `mergeTuple`, pathwise
  multiple Wiener–Itô integrals `wienerItoIntTM` and `wienerItoInt`, and the binomial expansion
  `wienerItoIntTM_tensorPow` on symmetric tensor powers.

## Main declarations

- `Papers.«arxiv-2209.01972».offDiag`, `Papers.«arxiv-2209.01972».offDiagTM`.
- `Papers.«arxiv-2209.01972».factorialIntTM`, `Papers.«arxiv-2209.01972».factorialInt`,
  `Papers.«arxiv-2209.01972».measurable_factorialIntTM`.
- `Papers.«arxiv-2209.01972».mergeTuple`, `Papers.«arxiv-2209.01972».rectMeasureTM`,
  `Papers.«arxiv-2209.01972».wienerItoIntTM`, `Papers.«arxiv-2209.01972».wienerItoInt`,
  `Papers.«arxiv-2209.01972».wienerItoIntTM_tensorPow`.
- `Papers.«arxiv-2209.01972».diffOne_factorialIntTM`,
  `Papers.«arxiv-2209.01972».diffOne_factorialIntTM_tensorPow`.

## Source correspondence

- `main.tex`:
  - `\label{notation:simplex}`, `\label{definition:truncatedstuff}`: `offDiag`, `offDiagTM`.
  - `\label{definition:interated}`, `\label{eq:In}`, `\label{eq:pseudo}`: `factorialIntTM`,
    `factorialInt`, `wienerItoIntTM`, `wienerItoInt`, `wienerItoIntTM_tensorPow`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2209_01972

/-! ### 1. Off-Diagonal Simplices and Factorial Multiple Integrals -/

/-- Off-diagonal domain
$\Delta_j := \{(x_1,\dots,x_j) \in \mathbb{X}^j : x_i \neq x_k \;\forall i \neq k\}$. -/
def offDiag (j : ℕ) : Set (Fin j → SpaceX) := distinctTuples j Set.univ

/-- Definitional unfolding of `offDiag`. -/
lemma offDiag_def (j : ℕ) : offDiag j = distinctTuples j Set.univ := (rfl)

/-- Bounded off-diagonal domain
$\Delta_j^{T,M} := \{(x_1,\dots,x_j) \in ([0,T]\times[0,M])^j : x_i \neq x_k\}$. -/
def offDiagTM (T M : ℝ≥0) (j : ℕ) : Set (Fin j → SpaceX) := distinctTuples j (rectTM T M)

/-- Definitional unfolding of `offDiagTM`. -/
lemma offDiagTM_def (T M : ℝ≥0) (j : ℕ) :
    offDiagTM T M j = distinctTuples j (rectTM T M) := (rfl)

/-- Boundedness of the rectangle `rectTM T M` in `SpaceX`. -/
theorem isBounded_rectTM (T M : ℝ≥0) : Bornology.IsBounded (rectTM T M) :=
  rectTM_def T M ▸ (Metric.isBounded_Icc (0 : ℝ≥0) T).prod (Metric.isBounded_Icc (0 : ℝ≥0) M)

/-- Finiteness of `distinctTuples j (ω.pts ∩ rectTM T M)` for every `ω : ConfigX`. -/
theorem finite_distinctTuples_rectTM (T M : ℝ≥0) (j : ℕ) (ω : ConfigX) :
    (distinctTuples j (ω.pts ∩ rectTM T M)).Finite :=
  finite_distinctTuples j (ω.finite_inter (isBounded_rectTM T M))

/-- Pathwise $j$-fold factorial integral
$\int_{\Delta_j^{T,M}} g(x_1,\dots,x_j) N(dx_1)\cdots N(dx_j)$
against the Poisson counting measure $N$ on $[0, T] \times [0, M]$. -/
def factorialIntTM (T M : ℝ≥0) (j : ℕ) (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) : ℝ :=
  ∑' x : distinctTuples j (ω.pts ∩ rectTM T M), g x.1

/-- Definitional unfolding of `factorialIntTM`. -/
lemma factorialIntTM_def (T M : ℝ≥0) (j : ℕ) (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    factorialIntTM T M j g ω = ∑' x : distinctTuples j (ω.pts ∩ rectTM T M), g x.1 := (rfl)

/-- Pathwise $j$-fold factorial integral
$\int_{\Delta_j} g(x_1,\dots,x_j) N(dx_1)\cdots N(dx_j)$ over all of $\mathbb{X}^j$. -/
def factorialInt (j : ℕ) (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) : ℝ :=
  ∑' x : distinctTuples j ω.pts, g x.1

/-- Definitional unfolding of `factorialInt`. -/
lemma factorialInt_def (j : ℕ) (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    factorialInt j g ω = ∑' x : distinctTuples j ω.pts, g x.1 := (rfl)

/-- For $j = 0$, `factorialIntTM T M 0 g ω = g Fin.elim0`. -/
@[simp, grind =] theorem factorialIntTM_zero (T M : ℝ≥0) (g : (Fin 0 → SpaceX) → ℝ)
    (ω : ConfigX) : factorialIntTM T M 0 g ω = g Fin.elim0 := by
  rw [factorialIntTM_def, tsum_eq_single ⟨Fin.elim0, by simp [distinctTuples_zero]⟩]
  intro _ hu; exact False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))

/-- When `ω` has no points in `rectTM T M`, `factorialIntTM T M j g ω = 0` for all `j ≥ 1`. -/
theorem factorialIntTM_eq_zero_of_disjoint {T M : ℝ≥0} {j : ℕ} (hj : 1 ≤ j)
    (g : (Fin j → SpaceX) → ℝ) {ω : ConfigX} (hdisj : ω.pts ∩ rectTM T M = ∅) :
    factorialIntTM T M j g ω = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
  rw [factorialIntTM_def, hdisj, distinctTuples_succ_empty]; simp

private def permDistinctTuples {j : ℕ} (S : Set SpaceX) (σ : Equiv.Perm (Fin j)) :
    distinctTuples j S ≃ distinctTuples j S where
  toFun x := ⟨x.1 ∘ σ, mem_distinctTuples_iff.mpr
    ⟨(mem_distinctTuples_iff.mp x.2).1.comp σ.injective,
      fun _ ⟨i, h⟩ ↦ h ▸ (mem_distinctTuples_iff.mp x.2).2 ⟨σ i, rfl⟩⟩⟩
  invFun x := ⟨x.1 ∘ σ.symm, mem_distinctTuples_iff.mpr
    ⟨(mem_distinctTuples_iff.mp x.2).1.comp σ.symm.injective,
      fun _ ⟨i, h⟩ ↦ h ▸ (mem_distinctTuples_iff.mp x.2).2 ⟨σ.symm i, rfl⟩⟩⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)

/-- `factorialIntTM` is invariant under permuting the arguments of `g`. -/
theorem factorialIntTM_comp_equiv (T M : ℝ≥0) {j : ℕ} (σ : Equiv.Perm (Fin j))
    (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    factorialIntTM T M j (fun x ↦ g (x ∘ σ)) ω = factorialIntTM T M j g ω :=
  (permDistinctTuples (ω.pts ∩ rectTM T M) σ).tsum_eq (fun x ↦ g x.1)

/-- `factorialInt` is invariant under permuting the arguments of `g`. -/
theorem factorialInt_comp_equiv {j : ℕ} (σ : Equiv.Perm (Fin j))
    (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    factorialInt j (fun x ↦ g (x ∘ σ)) ω = factorialInt j g ω :=
  (permDistinctTuples ω.pts σ).tsum_eq (fun x ↦ g x.1)

/-- `factorialIntTM` depends only on `ω.window (rectTM T M)`. -/
theorem factorialIntTM_window (T M : ℝ≥0) (j : ℕ) (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    factorialIntTM T M j g (ω.window (rectTM T M)) = factorialIntTM T M j g ω := by
  have hpts : (ω.window (rectTM T M)).pts ∩ rectTM T M = ω.pts ∩ rectTM T M := by
    rw [PointConfig.pts_window, Set.inter_assoc, Set.inter_self]
  rw [factorialIntTM_def, factorialIntTM_def, hpts]

/-- `factorialIntTM` is additive in `g`. -/
theorem factorialIntTM_add (T M : ℝ≥0) (j : ℕ) (f g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    factorialIntTM T M j (fun x ↦ f x + g x) ω =
      factorialIntTM T M j f ω + factorialIntTM T M j g ω := by
  classical
  have := (finite_distinctTuples_rectTM T M j ω).to_subtype
  have := Fintype.ofFinite (distinctTuples j (ω.pts ∩ rectTM T M))
  rw [factorialIntTM_def, factorialIntTM_def, factorialIntTM_def,
    Summable.tsum_add (HasSum.summable (hasSum_fintype _)) (HasSum.summable (hasSum_fintype _))]

/-- `factorialIntTM` is homogeneous in `g`. -/
theorem factorialIntTM_const_mul (T M : ℝ≥0) (j : ℕ) (c : ℝ) (g : (Fin j → SpaceX) → ℝ)
    (ω : ConfigX) :
    factorialIntTM T M j (fun x ↦ c * g x) ω = c * factorialIntTM T M j g ω := by
  rw [factorialIntTM_def, factorialIntTM_def, tsum_mul_left]

/-- `factorialIntTM` respects subtraction in `g`. -/
theorem factorialIntTM_sub (T M : ℝ≥0) (j : ℕ) (f g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    factorialIntTM T M j (fun x ↦ f x - g x) ω =
      factorialIntTM T M j f ω - factorialIntTM T M j g ω := by
  rw [show (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x from funext fun _ ↦ by ring,
    factorialIntTM_add, factorialIntTM_const_mul]; ring

private lemma measurable_init_fst_pair {α : Type*} [MeasurableSpace α] (k : ℕ) :
    Measurable fun p : (Fin (k + 1) → SpaceX) × α ↦ Fin.init p.1 :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst

private lemma measurable_snoc_fn {α : Type*} [MeasurableSpace α] {m : ℕ}
    {u : α → Fin m → SpaceX} {v : α → SpaceX} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ SpaceX) (u a) (v a) := by
  refine Measurable.of_eval fun j ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · convert (measurable_pi_apply i).comp hu using 1; funext a; simp
  · convert hv using 1; funext a; simp

private lemma measurable_tsum_distinctTuples_window (T M : ℝ≥0) (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → SpaceX) × (Fin m → SpaceX) × ConfigX → ℝ≥0∞}, Measurable F →
      Measurable fun p : ((Fin k → SpaceX) × ConfigX) × ConfigX ↦
        ∑' x : distinctTuples m (p.2.pts ∩ rectTM T M), F (p.1.1, x.1, p.1.2) := by
  induction m with
  | zero =>
    intro k F hF
    have hcomp : Measurable fun p : ((Fin k → SpaceX) × ConfigX) × ConfigX ↦
        F (p.1.1, (Fin.elim0 : Fin 0 → SpaceX), p.1.2) :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
    have heq : (fun p : ((Fin k → SpaceX) × ConfigX) × ConfigX ↦
        ∑' x : distinctTuples 0 (p.2.pts ∩ rectTM T M), F (p.1.1, x.1, p.1.2)) =
        fun p ↦ F (p.1.1, Fin.elim0, p.1.2) := by
      funext ⟨⟨_, _⟩, _⟩
      rw [tsum_eq_single ⟨Fin.elim0, by simp [distinctTuples_zero]⟩
        fun _ h ↦ False.elim (h (Subtype.ext (funext fun i ↦ Fin.elim0 i)))]
    exact heq ▸ hcomp
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → SpaceX) × (Fin m → SpaceX) × ConfigX → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, Fin.snoc q.2.1 (q.1 (Fin.last k)), q.2.2)
    have hF' : Measurable F' := hF.comp ((measurable_init_fst_pair k).prodMk
      ((measurable_snoc_fn (measurable_fst.comp measurable_snd)
        ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))
    let mapG : (((Fin k → SpaceX) × ConfigX) × ConfigX) × SpaceX →
        ((Fin (k + 1) → SpaceX) × ConfigX) × ConfigX :=
      fun q ↦ ((Fin.snoc q.1.1.1 q.2, q.1.1.2), q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      ((measurable_snoc_fn (measurable_fst.comp (measurable_fst.comp measurable_fst))
        measurable_snd).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hg_meas : Measurable fun q : (((Fin k → SpaceX) × ConfigX) × ConfigX) × SpaceX ↦
        ∑' x : distinctTuples m ((q.1.2.erasePt q.2).pts ∩ rectTM T M),
          F (q.1.1.1, Fin.snoc x.1 q.2, q.1.1.2) :=
      (funext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ tsum_congr fun x ↦ by
        dsimp only [F', mapG, Function.comp_apply]; rw [Fin.init_snoc, Fin.snoc_last] :
        (fun q : (((Fin k → SpaceX) × ConfigX) × ConfigX) × SpaceX ↦
          ∑' x : distinctTuples m ((q.1.2.erasePt q.2).pts ∩ rectTM T M),
            F (q.1.1.1, Fin.snoc x.1 q.2, q.1.1.2)) =
          (fun p ↦ ∑' x : distinctTuples m (p.2.pts ∩ rectTM T M), F' (p.1.1, x.1, p.1.2)) ∘
            mapG) ▸ (ih hF').comp hmapG
    have hwin := (measurable_tsum_window_prod (X := ((Fin k → SpaceX) × ConfigX) × ConfigX)
      (hDb := isBounded_rectTM T M) (hDm := measurableSet_rectTM T M) hg_meas).comp
      (measurable_id.prodMk measurable_snd)
    have heq : (fun p : ((Fin k → SpaceX) × ConfigX) × ConfigX ↦
        ∑' x : distinctTuples (m + 1) (p.2.pts ∩ rectTM T M), F (p.1.1, x.1, p.1.2)) =
        fun p ↦ ∑' y : (p.2.pts ∩ rectTM T M : Set SpaceX),
          ∑' x : distinctTuples m ((p.2.erasePt y.1).pts ∩ rectTM T M),
            F (p.1.1, Fin.snoc x.1 y.1, p.1.2) := funext fun ⟨⟨a, ω₀⟩, η⟩ ↦ by
      let ηR : ConfigX := η.window (rectTM T M)
      let e1 : distinctTuples (m + 1) (η.pts ∩ rectTM T M) ≃ distinctTuples (m + 1) ηR.pts :=
        Equiv.subtypeEquivRight fun _ ↦ by
          simp only [mem_distinctTuples_iff, ηR, PointConfig.pts_window]
      have heq1 : (∑' w : distinctTuples (m + 1) (η.pts ∩ rectTM T M), F (a, w.1, ω₀)) =
          ∑' w : distinctTuples (m + 1) ηR.pts, F (a, w.1, ω₀) :=
        e1.tsum_eq (fun w ↦ F (a, w.1, ω₀))
      let e2 : (ηR.pts : Set SpaceX) ≃ (η.pts ∩ rectTM T M : Set SpaceX) :=
        Equiv.subtypeEquivRight fun _ ↦ by simp only [ηR, PointConfig.pts_window]
      rw [heq1, tsum_distinctTuples_succ_eq ηR (fun w _ ↦ F (a, w, ω₀))]
      refine (e2.symm.tsum_eq fun y : (ηR.pts : Set SpaceX) ↦
        ∑' x : distinctTuples m (ηR.erasePt y.1).pts, F (a, Fin.snoc x.1 y.1, ω₀)).symm.trans
        (tsum_congr fun y ↦ ?_)
      let e3 : distinctTuples m (ηR.erasePt (e2.symm y).1).pts ≃
          distinctTuples m ((η.erasePt y.1).pts ∩ rectTM T M) := Equiv.subtypeEquivRight fun w ↦ by
        have hpts : (ηR.erasePt (e2.symm y).1).pts = (η.erasePt y.1).pts ∩ rectTM T M := by
          ext z; simp [ηR, e2, PointConfig.pts_window]; tauto
        simp only [mem_distinctTuples_iff, hpts]
      exact e3.tsum_eq (fun w ↦ F (a, Fin.snoc w.1 y.1, ω₀))
    exact heq ▸ hwin

/-- Measurability of `ℝ≥0∞`-valued configuration-dependent sums over
`distinctTuples m (ω.pts ∩ rectTM T M)`. -/
theorem measurable_factorialIntTM_enn (T M : ℝ≥0) (m : ℕ)
    {F : (Fin m → SpaceX) × ConfigX → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω : ConfigX ↦ ∑' x : distinctTuples m (ω.pts ∩ rectTM T M), F (x.1, ω) :=
  (measurable_tsum_distinctTuples_window T M m (hF.comp measurable_snd)).comp
    ((measurable_const (a := (Fin.elim0 : Fin 0 → SpaceX))).prodMk measurable_id |>.prodMk
      measurable_id)

/-- Measurability of `ω ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω` for jointly measurable `G`. -/
theorem measurable_factorialIntTM_param (T M : ℝ≥0) (m : ℕ)
    {G : (Fin m → SpaceX) × ConfigX → ℝ} (hG : Measurable G) :
    Measurable fun ω : ConfigX ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω := by
  have hpart {Φ : (Fin m → SpaceX) × ConfigX → ℝ} (hΦ : Measurable Φ) (hΦ0 : ∀ p, 0 ≤ Φ p) :
      Measurable fun ω ↦ factorialIntTM T M m (fun x ↦ Φ (x, ω)) ω :=
    (funext fun ω ↦ by
      classical
      have := (finite_distinctTuples_rectTM T M m ω).to_subtype
      have := Fintype.ofFinite (distinctTuples m (ω.pts ∩ rectTM T M))
      rw [factorialIntTM_def, tsum_fintype, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl fun x _ ↦ (ENNReal.toReal_ofReal (hΦ0 (x.1, ω))).symm :
      (fun ω ↦ factorialIntTM T M m (fun x ↦ Φ (x, ω)) ω) = fun ω ↦
        (∑' x : distinctTuples m (ω.pts ∩ rectTM T M), ENNReal.ofReal (Φ (x.1, ω))).toReal) ▸
      ENNReal.measurable_toReal.comp
        (measurable_factorialIntTM_enn T M m (ENNReal.measurable_ofReal.comp hΦ))
  have heq : (fun ω ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω) = fun ω ↦
      factorialIntTM T M m (fun x ↦ max (G (x, ω)) 0) ω -
        factorialIntTM T M m (fun x ↦ max (-G (x, ω)) 0) ω := by
    funext ω; rw [← factorialIntTM_sub]; congr 1; funext x
    linarith [max_zero_sub_max_neg_zero_eq_self (G (x, ω))]
  rw [heq]; exact (hpart (hG.max measurable_const) (fun _ ↦ le_max_right _ _)).sub
    (hpart (hG.neg.max measurable_const) (fun _ ↦ le_max_right _ _))

/-- Measurability of `ω ↦ factorialIntTM T M j g ω` for measurable `g`. -/
@[fun_prop] theorem measurable_factorialIntTM (T M : ℝ≥0) (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg : Measurable g) : Measurable (factorialIntTM T M j g) :=
  measurable_factorialIntTM_param T M j (hg.comp measurable_fst)

/-! ### 2. Multiple Wiener–Itô Stochastic Integrals on Bounded Rectangles and $\mathbb{X}$ -/

private def memJ {j : ℕ} (J : Finset (Fin j)) (i : Fin j) : Prop := i ∈ J

private instance instDecidablePredMemJ {j : ℕ} (J : Finset (Fin j)) :
    DecidablePred (memJ J) := fun i ↦ Finset.decidableMem i J

private lemma card_compl_fin {j : ℕ} (J : Finset (Fin j)) : Jᶜ.card = j - J.card := by
  rw [Finset.card_compl, Fintype.card_fin]

private lemma mem_range_card_succ {j : ℕ} (J : Finset (Fin j)) :
    J.card ∈ Finset.range (j + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ J) (by simp)))

private def mergeLeftEquiv {j : ℕ} (J : Finset (Fin j)) :
    Fin J.card ≃ {i : Fin j // memJ J i} where
  toFun a := ⟨(J.orderIsoOfFin rfl a).1, (J.orderIsoOfFin rfl a).2⟩
  invFun i := (J.orderIsoOfFin rfl).symm ⟨i.1, i.2⟩
  left_inv a := (J.orderIsoOfFin rfl).symm_apply_apply a
  right_inv i := by ext; simp

private def mergeRightEquiv {j : ℕ} (J : Finset (Fin j)) :
    Fin (j - J.card) ≃ {i : Fin j // ¬ memJ J i} where
  toFun b := ⟨(Jᶜ.orderIsoOfFin (card_compl_fin J) b).1,
    Finset.mem_compl.mp (Jᶜ.orderIsoOfFin (card_compl_fin J) b).2⟩
  invFun i := (Jᶜ.orderIsoOfFin (card_compl_fin J)).symm ⟨i.1, Finset.mem_compl.mpr i.2⟩
  left_inv b := (Jᶜ.orderIsoOfFin (card_compl_fin J)).symm_apply_apply b
  right_inv i := by ext; simp

/-- Equivalence splitting `Fin j` into `Fin J.card ⊕ Fin (j - J.card)` along `J`. -/
def mergeEquiv {j : ℕ} (J : Finset (Fin j)) :
    Fin J.card ⊕ Fin (j - J.card) ≃ Fin j :=
  ((mergeLeftEquiv J).sumCongr (mergeRightEquiv J)).trans (Equiv.sumCompl (memJ J))

/-- Interleaving map combining a `J.card`-tuple on `J : Finset (Fin j)` and a `(j - J.card)`-tuple
on `Jᶜ` into a `Fin j`-tuple. -/
def mergeTuple {j : ℕ} (J : Finset (Fin j)) (x : Fin J.card → SpaceX)
    (y : Fin (j - J.card) → SpaceX) : Fin j → SpaceX := fun i ↦
  if hi : i ∈ J then x ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  else y ((Jᶜ.orderIsoOfFin (card_compl_fin J)).symm ⟨i, Finset.mem_compl.mpr hi⟩)

/-- `mergeTuple J x y` factors as `Sum.elim x y ∘ (mergeEquiv J).symm`. -/
theorem mergeTuple_eq_elim {j : ℕ} (J : Finset (Fin j)) (x : Fin J.card → SpaceX)
    (y : Fin (j - J.card) → SpaceX) :
    mergeTuple J x y = Sum.elim x y ∘ (mergeEquiv J).symm := by
  funext i; by_cases hi : i ∈ J
  · have h : memJ J i := hi; simp [mergeTuple, mergeEquiv, Equiv.sumCompl, mergeLeftEquiv, h, hi]
  · have h : ¬ memJ J i := hi
    simp [mergeTuple, mergeEquiv, Equiv.sumCompl, mergeRightEquiv, h, hi]

/-- `lebesgueX` restricted to `rectTM T M` is a finite measure. -/
instance instIsFiniteMeasureRectRestrict (T M : ℝ≥0) :
    IsFiniteMeasure (lebesgueX.restrict (rectTM T M)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, lebesgueX_rectTM]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top

/-- Product Lebesgue measure on `(Fin m → SpaceX)` restricted to `(rectTM T M)^m`. -/
def rectMeasureTM (T M : ℝ≥0) (m : ℕ) : Measure (Fin m → SpaceX) :=
  Measure.pi fun _ : Fin m ↦ lebesgueX.restrict (rectTM T M)

/-- Definitional unfolding of `rectMeasureTM`. -/
lemma rectMeasureTM_def (T M : ℝ≥0) (m : ℕ) :
    rectMeasureTM T M m = Measure.pi fun _ : Fin m ↦ lebesgueX.restrict (rectTM T M) := (rfl)

/-- `rectMeasureTM T M m` is a finite measure. -/
instance instIsFiniteMeasureRectMeasureTM (T M : ℝ≥0) (m : ℕ) :
    IsFiniteMeasure (rectMeasureTM T M m) := by
  rw [rectMeasureTM_def]; infer_instance

private lemma rectMeasureTM_zero (T M : ℝ≥0) : rectMeasureTM T M 0 = Measure.dirac Fin.elim0 := by
  simpa [rectMeasureTM_def, MeasurableEquiv.map_map_symm,
    Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm.measurable,
    Subsingleton.elim ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm ()) Fin.elim0]
    using congrArg (fun ν ↦ ν.map (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm)
      (measurePreserving_pi_empty (fun _ : Fin 0 ↦ lebesgueX.restrict (rectTM T M))).map_eq

/-- Measurable equivalence identifying `(Fin J.card → SpaceX) × (Fin (j - J.card) → SpaceX)`
with `Fin j → SpaceX` via `mergeTuple J`. -/
def mergeMeasurableEquiv {j : ℕ} (J : Finset (Fin j)) :
    (Fin J.card → SpaceX) × (Fin (j - J.card) → SpaceX) ≃ᵐ (Fin j → SpaceX) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : {i : Fin j // memJ J i} ↦ SpaceX)
      (mergeLeftEquiv J)).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin j // ¬ memJ J i} ↦ SpaceX)
      (mergeRightEquiv J))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin j ↦ SpaceX) (memJ J)).symm

/-- Evaluation of `mergeMeasurableEquiv J` equals `mergeTuple J`. -/
@[simp, grind =] theorem mergeMeasurableEquiv_apply {j : ℕ} (J : Finset (Fin j))
    (q : (Fin J.card → SpaceX) × (Fin (j - J.card) → SpaceX)) :
    mergeMeasurableEquiv J q = mergeTuple J q.1 q.2 := by
  funext i
  change (Equiv.piEquivPiSubtypeProd (memJ J) (fun _ : Fin j ↦ SpaceX)).symm
    (Equiv.piCongrLeft (fun _ ↦ SpaceX) (mergeLeftEquiv J) q.1,
     Equiv.piCongrLeft (fun _ ↦ SpaceX) (mergeRightEquiv J) q.2) i = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  by_cases hi : i ∈ J
  · have h : memJ J i := hi
    simp [h, hi, Equiv.piCongrLeft_apply, eq_rec_constant, mergeTuple, mergeLeftEquiv]
  · have h : ¬ memJ J i := hi
    simp [h, hi, Equiv.piCongrLeft_apply, eq_rec_constant, mergeTuple, mergeRightEquiv]

/-- Joint measurability of `(x, y) ↦ mergeTuple J x y`. -/
@[fun_prop] theorem measurable_mergeTuple {j : ℕ} (J : Finset (Fin j)) :
    Measurable fun p : (Fin J.card → SpaceX) × (Fin (j - J.card) → SpaceX) ↦
      mergeTuple J p.1 p.2 :=
  (funext fun p ↦ (mergeMeasurableEquiv_apply J p).symm :
    (fun p ↦ mergeTuple J p.1 p.2) = mergeMeasurableEquiv J) ▸ (mergeMeasurableEquiv J).measurable

/-- `mergeMeasurableEquiv J` preserves the product measure `rectMeasureTM`. -/
theorem mergeTuple_measurePreserving (T M : ℝ≥0) {j : ℕ} (J : Finset (Fin j)) :
    MeasurePreserving (mergeMeasurableEquiv J)
      ((rectMeasureTM T M J.card).prod (rectMeasureTM T M (j - J.card)))
      (rectMeasureTM T M j) :=
  (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin j ↦ lebesgueX.restrict (rectTM T M)) (memJ J)).symm.comp
    ((measurePreserving_piCongrLeft (fun _ : {i : Fin j // memJ J i} ↦
        lebesgueX.restrict (rectTM T M)) (mergeLeftEquiv J)).prod
      (measurePreserving_piCongrLeft (fun _ : {i : Fin j // ¬ memJ J i} ↦
        lebesgueX.restrict (rectTM T M)) (mergeRightEquiv J)))

/-- Inserting `x` via `addPoints` equals `addFinset (mergeTuple J x y) J`. -/
theorem addPoints_mergeTuple_left {j : ℕ} (J : Finset (Fin j))
    (x : Fin J.card → SpaceX) (y : Fin (j - J.card) → SpaceX) (ω : ConfigX) :
    addPoints x ω = addFinset (mergeTuple J x y) J ω := by
  ext z; simp only [addPoints_def, addFinset_def, PointConfig.pts_union, Set.mem_union,
    Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩; have ha : (J.orderIsoOfFin rfl a).1 ∈ J := (J.orderIsoOfFin rfl a).2
    refine ⟨(J.orderIsoOfFin rfl a).1, ha, ?_⟩; simp only [mergeTuple, ha, ↓reduceDIte]
    exact congrArg x ((J.orderIsoOfFin rfl).symm_apply_apply a)
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(J.orderIsoOfFin rfl).symm ⟨i, hi⟩, by simp only [mergeTuple, hi, ↓reduceDIte]⟩

/-- Pathwise $j$-th multiple Wiener–Itô integral $I_j^{T,M}(f)(\omega)$ of $f$ on
$[0, T] \times [0, M]$ with respect to $\tilde{N}(dx) = N(dx) - dx$. -/
def wienerItoIntTM (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ) (ω : ConfigX) : ℝ :=
  ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) *
    factorialIntTM T M J.card
      (fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω

/-- Definitional unfolding of `wienerItoIntTM`. -/
lemma wienerItoIntTM_def (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoIntTM T M j f ω =
      ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) *
        factorialIntTM T M J.card
          (fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω := (rfl)

/-- For $j = 0$, `wienerItoIntTM T M 0 f ω = f Fin.elim0`. -/
@[simp, grind =] theorem wienerItoIntTM_zero (T M : ℝ≥0) (f : (Fin 0 → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoIntTM T M 0 f ω = f Fin.elim0 := by
  rw [wienerItoIntTM_def, Finset.univ_unique, Finset.sum_singleton,
    show (default : Finset (Fin 0)) = ∅ from rfl]
  simp only [Finset.card_empty, Nat.sub_self, pow_zero, one_mul, factorialIntTM_zero]
  change (∫ y : Fin 0 → SpaceX, f (mergeTuple ∅ Fin.elim0 y) ∂rectMeasureTM T M 0) = f Fin.elim0
  rw [rectMeasureTM_zero, integral_dirac]; congr 1

/-- `wienerItoIntTM` depends only on `ω.window (rectTM T M)`. -/
theorem wienerItoIntTM_window (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoIntTM T M j f (ω.window (rectTM T M)) = wienerItoIntTM T M j f ω := by
  simp only [wienerItoIntTM_def, factorialIntTM_window]

/-- Measurability of `ω ↦ wienerItoIntTM T M j f ω` when `f` is measurable. -/
@[fun_prop] theorem measurable_wienerItoIntTM (T M : ℝ≥0) (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf : Measurable f) : Measurable (wienerItoIntTM T M j f) := by
  rw [show wienerItoIntTM T M j f = fun ω ↦ ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) *
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω from
      funext (wienerItoIntTM_def T M j f)]
  refine Finset.measurable_sum Finset.univ fun J _ ↦ measurable_const.mul ?_
  exact measurable_factorialIntTM T M J.card
    (hf.comp (measurable_mergeTuple J)).stronglyMeasurable.integral_prod_right'.measurable

/-- `wienerItoIntTM` is homogeneous in `f`. -/
theorem wienerItoIntTM_const_mul (T M : ℝ≥0) (j : ℕ) (c : ℝ) (f : (Fin j → SpaceX) → ℝ)
    (ω : ConfigX) : wienerItoIntTM T M j (fun x ↦ c * f x) ω = c * wienerItoIntTM T M j f ω := by
  simp only [wienerItoIntTM_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [show (fun x ↦ ∫ y, c * f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) =
      fun x ↦ c * ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card) from
      funext fun _ ↦ integral_const_mul c _, factorialIntTM_const_mul]; ring

/-- General $j$-th multiple Wiener–Itô integral $I_j(f)$ defined via limit of
`wienerItoIntTM n n j f` along `n : ℕ`. -/
def wienerItoInt (j : ℕ) (f : (Fin j → SpaceX) → ℝ) (ω : ConfigX) : ℝ :=
  limUnder atTop fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω

/-- Definitional unfolding of `wienerItoInt`. -/
lemma wienerItoInt_def (j : ℕ) (f : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoInt j f ω = limUnder atTop fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω :=
  (rfl)

/-- For $j = 0$, `wienerItoInt 0 f ω = f Fin.elim0`. -/
@[simp, grind =] theorem wienerItoInt_zero (f : (Fin 0 → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoInt 0 f ω = f Fin.elim0 := by
  simp [wienerItoInt_def, tendsto_const_nhds.limUnder_eq]

/-- Factorization of `tensorPow h j` across `mergeTuple J x y`. -/
theorem tensorPow_mergeTuple (h : SpaceX → ℝ) {j : ℕ} (J : Finset (Fin j))
    (x : Fin J.card → SpaceX) (y : Fin (j - J.card) → SpaceX) :
    tensorPow h j (mergeTuple J x y) =
      (∏ a : Fin J.card, h (x a)) * (∏ b : Fin (j - J.card), h (y b)) := by
  rw [tensorPow_apply, mergeTuple_eq_elim]
  change (∏ i, h (Sum.elim x y ((mergeEquiv J).symm i))) = _
  rw [← Equiv.prod_comp (mergeEquiv J) (fun i ↦ h (Sum.elim x y ((mergeEquiv J).symm i)))]
  simp [Fintype.prod_sum_type]

/-- Product-measure integral of a separable product `∏ b : Fin m, h (y b)` over
`rectMeasureTM T M m`. -/
theorem integral_rectMeasureTM_prod (T M : ℝ≥0) (m : ℕ) (h : SpaceX → ℝ) :
    (∫ y : Fin m → SpaceX, ∏ b : Fin m, h (y b) ∂rectMeasureTM T M m) =
      (∫ z in rectTM T M, h z ∂lebesgueX) ^ m := by
  induction m with
  | zero => rw [rectMeasureTM_zero, integral_dirac]; simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ SpaceX) 0
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ lebesgueX.restrict (rectTM T M)) 0
    rw [rectMeasureTM_def, ← hmp.symm.integral_comp' (fun y : Fin (k + 1) → SpaceX ↦ ∏ b, h (y b)),
      show (fun p : SpaceX × (Fin k → SpaceX) ↦ ∏ b : Fin (k + 1), h (e.symm p b)) =
        fun p ↦ h p.1 * ∏ b : Fin k, h (p.2 b) from funext fun ⟨_, _⟩ ↦ by
        rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv],
      integral_prod_mul (f := h) (g := fun y : Fin k → SpaceX ↦ ∏ b : Fin k, h (y b)),
      ← rectMeasureTM_def, ih, pow_succ']

/-- Explicit combinatorial expansion of `wienerItoIntTM T M j (tensorPow h j)` into factorial
integrals `factorialIntTM T M m (tensorPow h m)`. -/
theorem wienerItoIntTM_tensorPow (T M : ℝ≥0) (j : ℕ) (h : SpaceX → ℝ) :
    wienerItoIntTM T M j (tensorPow h j) = fun ω ↦
      ∑ m ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - m) * (Nat.choose j m : ℝ) *
        (∫ z in rectTM T M, h z ∂lebesgueX) ^ (j - m) * factorialIntTM T M m (tensorPow h m) ω := by
  funext ω; rw [wienerItoIntTM_def]
  simp_rw [show ∀ J : Finset (Fin j),
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, tensorPow h j (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω =
      (∫ z in rectTM T M, h z ∂lebesgueX) ^ (j - J.card) *
        factorialIntTM T M J.card (tensorPow h J.card) ω from fun J ↦ by
    simp_rw [show ∀ x, (∫ y, tensorPow h j (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) =
        (∫ z in rectTM T M, h z ∂lebesgueX) ^ (j - J.card) * tensorPow h J.card x from fun x ↦ by
      simp_rw [tensorPow_mergeTuple h J x]; rw [integral_const_mul,
        integral_rectMeasureTM_prod T M (j - J.card) h, tensorPow_def]; ring,
      factorialIntTM_const_mul]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (j + 1))
    (fun J _ ↦ mem_range_card_succ J)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcongr : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin j) ↦ J.card = m),
      (-1 : ℝ) ^ (j - J.card) * ((∫ z in rectTM T M, h z ∂lebesgueX) ^ (j - J.card) *
        factorialIntTM T M J.card (tensorPow h J.card) ω)) =
      ∑ _J ∈ Finset.univ.filter (fun J : Finset (Fin j) ↦ J.card = m), (-1 : ℝ) ^ (j - m) *
        (∫ z in rectTM T M, h z ∂lebesgueX) ^ (j - m) * factorialIntTM T M m (tensorPow h m) ω :=
    Finset.sum_congr rfl fun J hJ ↦ by
      have hm : J.card = m := (Finset.mem_filter.mp hJ).2; subst hm; ring
  rw [hcongr, Finset.sum_const,
    show (Finset.univ.filter (fun J : Finset (Fin j) ↦ J.card = m)).card = Nat.choose j m by simp,
    nsmul_eq_mul]; ring

/-! ### 3. First-Order Difference Operator on Factorial Multiple Integrals -/

private lemma insertLast_perm_snoc {k : ℕ} (p : Fin (k + 1)) (z : SpaceX) (y : Fin k → SpaceX) :
    ∃ σ : Equiv.Perm (Fin (k + 1)), p.insertNth z y = (Fin.snoc y z) ∘ σ := by
  let f : Fin (k + 1) → Fin (k + 1) := p.insertNth (Fin.last k) Fin.castSucc
  have hf_inj : Function.Injective f := by
    intro i j hij; by_cases hi : i = p <;> by_cases hj : j = p
    · rw [hi, hj]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [f, hi, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
      exact False.elim (Fin.castSucc_ne_last j' hij.symm)
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      simp only [f, hj, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
      exact False.elim (Fin.castSucc_ne_last i' hij)
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi; obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [f, Fin.insertNth_apply_succAbove] at hij
      exact congrArg p.succAbove (Fin.castSucc_injective k hij)
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, funext fun i ↦ ?_⟩
  by_cases hi : i = p
  · subst hi; simp [σ, f]
  · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi; simp [σ, f]

/-- Pointwise evaluation of `diffOne z` on `factorialIntTM T M m g` for any symmetric kernel `g`
when `z ∈ rectTM T M` and `z ∉ ω.pts`. -/
theorem diffOne_factorialIntTM {T M : ℝ≥0} {z : SpaceX} (hz : z ∈ rectTM T M)
    {ω : ConfigX} (hzω : z ∉ ω.pts) :
    ∀ (m : ℕ) (g : (Fin m → SpaceX) → ℝ), IsSymmetricFun g →
      diffOne z (factorialIntTM T M m g) ω =
        match m with
        | 0 => 0
        | k + 1 => ((k + 1 : ℕ) : ℝ) * factorialIntTM T M k (fun y ↦ g (Fin.snoc y z)) ω
  | 0, _, _ => by simp [diffOne_def]
  | k + 1, g, hg => by
    rw [diffOne_def]; dsimp only [factorialIntTM]
    have hset : (addOnePoint z ω).pts ∩ rectTM T M = insert z (ω.pts ∩ rectTM T M) := by
      ext y; simp only [addOnePoint_def, PointConfig.pts_insertPt, mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨h, hR⟩ ↦ h.elim Or.inl fun hy ↦ Or.inr ⟨hy, hR⟩,
        fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, he ▸ hz⟩) fun ⟨hy, hR⟩ ↦ ⟨Or.inr hy, hR⟩⟩
    have hznot' : z ∉ ω.pts ∩ rectTM T M := fun hmem ↦ hzω hmem.1
    classical
    have := (finite_distinctTuples_rectTM T M (k + 1) (addOnePoint z ω)).to_subtype
    have := (finite_distinctTuples_rectTM T M (k + 1) ω).to_subtype
    have := (finite_distinctTuples_rectTM T M k ω).to_subtype
    have := Fintype.ofFinite (distinctTuples (k + 1) ((addOnePoint z ω).pts ∩ rectTM T M))
    have := Fintype.ofFinite (distinctTuples (k + 1) (ω.pts ∩ rectTM T M))
    have := Fintype.ofFinite (distinctTuples k (ω.pts ∩ rectTM T M))
    rw [tsum_fintype, tsum_fintype, tsum_fintype]
    let P : distinctTuples (k + 1) ((addOnePoint z ω).pts ∩ rectTM T M) → Prop :=
      fun x ↦ z ∈ Set.range x.1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have havoid : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x), g x.1) =
        ∑ x : distinctTuples (k + 1) (ω.pts ∩ rectTM T M), g x.1 := by
      refine (Finset.sum_bij (fun (x : distinctTuples (k + 1) (ω.pts ∩ rectTM T M)) _ ↦
          (⟨x.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp x.2).1,
            (mem_distinctTuples_iff.mp x.2).2.trans (hset ▸ Set.subset_insert _ _)⟩⟩ :
            distinctTuples (k + 1) ((addOnePoint z ω).pts ∩ rectTM T M)))
        (fun x _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Set.mem_range]
          rintro ⟨i, hi⟩; exact hznot' (hi ▸ (mem_distinctTuples_iff.mp x.2).2 ⟨i, rfl⟩))
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg
          (Subtype.val : distinctTuples (k + 1) ((addOnePoint z ω).pts ∩ rectTM T M) → _) h))
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hx
          exact ⟨⟨x.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp x.2).1, fun y hy ↦
            (hset ▸ (mem_distinctTuples_iff.mp x.2).2 hy).elim (fun h ↦ False.elim (hx (h ▸ hy)))
              id⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)).symm
    let emb : Fin (k + 1) × distinctTuples k (ω.pts ∩ rectTM T M) →
        distinctTuples (k + 1) ((addOnePoint z ω).pts ∩ rectTM T M) :=
      fun q ↦ ⟨q.1.insertNth z q.2.1, mem_distinctTuples_iff.mpr ⟨by
        intro i j hij; by_cases hi : i = q.1 <;> by_cases hj : j = q.1
        · rw [hi, hj]
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [hi, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
          exact False.elim (hznot' (hij ▸ (mem_distinctTuples_iff.mp q.2.2).2 ⟨j', rfl⟩))
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [hj, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
          exact False.elim (hznot' (hij.symm ▸ (mem_distinctTuples_iff.mp q.2.2).2 ⟨i', rfl⟩))
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [Fin.insertNth_apply_succAbove] at hij
          exact congrArg q.1.succAbove ((mem_distinctTuples_iff.mp q.2.2).1 hij),
        by
          rintro w ⟨i, rfl⟩; rw [hset]; by_cases hi : i = q.1
          · subst hi; simp
          · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
            simp only [Fin.insertNth_apply_succAbove]
            exact Set.mem_insert_of_mem z ((mem_distinctTuples_iff.mp q.2.2).2 ⟨i', rfl⟩)⟩⟩
    have hemb_eq : (∑ x ∈ Finset.univ.filter P, g x.1) =
        ∑ q : Fin (k + 1) × distinctTuples k (ω.pts ∩ rectTM T M), g (emb q).1 := by
      refine (Finset.sum_bij (fun q _ ↦ emb q)
        (fun q _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Set.mem_range]
                      exact ⟨q.1, by simp [emb]⟩)
        (fun q₁ _ q₂ _ hq ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
      · rcases q₁ with ⟨p₁, y₁⟩; rcases q₂ with ⟨p₂, y₂⟩
        have hfn : Fin.insertNth (α := fun _ ↦ SpaceX) p₁ z y₁.1 =
            Fin.insertNth (α := fun _ ↦ SpaceX) p₂ z y₂.1 := congrArg Subtype.val hq
        have hp : p₁ = p₂ := by
          by_contra hpne; have hat := congrFun hfn p₁; rw [Fin.insertNth_apply_same] at hat
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hpne
          rw [← hj', Fin.insertNth_apply_succAbove] at hat
          exact hznot' (hat ▸ (mem_distinctTuples_iff.mp y₂.2).2 ⟨j', rfl⟩)
        subst hp; congr 1; exact Subtype.ext (funext fun i ↦ by
          simpa only [Fin.insertNth_apply_succAbove] using congrFun hfn (p₁.succAbove i))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Set.mem_range] at hx
        obtain ⟨p, hp⟩ := hx
        refine ⟨⟨p, ⟨p.removeNth x.1, mem_distinctTuples_iff.mpr
          ⟨fun _ _ hij ↦ Fin.succAbove_right_injective ((mem_distinctTuples_iff.mp x.2).1 hij),
          fun w ⟨i, hw⟩ ↦ ?_⟩⟩⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        · have hxmem := (mem_distinctTuples_iff.mp x.2).2 ⟨p.succAbove i, rfl⟩
          simp only [addOnePoint_def, PointConfig.pts_insertPt, Set.mem_inter_iff,
            Set.mem_insert_iff] at hxmem
          rcases hxmem.1 with heq | hmem'
          · exact False.elim
              ((Fin.succAbove_ne p i) ((mem_distinctTuples_iff.mp x.2).1 (heq.trans hp.symm)))
          · exact hw ▸ ⟨hmem', hxmem.2⟩
        · funext i; by_cases hi : i = p
          · subst hi; simp [emb, hp]
          · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi; simp [emb, Fin.removeNth]
    have hhit : (∑ x ∈ Finset.univ.filter P, g x.1) = ((k + 1 : ℕ) : ℝ) *
        ∑ y : distinctTuples k (ω.pts ∩ rectTM T M), g (Fin.snoc y.1 z) := by
      rw [hemb_eq, Fintype.sum_prod_type]
      simp_rw [show ∀ (p : Fin (k + 1)) (y : distinctTuples k (ω.pts ∩ rectTM T M)),
          g (emb (p, y)).1 = g (Fin.snoc y.1 z) from fun p y ↦ by
        obtain ⟨σ, hσ⟩ := insertLast_perm_snoc p z y.1
        change g (p.insertNth z y.1) = g (Fin.snoc y.1 z)
        rw [hσ]; exact (isSymmetricFun_iff.mp hg) σ (Fin.snoc y.1 z),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [havoid, hhit]; ring

/-- Pointwise evaluation of `diffOne z` on `factorialIntTM T M m (tensorPow h m)` when
`z ∈ rectTM T M` and `z ∉ ω.pts`. -/
theorem diffOne_factorialIntTM_tensorPow {T M : ℝ≥0} {z : SpaceX} (hz : z ∈ rectTM T M)
    {ω : ConfigX} (hzω : z ∉ ω.pts) (h : SpaceX → ℝ) :
    ∀ m : ℕ, diffOne z (factorialIntTM T M m (tensorPow h m)) ω = match m with
      | 0 => 0
      | k + 1 => ((k + 1 : ℕ) : ℝ) * h z * factorialIntTM T M k (tensorPow h k) ω
  | 0 => diffOne_factorialIntTM hz hzω 0 _ (isSymmetricFun_tensorPow h 0)
  | k + 1 => by
    rw [diffOne_factorialIntTM hz hzω (k + 1) _ (isSymmetricFun_tensorPow h (k + 1))]; dsimp only
    rw [show (fun y : Fin k → SpaceX ↦ tensorPow h (k + 1) (Fin.snoc y z)) =
        fun y ↦ h z * tensorPow h k y from funext fun y ↦ by
      simp only [tensorPow_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring,
      factorialIntTM_const_mul]; ring

end Papers.arxiv_2209_01972
