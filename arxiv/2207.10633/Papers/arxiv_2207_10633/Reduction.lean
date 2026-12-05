module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_10633.Setting
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invariant Subspace Reduction, Fixed Point, and Stationary Finding Probability (Theorem 1)

Formalizes Step 1 and Theorem 1 of Higuchi–Sabri–Segawa (`arXiv:2207.10633v1`), showing that
for every $N \ge 2$ the quantum walk $\Psi_t$ on $\tilde{K}_N$ remains constantly $1$ on all
inward tail darts and constant (`a_t`, `b_t`, `c_t`) on the internal arc partition
$A_+ \sqcup A_- \sqcup A_0$, reducing `eq:TE2` to the 3-dimensional affine recurrence
$\bs{\alpha}_{t+1} = T(\epsilon)\bs{\alpha}_t + \bs{b}_\epsilon$ (`eq:TE3`) with
$\epsilon = \sqrt{2/N}$.

We derive the exact stationary fixed point $\bs{\alpha}_\infty = [\sqrt{N-1}, -\sqrt{N-1}, 0]^T$,
establish an explicit 2-step geometric contraction bound for $T(\epsilon)^2$ for all $N \ge 3$
(and immediate convergence at $t = 1$ for $N = 2$), deduce well-definedness of `findingProb`,
`limitDist`, and `mixingTime`, pointwise convergence $\Psi_t(a) \to \Psi_\infty(a)$ for all
$a \in \tilde{A}$, and Theorem 1: $\mu_N(u_*) = 1/2$ for every $N \ge 2$ and hence
$\lim_{N\to\infty} \mu_N(u_*) = 1/2$.

## Main declarations

- `Papers.arxiv_2207_10633.abcSeq`: unnormalized reduced state $(a_t, b_t, c_t) \in \mathbb{R}^3$.
- `Papers.arxiv_2207_10633.walkState_inward_tail`,
  `Papers.arxiv_2207_10633.walkState_internal`: invariance of $\Psi_t$ on tails and
  $A_+ \sqcup A_- \sqcup A_0$.
- `Papers.arxiv_2207_10633.eps`, `Papers.arxiv_2207_10633.TMat`,
  `Papers.arxiv_2207_10633.bVec`, `Papers.arxiv_2207_10633.alphaVec`,
  `Papers.arxiv_2207_10633.alphaInf`: normalized 3D master equation `eq:TE3` and fixed point.
- `Papers.arxiv_2207_10633.normSqVec_TMat_sq_le`: explicit 2-step contraction of $T(\epsilon)^2$.
- `Papers.arxiv_2207_10633.tendsto_walkState`: pointwise convergence
  $\lim_{t\to\infty} \Psi_t(a) = \Psi_\infty(a)$ on $\tilde{A}$.
- `Papers.arxiv_2207_10633.limitDist_eq_half`: $\mu_N(u_*) = 1/2$ for every $N \ge 2$
  (Theorem 1).
- `Papers.arxiv_2207_10633.mixingTime_spec`: nonemptiness and minimality of $t_N(\theta)$.

## Source correspondence

- `main01.tex:146-148`, `main01.tex:216-260` (Step 1, `eq:TE3`): `abcSeq`,
  `walkState_inward_tail`, `walkState_internal`, `TMat`, `bVec`, `alphaVec`, `alphaVec_succ`.
- `main01.tex:161-169` (Theorem 1): `limitDist_eq_half`, `tendsto_limitDist_marked`.
- `main01.tex:176-181` (Definition 2 well-definedness): `mixingTime_spec`.
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2207_10633

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Reduced 3-State Recurrence $(a_t, b_t, c_t)$ and Internal Arc Partition -/

/-- One step of the unnormalized 3-state affine map on `(a_t, b_t, c_t)`. -/
noncomputable def abcStep (N : ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => (-1 + 2 / (N : ℝ)) * x 1 + (2 - 4 / (N : ℝ)) * x 2 + 2 / (N : ℝ)
  | 1 => (-1 + 2 / (N : ℝ)) * x 0 - 2 / (N : ℝ)
  | 2 => (2 / (N : ℝ)) * x 1 + (1 - 4 / (N : ℝ)) * x 2 + 2 / (N : ℝ)

@[simp, grind =]
theorem abcStep_zero (N : ℕ) (x : Fin 3 → ℝ) :
    abcStep N x 0 = (-1 + 2 / (N : ℝ)) * x 1 + (2 - 4 / (N : ℝ)) * x 2 + 2 / (N : ℝ) := by
  rfl

@[simp, grind =]
theorem abcStep_one (N : ℕ) (x : Fin 3 → ℝ) :
    abcStep N x 1 = (-1 + 2 / (N : ℝ)) * x 0 - 2 / (N : ℝ) := by
  rfl

@[simp, grind =]
theorem abcStep_two (N : ℕ) (x : Fin 3 → ℝ) :
    abcStep N x 2 = (2 / (N : ℝ)) * x 1 + (1 - 4 / (N : ℝ)) * x 2 + 2 / (N : ℝ) := by
  rfl

/-- Unnormalized 3-state trajectory `t ↦ (a_t, b_t, c_t)` starting from `0`. -/
noncomputable def abcSeq (N : ℕ) : ℕ → (Fin 3 → ℝ)
  | 0 => 0
  | t + 1 => abcStep N (abcSeq N t)

@[simp, grind =]
theorem abcSeq_zero (N : ℕ) : abcSeq N 0 = 0 := by rfl

@[simp, grind =]
theorem abcSeq_succ (N : ℕ) (t : ℕ) : abcSeq N (t + 1) = abcStep N (abcSeq N t) := by rfl

private lemma incomingDarts_tail_eq {N : ℕ} (u : Fin N) (k : ℕ) :
    incomingDarts N (u, k + 1) =
      {⟨((u, k), (u, k + 1)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩,
       ⟨((u, k + 2), (u, k + 1)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩} := by
  ext b
  rw [mem_incomingDarts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hb
    rcases hfst : b.fst with ⟨u1, k1⟩
    have hadj := (hedgehogGraph_adj N b.fst b.snd).mp b.adj
    rw [hb, hfst] at hadj
    rcases hadj with ⟨_, h0, _⟩ | ⟨h1, h | h⟩
    · simp at h0
    · right
      have hu1 : u1 = u := h1
      have hk1 : k1 = k + 2 := h
      subst hu1; subst hk1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hb)
    · left
      have hu1 : u1 = u := h1
      have hk1 : k1 = k := by omega
      subst hu1; subst hk1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hb)
  · rintro (rfl | rfl) <;> rfl

private lemma walkStep_inward_tail_eq {N : ℕ} (uStar : Fin N) (ψ : (hedgehogGraph N).Dart → ℂ)
    {a : (hedgehogGraph N).Dart} (ha : a.fst.2 = a.snd.2 + 1) :
    walkStep N uStar ψ a =
      ψ ⟨((a.fst.1, a.fst.2 + 1), a.fst),
        (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩ := by
  rcases ha_fst : a.fst with ⟨u, _ | k⟩ <;> rcases ha_snd : a.snd with ⟨v, m⟩
  · rw [ha_fst, ha_snd] at ha; simp at ha
  · have hne : a.fst ≠ (uStar, 0) := by
      rw [ha_fst]; intro h; have := congrArg Prod.snd h; simp at this
    have hdeg : (hedgehogGraph N).degree a.fst = 2 := by
      rw [ha_fst]; exact degree_hedgehogGraph_tail N u k
    have hadj := (hedgehogGraph_adj N a.fst a.snd).mp a.adj
    rw [ha_fst, ha_snd] at hadj ha
    have hv : v = u := by
      rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _⟩
      · simp at h1
      · exact h1.symm
    have hm : m = k := by omega
    have hsymm : a.symm =
        ⟨((u, k), (u, k + 1)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩ := by
      apply SimpleGraph.Dart.ext
      refine Prod.ext (Prod.ext ?_ ?_) ha_fst
      · change a.snd.1 = u; rw [ha_snd]; exact hv
      · change a.snd.2 = k; rw [ha_snd]; exact hm
    have hpair : (⟨((u, k), (u, k + 1)),
          (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩ : (hedgehogGraph N).Dart) ≠
        ⟨((u, k + 2), (u, k + 1)),
          (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩ := by
      intro h
      have := congrArg (fun d : (hedgehogGraph N).Dart ↦ d.fst.2) h
      simp at this
    rw [walkStep_apply, ite_eq_right hne, one_mul, hdeg, ha_fst,
      incomingDarts_tail_eq u k, Finset.sum_pair hpair, hsymm]
    simp only [Nat.cast_ofNat, div_self (two_ne_zero' ℂ), one_mul, neg_add_cancel_left]

private def baseDartEmb (N : ℕ) (u : Fin N) :
    {v // v ∈ Finset.univ.erase u} ↪ (hedgehogGraph N).Dart :=
  ⟨fun v ↦ internalDart N (Finset.ne_of_mem_erase v.2),
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun d ↦ d.fst.1) h)⟩

private lemma baseDartEmb_apply (N : ℕ) (u : Fin N) (v : {v // v ∈ Finset.univ.erase u}) :
    baseDartEmb N u v = internalDart N (Finset.ne_of_mem_erase v.2) :=
  rfl

private lemma incomingDarts_base_eq {N : ℕ} (u : Fin N) :
    incomingDarts N (u, 0) =
      insert ⟨((u, 1), (u, 0)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
        ((Finset.univ.erase u).attach.map (baseDartEmb N u)) := by
  ext b
  rw [mem_incomingDarts, Finset.mem_insert, Finset.mem_map]
  constructor
  · intro hb
    rcases hfst : b.fst with ⟨u1, k1⟩
    have hadj := (hedgehogGraph_adj N b.fst b.snd).mp b.adj
    rw [hb, hfst] at hadj
    rcases hadj with ⟨h1, _, hne⟩ | ⟨h1, h | h⟩
    · right
      have hne' : u1 ≠ u := hne
      refine ⟨⟨u1, Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      rw [baseDartEmb_apply]
      refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
      · change (internalDart N hne').fst = b.fst
        rw [internalDart_fst, hfst]
        exact Prod.ext rfl h1.symm
      · change (internalDart N hne').snd = b.snd
        rw [internalDart_snd]
        exact hb.symm
    · left
      have hu1 : u1 = u := h1
      have hk1 : k1 = 1 := h
      subst hu1; subst hk1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hb)
    · simp at h
  · rintro (rfl | ⟨v, _, rfl⟩)
    · rfl
    · rw [baseDartEmb_apply]; exact internalDart_snd N _

private lemma sum_incomingDarts_base {N : ℕ} (u : Fin N) (ψ : (hedgehogGraph N).Dart → ℂ) :
    (∑ b ∈ incomingDarts N (u, 0), ψ b) =
      ψ ⟨((u, 1), (u, 0)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩ +
      ∑ v ∈ (Finset.univ.erase u).attach,
        ψ (internalDart N (Finset.ne_of_mem_erase v.2)) := by
  rw [incomingDarts_base_eq, Finset.sum_insert]
  · simp only [Finset.sum_map, baseDartEmb_apply]
  · simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, not_exists]
    intro v _ h
    rw [baseDartEmb_apply] at h
    have := congrArg (fun d : (hedgehogGraph N).Dart ↦ d.fst.2) h
    simp at this

private lemma sum_internal_erase_eq {N : ℕ} (hN : 2 ≤ N) {u v : Fin N} (hvu : v ≠ u)
    (b c : ℂ) :
    (∑ w ∈ (Finset.univ.erase v).attach, if w.1 = u then b else c) =
      b + ((N : ℂ) - 2) * c := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : (Finset.filter (fun x : {x // x ∈ Finset.univ.erase v} ↦ x.1 = u)
      (Finset.univ.erase v).attach).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨⟨u, Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ _⟩⟩, ?_⟩
    ext x
    simp [Finset.mem_filter, Subtype.ext_iff]
  have hc2 : (Finset.filter (fun x : {x // x ∈ Finset.univ.erase v} ↦ ¬x.1 = u)
      (Finset.univ.erase v).attach).card = N - 2 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ.erase v).attach)
      (fun x : {x // x ∈ Finset.univ.erase v} ↦ x.1 = u)
    rw [hc1, Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin] at htot
    omega
  rw [hc1, hc2, Nat.cast_one, one_mul, Nat.cast_sub hN, Nat.cast_ofNat]

private lemma walkState_inward_and_internal {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ) :
    (∀ a : (hedgehogGraph N).Dart, a.fst.2 = a.snd.2 + 1 → walkState N uStar t a = 1) ∧
    (∀ a : (hedgehogGraph N).Dart, isInternalDart a →
      walkState N uStar t a =
        if a.snd.1 = uStar then (abcSeq N t 0 : ℂ)
        else if a.fst.1 = uStar then (abcSeq N t 1 : ℂ)
        else (abcSeq N t 2 : ℂ)) := by
  induction t with
  | zero =>
    constructor
    · intro a ha
      rw [walkState_zero, initialState_eq_ite_succ, ite_eq_left ha]
    · intro a ha
      rw [walkState_zero, initialState_eq_ite_succ]
      rw [isInternalDart_iff] at ha
      have hnot : ¬(a.fst.2 = a.snd.2 + 1) := by omega
      rw [ite_eq_right hnot]
      simp only [abcSeq_zero, Pi.zero_apply, Complex.ofReal_zero, ite_self]
  | succ t ih =>
    rcases ih with ⟨ih_tail, ih_int⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    constructor
    · intro a ha
      rw [walkState_succ, walkStep_inward_tail_eq uStar (walkState N uStar t) ha]
      exact ih_tail _ rfl
    · intro a ha
      rw [isInternalDart_iff] at ha
      have hfst0 : a.fst.2 = 0 := ha.1
      have hsnd0 : a.snd.2 = 0 := ha.2
      have hdeg : (hedgehogGraph N).degree a.fst = N := by
        rw [show a.fst = (a.fst.1, 0) from Prod.ext rfl hfst0]
        exact degree_hedgehogGraph_base (by omega) a.fst.1
      have hsum_eq : (∑ b ∈ incomingDarts N a.fst, walkState N uStar t b) =
          1 + ∑ v ∈ (Finset.univ.erase a.fst.1).attach,
            walkState N uStar t (internalDart N (Finset.ne_of_mem_erase v.2)) := by
        have hp : a.fst = (a.fst.1, 0) := Prod.ext rfl hfst0
        rw [hp, sum_incomingDarts_base]
        congr 1
        exact ih_tail _ rfl
      rw [walkState_succ, walkStep_apply, hdeg, hsum_eq]
      have ha_symm_int : isInternalDart a.symm := (isInternalDart_iff _).mpr ⟨hsnd0, hfst0⟩
      by_cases hsnd_star : a.snd.1 = uStar
      · have hfst_ne : a.fst.1 ≠ uStar := fun h ↦
          a.fst_ne_snd (Prod.ext (h.trans hsnd_star.symm) (hfst0.trans hsnd0.symm))
        have hfst_pair : a.fst ≠ (uStar, 0) := fun h ↦ hfst_ne (congrArg Prod.fst h)
        have ha_symm_val : walkState N uStar t a.symm = (abcSeq N t 1 : ℂ) := by
          rw [ih_int a.symm ha_symm_int]
          simp [hfst_ne, hsnd_star]
        have hsum_rest : (∑ v ∈ (Finset.univ.erase a.fst.1).attach,
            walkState N uStar t (internalDart N (Finset.ne_of_mem_erase v.2))) =
            (abcSeq N t 1 : ℂ) + ((N : ℂ) - 2) * (abcSeq N t 2 : ℂ) := by
          have hterm : ∀ v : {x // x ∈ Finset.univ.erase a.fst.1},
              walkState N uStar t (internalDart N (Finset.ne_of_mem_erase v.2)) =
                if v.1 = uStar then (abcSeq N t 1 : ℂ) else (abcSeq N t 2 : ℂ) := by
            intro v
            rw [ih_int _ ((isInternalDart_iff _).mpr ⟨by simp, by simp⟩)]
            simp [hfst_ne]
          simp_rw [hterm]
          exact sum_internal_erase_eq hN hfst_ne _ _
        rw [ite_eq_right hfst_pair, one_mul, ha_symm_val, hsum_rest, ite_eq_left hsnd_star,
          abcSeq_succ, abcStep_zero]
        push_cast
        field_simp
        ring
      · by_cases hfst_star : a.fst.1 = uStar
        · have hfst_pair : a.fst = (uStar, 0) := Prod.ext hfst_star hfst0
          have ha_symm_val : walkState N uStar t a.symm = (abcSeq N t 0 : ℂ) := by
            rw [ih_int a.symm ha_symm_int]
            simp [hfst_star]
          have hsum_rest : (∑ v ∈ (Finset.univ.erase a.fst.1).attach,
              walkState N uStar t (internalDart N (Finset.ne_of_mem_erase v.2))) =
              ((N : ℂ) - 1) * (abcSeq N t 0 : ℂ) := by
            have hterm : ∀ v : {x // x ∈ Finset.univ.erase a.fst.1},
                walkState N uStar t (internalDart N (Finset.ne_of_mem_erase v.2)) =
                  (abcSeq N t 0 : ℂ) := by
              intro v
              rw [ih_int _ ((isInternalDart_iff _).mpr ⟨by simp, by simp⟩)]
              simp [hfst_star]
            simp_rw [hterm, Finset.sum_const, Finset.card_attach,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [ite_eq_left hfst_pair, ha_symm_val, hsum_rest, ite_eq_right hsnd_star,
            ite_eq_left hfst_star, abcSeq_succ, abcStep_one]
          push_cast
          field_simp
          ring
        · have hfst_pair : a.fst ≠ (uStar, 0) := fun h ↦ hfst_star (congrArg Prod.fst h)
          have ha_symm_val : walkState N uStar t a.symm = (abcSeq N t 2 : ℂ) := by
            rw [ih_int a.symm ha_symm_int]
            simp [hfst_star, hsnd_star]
          have hsum_rest : (∑ v ∈ (Finset.univ.erase a.fst.1).attach,
              walkState N uStar t (internalDart N (Finset.ne_of_mem_erase v.2))) =
              (abcSeq N t 1 : ℂ) + ((N : ℂ) - 2) * (abcSeq N t 2 : ℂ) := by
            have hterm : ∀ v : {x // x ∈ Finset.univ.erase a.fst.1},
                walkState N uStar t (internalDart N (Finset.ne_of_mem_erase v.2)) =
                  if v.1 = uStar then (abcSeq N t 1 : ℂ) else (abcSeq N t 2 : ℂ) := by
              intro v
              rw [ih_int _ ((isInternalDart_iff _).mpr ⟨by simp, by simp⟩)]
              simp [hfst_star]
            simp_rw [hterm]
            exact sum_internal_erase_eq hN hfst_star _ _
          rw [ite_eq_right hfst_pair, one_mul, ha_symm_val, hsum_rest, ite_eq_right hsnd_star,
            ite_eq_right hfst_star, abcSeq_succ, abcStep_two]
          push_cast
          field_simp
          ring

/-- On every inward tail dart `a.fst.2 = a.snd.2 + 1`, `walkState N uStar t a = 1` for all `t`. -/
theorem walkState_inward_tail {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ)
    {a : (hedgehogGraph N).Dart} (ha : a.fst.2 = a.snd.2 + 1) :
    walkState N uStar t a = 1 :=
  (walkState_inward_and_internal hN uStar t).1 a ha

/-- On internal darts $A = A_+ \sqcup A_- \sqcup A_0$, `walkState N uStar t` depends only on the
3-dimensional state `abcSeq N t`. -/
theorem walkState_internal {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ)
    {a : (hedgehogGraph N).Dart} (ha : isInternalDart a) :
    walkState N uStar t a =
      if a.snd.1 = uStar then (abcSeq N t 0 : ℂ)
      else if a.fst.1 = uStar then (abcSeq N t 1 : ℂ)
      else (abcSeq N t 2 : ℂ) :=
  (walkState_inward_and_internal hN uStar t).2 a ha

/-! ### 2. Normalized 3D Master Equation `eq:TE3` and Exact Fixed Point $\bs{\alpha}_\infty$ -/

/-- Small perturbation parameter $\epsilon = \sqrt{2 / N}$. -/
noncomputable def eps (N : ℕ) : ℝ := Real.sqrt (2 / (N : ℝ))

theorem eps_def (N : ℕ) : eps N = Real.sqrt (2 / (N : ℝ)) := by rfl

theorem eps_pos {N : ℕ} (hN : 0 < N) : 0 < eps N :=
  Real.sqrt_pos.mpr (by positivity)

theorem eps_sq {N : ℕ} (_hN : 0 < N) : (eps N) ^ 2 = 2 / (N : ℝ) := by
  rw [eps_def, Real.sq_sqrt (by positivity)]

theorem eps_sq_le_one {N : ℕ} (hN : 2 ≤ N) : (eps N) ^ 2 ≤ 1 := by
  rw [eps_sq (by omega)]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_one (by linarith)]
  exact hN2

theorem eps_sq_lt_one {N : ℕ} (hN : 3 ≤ N) : (eps N) ^ 2 < 1 := by
  rw [eps_sq (by omega)]
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_one (by linarith)]
  linarith

/-- Perturbed $3 \times 3$ transfer matrix $T(\epsilon)$ governing the normalized 3-state walk
recurrence. -/
noncomputable def TMat (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 + ε ^ 2
    else if i = 0 ∧ j = 2 then Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2))
    else if i = 1 ∧ j = 0 then -1 + ε ^ 2
    else if i = 2 ∧ j = 1 then Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2))
    else if i = 2 ∧ j = 2 then 1 - 2 * ε ^ 2
    else 0

theorem TMat_apply (ε : ℝ) (i j : Fin 3) :
    TMat ε i j =
      if i = 0 ∧ j = 1 then -1 + ε ^ 2
      else if i = 0 ∧ j = 2 then Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2))
      else if i = 1 ∧ j = 0 then -1 + ε ^ 2
      else if i = 2 ∧ j = 1 then Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2))
      else if i = 2 ∧ j = 2 then 1 - 2 * ε ^ 2
      else 0 := by
  rfl

@[simp, grind =] theorem TMat_00 (ε : ℝ) : TMat ε 0 0 = 0 := by simp [TMat_apply]
@[simp, grind =] theorem TMat_01 (ε : ℝ) : TMat ε 0 1 = -1 + ε ^ 2 := by simp [TMat_apply]
@[simp, grind =] theorem TMat_02 (ε : ℝ) :
    TMat ε 0 2 = Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) := by simp [TMat_apply]
@[simp, grind =] theorem TMat_10 (ε : ℝ) : TMat ε 1 0 = -1 + ε ^ 2 := by simp [TMat_apply]
@[simp, grind =] theorem TMat_11 (ε : ℝ) : TMat ε 1 1 = 0 := by simp [TMat_apply]
@[simp, grind =] theorem TMat_12 (ε : ℝ) : TMat ε 1 2 = 0 := by simp [TMat_apply]
@[simp, grind =] theorem TMat_20 (ε : ℝ) : TMat ε 2 0 = 0 := by simp [TMat_apply]
@[simp, grind =] theorem TMat_21 (ε : ℝ) :
    TMat ε 2 1 = Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) := by simp [TMat_apply]
@[simp, grind =] theorem TMat_22 (ε : ℝ) : TMat ε 2 2 = 1 - 2 * ε ^ 2 := by simp [TMat_apply]

theorem TMat_mulVec_zero (ε : ℝ) (x : Fin 3 → ℝ) :
    (TMat ε *ᵥ x) 0 = (-1 + ε ^ 2) * x 1 + Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem TMat_mulVec_one (ε : ℝ) (x : Fin 3 → ℝ) :
    (TMat ε *ᵥ x) 1 = (-1 + ε ^ 2) * x 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem TMat_mulVec_two (ε : ℝ) (x : Fin 3 → ℝ) :
    (TMat ε *ᵥ x) 2 = Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * x 1 + (1 - 2 * ε ^ 2) * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Constant inflow forcing vector $\bs{b}_\epsilon \in \mathbb{R}^3$ in the normalized 3-state
recurrence. -/
noncomputable def bVec (ε : ℝ) : Fin 3 → ℝ
  | 0 => ε * Real.sqrt (2 - ε ^ 2)
  | 1 => -ε * Real.sqrt (2 - ε ^ 2)
  | 2 => Real.sqrt (4 - 6 * ε ^ 2 + 2 * ε ^ 4)

@[simp, grind =]
theorem bVec_zero (ε : ℝ) : bVec ε 0 = ε * Real.sqrt (2 - ε ^ 2) := by rfl

@[simp, grind =]
theorem bVec_one (ε : ℝ) : bVec ε 1 = -ε * Real.sqrt (2 - ε ^ 2) := by rfl

@[simp, grind =]
theorem bVec_two (ε : ℝ) : bVec ε 2 = Real.sqrt (4 - 6 * ε ^ 2 + 2 * ε ^ 4) := by rfl

/-- Normalized 3-vector $\bs{\alpha}_t = D_N (a_t, b_t, c_t)^\top$. -/
noncomputable def alphaVec (N : ℕ) (t : ℕ) : Fin 3 → ℝ
  | 0 => Real.sqrt ((N : ℝ) - 1) * abcSeq N t 0
  | 1 => Real.sqrt ((N : ℝ) - 1) * abcSeq N t 1
  | 2 => Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) * abcSeq N t 2

theorem alphaVec_zero (N : ℕ) (t : ℕ) :
    alphaVec N t 0 = Real.sqrt ((N : ℝ) - 1) * abcSeq N t 0 := by
  rfl

theorem alphaVec_one (N : ℕ) (t : ℕ) :
    alphaVec N t 1 = Real.sqrt ((N : ℝ) - 1) * abcSeq N t 1 := by
  rfl

theorem alphaVec_two (N : ℕ) (t : ℕ) :
    alphaVec N t 2 = Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) * abcSeq N t 2 := by
  rfl

@[simp, grind =]
theorem alphaVec_zero_time (N : ℕ) : alphaVec N 0 = 0 := by
  ext i
  fin_cases i <;> simp [alphaVec]

private lemma sqrt_two_eps_sq_one_sub {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (2 * (eps N) ^ 2 * (1 - (eps N) ^ 2)) =
      2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [eps_sq (by omega)]
  have heq : 2 * (2 / (N : ℝ)) * (1 - 2 / (N : ℝ)) = (2 / (N : ℝ)) ^ 2 * ((N : ℝ) - 2) := by
    field_simp
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma eps_mul_sqrt_two_sub {N : ℕ} (hN : 2 ≤ N) :
    eps N * Real.sqrt (2 - (eps N) ^ 2) = 2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  conv_lhs => arg 1; rw [← Real.sqrt_sq (eps_pos (by omega)).le]
  rw [← Real.sqrt_mul (sq_nonneg _), eps_sq (by omega)]
  have heq : 2 / (N : ℝ) * (2 - 2 / (N : ℝ)) = (2 / (N : ℝ)) ^ 2 * ((N : ℝ) - 1) := by
    field_simp
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma sqrt_bVec_two_eq {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (4 - 6 * (eps N) ^ 2 + 2 * (eps N) ^ 4) =
      2 / (N : ℝ) * Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpow4 : (eps N) ^ 4 = ((eps N) ^ 2) ^ 2 := by ring
  rw [hpow4, eps_sq (by omega)]
  have heq : 4 - 6 * (2 / (N : ℝ)) + 2 * (2 / (N : ℝ)) ^ 2 =
      (2 / (N : ℝ)) ^ 2 * (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
    field_simp
    ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Affine master recurrence $\bs{\alpha}_{t+1} = T(\epsilon)\bs{\alpha}_t + \bs{b}_\epsilon$ for
every $N \ge 2$. -/
theorem alphaVec_succ {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    alphaVec N (t + 1) = TMat (eps N) *ᵥ alphaVec N t + bVec (eps N) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hε2 : (eps N) ^ 2 = 2 / (N : ℝ) := eps_sq (by omega)
  have hw := sqrt_two_eps_sq_one_sub hN
  have hb0 := eps_mul_sqrt_two_sub hN
  have hb2 := sqrt_bVec_two_eq hN
  have hsqrt_prod : Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) =
      Real.sqrt ((N : ℝ) - 1) * Real.sqrt ((N : ℝ) - 2) := Real.sqrt_mul hN1 _
  have hsq2 : Real.sqrt ((N : ℝ) - 2) ^ 2 = (N : ℝ) - 2 := Real.sq_sqrt hN2
  ext i
  induction i using fin3_cases
  · rw [Pi.add_apply, TMat_mulVec_zero, alphaVec_zero, abcSeq_succ, abcStep_zero,
      alphaVec_one, alphaVec_two, bVec_zero, hw, hb0, hε2, hsqrt_prod]
    calc
      Real.sqrt ((N : ℝ) - 1) *
          ((-1 + 2 / (N : ℝ)) * abcSeq N t 1 + (2 - 4 / (N : ℝ)) * abcSeq N t 2 + 2 / (N : ℝ))
        = (-1 + 2 / (N : ℝ)) * (Real.sqrt ((N : ℝ) - 1) * abcSeq N t 1) +
            (2 / (N : ℝ)) * (Real.sqrt ((N : ℝ) - 1) * ((N : ℝ) - 2) * abcSeq N t 2) +
            2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1) := by
          field_simp; ring
      _ = (-1 + 2 / (N : ℝ)) * (Real.sqrt ((N : ℝ) - 1) * abcSeq N t 1) +
            (2 / (N : ℝ)) * (Real.sqrt ((N : ℝ) - 1) * Real.sqrt ((N : ℝ) - 2) ^ 2 *
              abcSeq N t 2) +
            2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1) := by rw [hsq2]
      _ = (-1 + 2 / (N : ℝ)) * (Real.sqrt ((N : ℝ) - 1) * abcSeq N t 1) +
            2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 2) *
              (Real.sqrt ((N : ℝ) - 1) * Real.sqrt ((N : ℝ) - 2) * abcSeq N t 2) +
            2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1) := by ring
  · rw [Pi.add_apply, TMat_mulVec_one, alphaVec_one, abcSeq_succ, abcStep_one,
      alphaVec_zero, bVec_one]
    have hb1 : -eps N * Real.sqrt (2 - (eps N) ^ 2) = -(2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1)) := by
      calc
        -eps N * Real.sqrt (2 - (eps N) ^ 2) = -(eps N * Real.sqrt (2 - (eps N) ^ 2)) := by ring
        _ = -(2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1)) := by rw [hb0]
    rw [hb1, hε2]
    ring
  · rw [Pi.add_apply, TMat_mulVec_two, alphaVec_two, abcSeq_succ, abcStep_two,
      alphaVec_one, alphaVec_two, bVec_two, hw, hb2, hε2, hsqrt_prod]
    field_simp
    ring

/-- Explicit stationary fixed point $\bs{\alpha}_\infty = [\sqrt{N-1}, -\sqrt{N-1}, 0]^\top$. -/
noncomputable def alphaInf (N : ℕ) : Fin 3 → ℝ
  | 0 => Real.sqrt ((N : ℝ) - 1)
  | 1 => -Real.sqrt ((N : ℝ) - 1)
  | 2 => 0

@[simp, grind =]
theorem alphaInf_zero (N : ℕ) : alphaInf N 0 = Real.sqrt ((N : ℝ) - 1) := by rfl

@[simp, grind =]
theorem alphaInf_one (N : ℕ) : alphaInf N 1 = -Real.sqrt ((N : ℝ) - 1) := by rfl

@[simp, grind =]
theorem alphaInf_two (N : ℕ) : alphaInf N 2 = 0 := by rfl

/-- $\bs{\alpha}_\infty$ satisfies the fixed-point equation $T(\epsilon)\bs{\alpha}_\infty +
\bs{b}_\epsilon = \bs{\alpha}_\infty$ for every $N \ge 2$. -/
theorem alphaInf_fixed {N : ℕ} (hN : 2 ≤ N) :
    TMat (eps N) *ᵥ alphaInf N + bVec (eps N) = alphaInf N := by
  have hε2 : (eps N) ^ 2 = 2 / (N : ℝ) := eps_sq (by omega)
  have hw := sqrt_two_eps_sq_one_sub hN
  have hb0 := eps_mul_sqrt_two_sub hN
  have hb2 := sqrt_bVec_two_eq hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsqrt_prod : Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) =
      Real.sqrt ((N : ℝ) - 1) * Real.sqrt ((N : ℝ) - 2) := Real.sqrt_mul hN1 _
  ext i
  induction i using fin3_cases
  · rw [Pi.add_apply, TMat_mulVec_zero, alphaInf_zero, alphaInf_one, alphaInf_two, bVec_zero,
      hb0, hε2]
    ring
  · rw [Pi.add_apply, TMat_mulVec_one, alphaInf_zero, alphaInf_one, bVec_one]
    have hb1 : -eps N * Real.sqrt (2 - (eps N) ^ 2) = -(2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1)) := by
      calc
        -eps N * Real.sqrt (2 - (eps N) ^ 2) = -(eps N * Real.sqrt (2 - (eps N) ^ 2)) := by ring
        _ = -(2 / (N : ℝ) * Real.sqrt ((N : ℝ) - 1)) := by rw [hb0]
    rw [hb1, hε2]
    ring
  · rw [Pi.add_apply, TMat_mulVec_two, alphaInf_one, alphaInf_two, bVec_two, hw, hb2, hsqrt_prod]
    ring

/-- Exact error propagation
$\bs{\alpha}_\infty - \bs{\alpha}_t = T(\epsilon)^t \bs{\alpha}_\infty$. -/
theorem alphaInf_sub_alphaVec {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    alphaInf N - alphaVec N t = (TMat (eps N) ^ t) *ᵥ alphaInf N := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [alphaVec_succ hN, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    have hfix := alphaInf_fixed hN
    calc
      alphaInf N - (TMat (eps N) *ᵥ alphaVec N t + bVec (eps N))
        = (TMat (eps N) *ᵥ alphaInf N + bVec (eps N)) -
            (TMat (eps N) *ᵥ alphaVec N t + bVec (eps N)) := by rw [hfix]
      _ = TMat (eps N) *ᵥ (alphaInf N - alphaVec N t) := by
          rw [Matrix.mulVec_sub]
          ring

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def normSqVec (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (x i) ^ 2

theorem normSqVec_def (x : Fin 3 → ℝ) : normSqVec x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  simp [normSqVec, Fin.sum_univ_three, add_assoc]

theorem normSqVec_nonneg (x : Fin 3 → ℝ) : 0 ≤ normSqVec x :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Exact 1-step norm-drop identity for $T(\epsilon)$ when $0 \le \epsilon^2 \le 1$. -/
theorem normSqVec_sub_TMat_mulVec {ε : ℝ} (hε0 : 0 ≤ ε ^ 2) (hε1 : ε ^ 2 ≤ 1) (x : Fin 3 → ℝ) :
    normSqVec x - normSqVec (TMat ε *ᵥ x) =
      ε ^ 2 * (2 - ε ^ 2) * (x 0) ^ 2 +
        ε ^ 2 * (Real.sqrt (ε ^ 2) * x 1 + Real.sqrt (2 * (1 - ε ^ 2)) * x 2) ^ 2 := by
  have hprod : Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) =
      Real.sqrt (ε ^ 2) * Real.sqrt (2 * (1 - ε ^ 2)) := by
    rw [← Real.sqrt_mul hε0]
    congr 1
    ring
  rw [normSqVec_def x, normSqVec_def (TMat ε *ᵥ x),
    TMat_mulVec_zero, TMat_mulVec_one, TMat_mulVec_two, hprod]
  set a := Real.sqrt (ε ^ 2)
  set b := Real.sqrt (2 * (1 - ε ^ 2))
  have ha2 : a ^ 2 = ε ^ 2 := Real.sq_sqrt hε0
  have hb2 : b ^ 2 = 2 * (1 - ε ^ 2) := Real.sq_sqrt (by linarith)
  have h1 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
      (((-1 + ε ^ 2) * x 1 + a * b * x 2) ^ 2 + ((-1 + ε ^ 2) * x 0) ^ 2 +
        (a * b * x 1 + (1 - 2 * ε ^ 2) * x 2) ^ 2) =
      ε ^ 2 * (2 - ε ^ 2) * x 0 ^ 2 + (2 * ε ^ 2 - ε ^ 4 - a ^ 2 * b ^ 2) * x 1 ^ 2 +
        (4 * ε ^ 2 - 4 * ε ^ 4 - a ^ 2 * b ^ 2) * x 2 ^ 2 + 2 * ε ^ 2 * a * b * x 1 * x 2 := by
    ring
  have hRHS : ε ^ 2 * (2 - ε ^ 2) * (x 0) ^ 2 + ε ^ 2 * (a * x 1 + b * x 2) ^ 2 =
      ε ^ 2 * (2 - ε ^ 2) * (x 0) ^ 2 +
        ε ^ 2 * a ^ 2 * (x 1) ^ 2 + ε ^ 2 * b ^ 2 * (x 2) ^ 2 +
        2 * ε ^ 2 * a * b * x 1 * x 2 := by
    ring
  rw [h1, hRHS, ha2, hb2]
  ring

/-- Non-expansiveness of $T(\epsilon)$ whenever $\epsilon^2 \le 1$. -/
theorem normSqVec_TMat_mulVec_le {ε : ℝ} (hε1 : ε ^ 2 ≤ 1) (x : Fin 3 → ℝ) :
    normSqVec (TMat ε *ᵥ x) ≤ normSqVec x := by
  have h := normSqVec_sub_TMat_mulVec (sq_nonneg ε) hε1 x
  have hpos : 0 ≤ ε ^ 2 * (2 - ε ^ 2) * (x 0) ^ 2 +
      ε ^ 2 * (Real.sqrt (ε ^ 2) * x 1 + Real.sqrt (2 * (1 - ε ^ 2)) * x 2) ^ 2 := by
    have h2 : 0 ≤ 2 - ε ^ 2 := by linarith
    positivity
  linarith

private lemma two_step_drop_ineq {ε2 sε w₀ x0 x1 x2 y0 y1 y2 znorm : ℝ}
    (hε0 : 0 ≤ ε2) (hε_le : ε2 ≤ 2 / 3)
    (hsε2 : sε ^ 2 = ε2) (hw₀2 : w₀ ^ 2 = 2 * (1 - ε2))
    (hy0 : y0 = -(1 - ε2) * x1 + sε * w₀ * x2)
    (hdrop1 : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) =
      ε2 * (2 - ε2) * x0 ^ 2 + ε2 * (sε * x1 + w₀ * x2) ^ 2)
    (hdrop2 : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 - znorm =
      ε2 * (2 - ε2) * y0 ^ 2 + ε2 * (sε * y1 + w₀ * y2) ^ 2) :
    znorm ≤ (1 - ε2 / 6) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  set u := sε * x1 + w₀ * x2
  have hx1 : x1 = sε * u - y0 := by
    calc
      x1 = (sε ^ 2 + 1 - ε2) * x1 := by rw [hsε2]; ring
      _ = sε * u - y0 := by rw [hy0]; ring
  have hwx2 : w₀ * x2 = (1 - ε2) * u + sε * y0 := by
    calc
      w₀ * x2 = (1 - ε2 + sε ^ 2) * (w₀ * x2) := by rw [hsε2]; ring
      _ = (1 - ε2) * u + sε * y0 := by rw [hy0]; ring
  have hx1_sq : x1 ^ 2 ≤ 2 * (u ^ 2 + y0 ^ 2) := by
    have h1 : x1 ^ 2 = (sε * u - y0) ^ 2 := by rw [hx1]
    have h2 : (sε * u - y0) ^ 2 + (u + sε * y0) ^ 2 = (sε ^ 2 + 1) * (u ^ 2 + y0 ^ 2) := by ring
    rw [hsε2] at h2
    have hle2 : ε2 + 1 ≤ 2 := by linarith
    have h3 : (ε2 + 1) * (u ^ 2 + y0 ^ 2) ≤ 2 * (u ^ 2 + y0 ^ 2) :=
      mul_le_mul_of_nonneg_right hle2 (by positivity)
    linarith [sq_nonneg (u + sε * y0)]
  have hx2_sq : (2 / 3) * x2 ^ 2 ≤ 2 * (u ^ 2 + y0 ^ 2) := by
    have h1 : w₀ ^ 2 * x2 ^ 2 = ((1 - ε2) * u + sε * y0) ^ 2 := by
      calc
        w₀ ^ 2 * x2 ^ 2 = (w₀ * x2) ^ 2 := by ring
        _ = ((1 - ε2) * u + sε * y0) ^ 2 := by rw [hwx2]
    have h2 : ((1 - ε2) * u + sε * y0) ^ 2 + (sε * u - (1 - ε2) * y0) ^ 2 =
        ((1 - ε2) ^ 2 + sε ^ 2) * (u ^ 2 + y0 ^ 2) := by ring
    rw [hsε2] at h2
    have hle2 : (1 - ε2) ^ 2 + ε2 ≤ 2 := by nlinarith
    have h3 : ((1 - ε2) ^ 2 + ε2) * (u ^ 2 + y0 ^ 2) ≤ 2 * (u ^ 2 + y0 ^ 2) :=
      mul_le_mul_of_nonneg_right hle2 (by positivity)
    have hw₀_lb : 2 / 3 ≤ w₀ ^ 2 := by rw [hw₀2]; linarith
    have h4 : (2 / 3) * x2 ^ 2 ≤ w₀ ^ 2 * x2 ^ 2 :=
      mul_le_mul_of_nonneg_right hw₀_lb (sq_nonneg x2)
    linarith [sq_nonneg (sε * u - (1 - ε2) * y0)]
  have huv_lb : x1 ^ 2 + x2 ^ 2 ≤ 6 * (u ^ 2 + y0 ^ 2) := by
    linarith [sq_nonneg u, sq_nonneg y0]
  have hsum : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 - znorm =
      ε2 * (2 - ε2) * x0 ^ 2 + ε2 * u ^ 2 + ε2 * (2 - ε2) * y0 ^ 2 +
        ε2 * (sε * y1 + w₀ * y2) ^ 2 := by linarith
  have hx0_coeff : ε2 / 6 ≤ ε2 * (2 - ε2) := by nlinarith
  have hx0_term : (ε2 / 6) * x0 ^ 2 ≤ ε2 * (2 - ε2) * x0 ^ 2 :=
    mul_le_mul_of_nonneg_right hx0_coeff (sq_nonneg x0)
  have hy0_coeff : ε2 ≤ ε2 * (2 - ε2) := by nlinarith
  have hy0_term : ε2 * y0 ^ 2 ≤ ε2 * (2 - ε2) * y0 ^ 2 :=
    mul_le_mul_of_nonneg_right hy0_coeff (sq_nonneg y0)
  have huv_term : (ε2 / 6) * (x1 ^ 2 + x2 ^ 2) ≤ ε2 * (u ^ 2 + y0 ^ 2) := by
    have h6 := mul_le_mul_of_nonneg_left huv_lb (div_nonneg hε0 (by norm_num : (0 : ℝ) ≤ 6))
    linarith
  have htail_nn : 0 ≤ ε2 * (sε * y1 + w₀ * y2) ^ 2 := by positivity
  linarith

/-- Explicit 2-step geometric contraction bound
$\|T(\epsilon)^2 x\|_2^2 \le (1 - 1/(3N)) \|x\|_2^2$ for all $N \ge 3$. -/
theorem normSqVec_TMat_sq_le {N : ℕ} (hN : 3 ≤ N) (x : Fin 3 → ℝ) :
    normSqVec ((TMat (eps N) ^ 2) *ᵥ x) ≤ (1 - 1 / (3 * (N : ℝ))) * normSqVec x := by
  have hε0 : 0 ≤ (eps N) ^ 2 := sq_nonneg (eps N)
  have hε2 : (eps N) ^ 2 = 2 / (N : ℝ) := eps_sq (by omega)
  have hε1 : (eps N) ^ 2 ≤ 1 := eps_sq_le_one (by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hε_le : (eps N) ^ 2 ≤ 2 / 3 := by rw [hε2, div_le_iff₀ (by positivity)]; linarith
  have hprod : Real.sqrt (2 * (eps N) ^ 2 * (1 - (eps N) ^ 2)) =
      Real.sqrt ((eps N) ^ 2) * Real.sqrt (2 * (1 - (eps N) ^ 2)) := by
    rw [← Real.sqrt_mul hε0]; congr 1; ring
  have hy0 : (TMat (eps N) *ᵥ x) 0 =
      -(1 - (eps N) ^ 2) * x 1 +
        Real.sqrt ((eps N) ^ 2) * Real.sqrt (2 * (1 - (eps N) ^ 2)) * x 2 := by
    rw [TMat_mulVec_zero, hprod]
    ring
  have h1 := normSqVec_sub_TMat_mulVec hε0 hε1 x
  have h2 := normSqVec_sub_TMat_mulVec hε0 hε1 (TMat (eps N) *ᵥ x)
  simp_rw [normSqVec_def] at h1 h2
  have hineq := two_step_drop_ineq hε0 hε_le (Real.sq_sqrt hε0)
    (Real.sq_sqrt (by linarith : 0 ≤ 2 * (1 - (eps N) ^ 2))) hy0 h1 h2
  have hsq_eq : (TMat (eps N) ^ 2) *ᵥ x = TMat (eps N) *ᵥ (TMat (eps N) *ᵥ x) := by
    rw [sq, ← Matrix.mulVec_mulVec]
  have hdiv : (eps N) ^ 2 / 6 = 1 / (3 * (N : ℝ)) := by rw [hε2]; ring
  rw [hsq_eq, normSqVec_def (TMat (eps N) *ᵥ (TMat (eps N) *ᵥ x)), normSqVec_def x, ← hdiv]
  exact hineq

/-! ### 3. Well-Definedness, Pointwise Convergence, Theorem 1, and Definition 2 Spec -/

private lemma card_internal_filter_snd_eq {N : ℕ} (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar)).card = N - 1 := by
  have heq : (internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar) =
      internalIncomingFinset N uStar := by
    ext a
    rw [Finset.mem_filter, mem_internalDartsFinset, mem_internalIncomingFinset]
  rw [heq, card_internalIncomingFinset]

private lemma card_internal_filter_fst_eq {N : ℕ} (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar)).card = N - 1 := by
  have heq : (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar) =
      ((internalIncomingFinset N uStar).map
        ⟨SimpleGraph.Dart.symm, fun _ _ h ↦ SimpleGraph.Dart.symm_involutive.injective h⟩) := by
    ext a
    simp only [Finset.mem_filter, mem_internalDartsFinset, Finset.mem_map]
    constructor
    · rintro ⟨ha, hfst⟩
      rw [isInternalDart_iff] at ha
      refine ⟨a.symm, ?_, SimpleGraph.Dart.symm_symm a⟩
      rw [mem_internalIncomingFinset, isInternalDart_iff]
      exact ⟨⟨ha.2, ha.1⟩, hfst⟩
    · rintro ⟨b, hb, rfl⟩
      rw [mem_internalIncomingFinset, isInternalDart_iff] at hb
      rw [isInternalDart_iff]
      exact ⟨⟨hb.1.2, hb.1.1⟩, hb.2⟩
  rw [heq, Finset.card_map, card_internalIncomingFinset]

private lemma filter_snd_ne_fst_eq {N : ℕ} (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ ¬a.snd.1 = uStar)).filter
        (fun a ↦ a.fst.1 = uStar) =
      (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar) := by
  ext a
  simp only [Finset.mem_filter, mem_internalDartsFinset]
  constructor
  · rintro ⟨⟨ha, _⟩, hfst⟩; exact ⟨ha, hfst⟩
  · rintro ⟨ha, hfst⟩
    rw [isInternalDart_iff] at ha
    refine ⟨⟨(isInternalDart_iff _).mpr ha, fun hsnd ↦ ?_⟩, hfst⟩
    exact a.fst_ne_snd (Prod.ext (hfst.trans hsnd.symm) (ha.1.trans ha.2.symm))

private lemma filter_snd_ne_fst_ne_eq {N : ℕ} (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ ¬a.snd.1 = uStar)).filter
        (fun a ↦ ¬a.fst.1 = uStar) =
      (internalDartsFinset N).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar) := by
  ext a
  simp only [Finset.mem_filter]
  tauto

private lemma card_internal_filter_neither_eq {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar)).card =
      (N - 1) * (N - 2) := by
  have hsplit1 := Finset.card_filter_add_card_filter_not (s := internalDartsFinset N)
    (fun a : (hedgehogGraph N).Dart ↦ a.snd.1 = uStar)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := (internalDartsFinset N).filter (fun a ↦ ¬a.snd.1 = uStar))
    (fun a : (hedgehogGraph N).Dart ↦ a.fst.1 = uStar)
  rw [filter_snd_ne_fst_eq, filter_snd_ne_fst_ne_eq, card_internal_filter_fst_eq] at hsplit2
  rw [card_internal_filter_snd_eq, card_internalDartsFinset] at hsplit1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hmul : (m + 2) * (m + 2 - 1) = (m + 2 - 1) * (m + 2 - 2) + (m + 2 - 1) + (m + 2 - 1) := by
    have h1 : m + 2 - 1 = m + 1 := by omega
    have h2 : m + 2 - 2 = m := by omega
    rw [h1, h2]
    ring
  omega

private lemma sum_internal_partition {N : ℕ} (uStar : Fin N) (f : (hedgehogGraph N).Dart → ℝ) :
    (∑ a ∈ internalDartsFinset N, f a) =
      (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar), f a) +
      (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar), f a) +
      (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar),
        f a) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (internalDartsFinset N)
    (fun a ↦ a.snd.1 = uStar) f
  have h2 := Finset.sum_filter_add_sum_filter_not
    ((internalDartsFinset N).filter (fun a ↦ ¬a.snd.1 = uStar))
    (fun a ↦ a.fst.1 = uStar) f
  rw [filter_snd_ne_fst_eq, filter_snd_ne_fst_ne_eq] at h2
  linarith

/-- For every `N ≥ 2` and `t`, the internal sum of `unnormProb` equals
`normSqVec (alphaVec N t)`. -/
theorem sum_unnormProb_eq_normSqVec {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ) :
    (∑ v : Fin N, unnormProb N uStar t v) = normSqVec (alphaVec N t) := by
  rw [sum_unnormProb_eq_internal, normSqVec_def, sum_internal_partition uStar]
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hAplus : (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar),
      ‖walkState N uStar t a‖ ^ 2) = (alphaVec N t 0) ^ 2 := by
    have hterm : ∀ a ∈ (internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar),
        ‖walkState N uStar t a‖ ^ 2 = (abcSeq N t 0) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter, mem_internalDartsFinset] at ha
      rw [walkState_internal hN uStar t ha.1, ite_eq_left ha.2,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_internal_filter_snd_eq,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, alphaVec_zero, mul_pow, Real.sq_sqrt hN1]
  have hAminus : (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar),
      ‖walkState N uStar t a‖ ^ 2) = (alphaVec N t 1) ^ 2 := by
    have hterm : ∀ a ∈ (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar),
        ‖walkState N uStar t a‖ ^ 2 = (abcSeq N t 1) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter, mem_internalDartsFinset] at ha
      have ha' := (isInternalDart_iff _).mp ha.1
      have hsnd_ne : a.snd.1 ≠ uStar := fun h ↦
        a.fst_ne_snd (Prod.ext (ha.2.trans h.symm) (ha'.1.trans ha'.2.symm))
      rw [walkState_internal hN uStar t ha.1, ite_eq_right hsnd_ne,
        ite_eq_left ha.2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_internal_filter_fst_eq,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, alphaVec_one, mul_pow, Real.sq_sqrt hN1]
  have hAzero : (∑ a ∈ (internalDartsFinset N).filter
      (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar), ‖walkState N uStar t a‖ ^ 2) =
      (alphaVec N t 2) ^ 2 := by
    have hterm : ∀ a ∈ (internalDartsFinset N).filter
        (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar),
        ‖walkState N uStar t a‖ ^ 2 = (abcSeq N t 2) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter, mem_internalDartsFinset] at ha
      rw [walkState_internal hN uStar t ha.1, ite_eq_right ha.2.2,
        ite_eq_right ha.2.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_internal_filter_neither_eq hN, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_sub hN, Nat.cast_one, Nat.cast_ofNat, alphaVec_two, mul_pow,
      Real.sq_sqrt (mul_nonneg hN1 hN2)]
  rw [hAplus, hAminus, hAzero]

/-- Explicit formula for `unnormProb N uStar t uStar` in terms of `alphaVec`. -/
theorem unnormProb_marked_eq {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ) :
    unnormProb N uStar t uStar = (alphaVec N t 0) ^ 2 := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [unnormProb_def]
  have hterm : ∀ a ∈ internalIncomingFinset N uStar,
      ‖walkState N uStar t a‖ ^ 2 = (abcSeq N t 0) ^ 2 := by
    intro a ha
    rw [mem_internalIncomingFinset] at ha
    rw [walkState_internal hN uStar t ha.1, ite_eq_left ha.2,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_internalIncomingFinset,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, alphaVec_zero, mul_pow, Real.sq_sqrt hN1]

/-- Exact expression for `internalNormSq N (stationaryState uStar - walkState N uStar t)`. -/
theorem internalNormSq_diff_eq {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ) :
    internalNormSq N (stationaryState uStar - walkState N uStar t) =
      normSqVec (alphaInf N - alphaVec N t) := by
  rw [internalNormSq_def, normSqVec_def, sum_internal_partition uStar]
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have s1 : (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar),
      ‖(stationaryState uStar - walkState N uStar t) a‖ ^ 2) =
      ((alphaInf N - alphaVec N t) 0) ^ 2 := by
    have hterm : ∀ a ∈ (internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar),
        ‖(stationaryState uStar - walkState N uStar t) a‖ ^ 2 = (1 - abcSeq N t 0) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter, mem_internalDartsFinset] at ha
      have ha' := (isInternalDart_iff _).mp ha.1
      rw [Pi.sub_apply, stationaryState_apply, ite_eq_left ha',
        walkState_internal hN uStar t ha.1]
      simp only [ite_eq_left ha.2, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_internal_filter_snd_eq,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    simp only [Pi.sub_apply, alphaInf_zero, alphaVec_zero]
    have : Real.sqrt ((N : ℝ) - 1) - Real.sqrt ((N : ℝ) - 1) * abcSeq N t 0 =
        Real.sqrt ((N : ℝ) - 1) * (1 - abcSeq N t 0) := by ring
    rw [this, mul_pow, Real.sq_sqrt hN1]
  have s2 : (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar),
      ‖(stationaryState uStar - walkState N uStar t) a‖ ^ 2) =
      ((alphaInf N - alphaVec N t) 1) ^ 2 := by
    have hterm : ∀ a ∈ (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar),
        ‖(stationaryState uStar - walkState N uStar t) a‖ ^ 2 = (-1 - abcSeq N t 1) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter, mem_internalDartsFinset] at ha
      have ha' := (isInternalDart_iff _).mp ha.1
      have hsnd_ne : a.snd.1 ≠ uStar := fun h ↦
        a.fst_ne_snd (Prod.ext (ha.2.trans h.symm) (ha'.1.trans ha'.2.symm))
      rw [Pi.sub_apply, stationaryState_apply, ite_eq_left ha',
        walkState_internal hN uStar t ha.1]
      simp only [ite_eq_right hsnd_ne, ite_eq_left ha.2, ← Complex.ofReal_one, ← Complex.ofReal_neg,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_internal_filter_fst_eq,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    simp only [Pi.sub_apply, alphaInf_one, alphaVec_one]
    have : -Real.sqrt ((N : ℝ) - 1) - Real.sqrt ((N : ℝ) - 1) * abcSeq N t 1 =
        Real.sqrt ((N : ℝ) - 1) * (-1 - abcSeq N t 1) := by ring
    rw [this, mul_pow, Real.sq_sqrt hN1]
  have s3 : (∑ a ∈ (internalDartsFinset N).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar),
      ‖(stationaryState uStar - walkState N uStar t) a‖ ^ 2) =
      ((alphaInf N - alphaVec N t) 2) ^ 2 := by
    have hterm : ∀ a ∈ (internalDartsFinset N).filter
        (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar),
        ‖(stationaryState uStar - walkState N uStar t) a‖ ^ 2 = (0 - abcSeq N t 2) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter, mem_internalDartsFinset] at ha
      have ha' := (isInternalDart_iff _).mp ha.1
      rw [Pi.sub_apply, stationaryState_apply, ite_eq_left ha',
        walkState_internal hN uStar t ha.1]
      simp only [ite_eq_right ha.2.2, ite_eq_right ha.2.1, ← Complex.ofReal_zero,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_internal_filter_neither_eq hN, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_sub hN, Nat.cast_one, Nat.cast_ofNat]
    simp only [Pi.sub_apply, alphaInf_two, alphaVec_two]
    have : 0 - Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) * abcSeq N t 2 =
        Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) * (0 - abcSeq N t 2) := by ring
    rw [this, mul_pow, Real.sq_sqrt (mul_nonneg hN1 hN2)]
  rw [s1, s2, s3]

/-- At `N = 2`, the normalized state `alphaVec 2 t` already reaches `alphaInf 2` at `t ≥ 1`. -/
theorem alphaVec_two_eq_alphaInf {t : ℕ} (ht : 1 ≤ t) :
    alphaVec 2 t = alphaInf 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hT : TMat (eps 2) *ᵥ alphaInf 2 = 0 := by
    ext i
    induction i using fin3_cases
    · rw [TMat_mulVec_zero, alphaInf_one, alphaInf_two, eps_sq (by omega)]; norm_num
    · rw [TMat_mulVec_one, alphaInf_zero, eps_sq (by omega)]; norm_num
    · rw [TMat_mulVec_two, alphaInf_one, alphaInf_two, eps_sq (by omega)]; norm_num
  have hdiff : alphaInf 2 - alphaVec 2 (k + 1) = 0 := by
    rw [alphaInf_sub_alphaVec (by omega), pow_succ, ← Matrix.mulVec_mulVec, hT, Matrix.mulVec_zero]
  exact (sub_eq_zero.mp hdiff).symm

/-- Uniform geometric bound on `normSqVec (alphaInf N - alphaVec N t)` for all `N ≥ 2` and `t`. -/
theorem normSqVec_alphaInf_sub_le {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    normSqVec (alphaInf N - alphaVec N t) ≤
      (1 - 1 / (3 * (N : ℝ))) ^ (t / 2) * normSqVec (alphaInf N) := by
  by_cases hN2 : N = 2
  · subst hN2
    cases t with
    | zero => simp [alphaVec_zero_time]
    | succ t =>
      rw [alphaVec_two_eq_alphaInf (by omega), sub_self]
      have h0 : normSqVec (0 : Fin 3 → ℝ) = 0 := by simp [normSqVec_def]
      rw [h0]
      have hnn := normSqVec_nonneg (alphaInf 2)
      positivity
  · have hN3 : 3 ≤ N := by omega
    rw [alphaInf_sub_alphaVec hN]
    have hstep : ∀ k : ℕ, ∀ x : Fin 3 → ℝ,
        normSqVec ((TMat (eps N) ^ (2 * k)) *ᵥ x) ≤
          (1 - 1 / (3 * (N : ℝ))) ^ k * normSqVec x := by
      intro k x
      induction k generalizing x with
      | zero => simp
      | succ k ih =>
        have hp : TMat (eps N) ^ (2 * (k + 1)) = TMat (eps N) ^ (2 * k) * TMat (eps N) ^ 2 := by
          rw [Nat.mul_succ, pow_add]
        rw [hp, ← Matrix.mulVec_mulVec]
        calc
          normSqVec ((TMat (eps N) ^ (2 * k)) *ᵥ ((TMat (eps N) ^ 2) *ᵥ x))
            ≤ (1 - 1 / (3 * (N : ℝ))) ^ k * normSqVec ((TMat (eps N) ^ 2) *ᵥ x) := ih _
          _ ≤ (1 - 1 / (3 * (N : ℝ))) ^ k * ((1 - 1 / (3 * (N : ℝ))) * normSqVec x) := by
              apply mul_le_mul_of_nonneg_left (normSqVec_TMat_sq_le hN3 x)
              apply pow_nonneg
              have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
              rw [sub_nonneg, div_le_one (by positivity)]
              linarith
          _ = (1 - 1 / (3 * (N : ℝ))) ^ (k + 1) * normSqVec x := by
              rw [pow_succ]; ring
    have hrem : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
    have hle1 : (eps N) ^ 2 ≤ 1 := eps_sq_le_one hN
    calc
      normSqVec ((TMat (eps N) ^ t) *ᵥ alphaInf N)
        = normSqVec ((TMat (eps N) ^ (2 * (t / 2))) *ᵥ
            ((TMat (eps N) ^ (t % 2)) *ᵥ alphaInf N)) := by
          conv_lhs => rw [hrem, pow_add, ← Matrix.mulVec_mulVec]
      _ ≤ (1 - 1 / (3 * (N : ℝ))) ^ (t / 2) *
            normSqVec ((TMat (eps N) ^ (t % 2)) *ᵥ alphaInf N) := hstep (t / 2) _
      _ ≤ (1 - 1 / (3 * (N : ℝ))) ^ (t / 2) * normSqVec (alphaInf N) := by
            apply mul_le_mul_of_nonneg_left
            · rcases Nat.mod_two_eq_zero_or_one t with hm | hm <;> rw [hm]
              · simp
              · simpa using normSqVec_TMat_mulVec_le hle1 (alphaInf N)
            · apply pow_nonneg
              have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
              rw [sub_nonneg, div_le_one (by positivity)]
              linarith

/-- Exponential convergence `alphaVec N t → alphaInf N` as `t → ∞` for every `N ≥ 2`. -/
theorem tendsto_alphaVec {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (alphaVec N) atTop (𝓝 (alphaInf N)) := by
  have hnorm_zero : Tendsto (fun t ↦ normSqVec (alphaInf N - alphaVec N t)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun t ↦ normSqVec_nonneg _) (normSqVec_alphaInf_sub_le hN)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : 0 < 1 - 1 / (3 * (N : ℝ)) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    have hlt : 1 - 1 / (3 * (N : ℝ)) < 1 := by
      linarith [show 0 < 1 / (3 * (N : ℝ)) by positivity]
    have hdiv_tend : Tendsto (fun t : ℕ ↦ t / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    have hpow : Tendsto (fun t : ℕ ↦ (1 - 1 / (3 * (N : ℝ))) ^ (t / 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt).comp hdiv_tend
    simpa using hpow.mul_const (normSqVec (alphaInf N))
  rw [tendsto_pi_nhds]
  intro i
  have hsq : Tendsto (fun t ↦ (alphaInf N i - alphaVec N t i) ^ 2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_zero
      (fun _ ↦ sq_nonneg _)
    intro t
    dsimp only
    rw [normSqVec_def]
    induction i using fin3_cases <;>
      · simp only [Pi.sub_apply]
        linarith [sq_nonneg (alphaInf N 0 - alphaVec N t 0),
          sq_nonneg (alphaInf N 1 - alphaVec N t 1), sq_nonneg (alphaInf N 2 - alphaVec N t 2)]
  have habs : Tendsto (fun t ↦ |alphaInf N i - alphaVec N t i|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using this
  have hsub : Tendsto (fun t ↦ alphaInf N i - alphaVec N t i) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  simpa [sub_sub_cancel] using (tendsto_const_nhds (x := alphaInf N i)).sub hsub

/-- Total internal probability weight $\sum_{v \in V(K_N)} \tilde{\nu}_t(v) > 0$ for all `N ≥ 2`
and `t ≥ 1`. -/
theorem sum_unnormProb_pos {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) {t : ℕ} (ht : 1 ≤ t) :
    0 < ∑ v : Fin N, unnormProb N uStar t v := by
  rw [sum_unnormProb_eq_normSqVec hN]
  have hdiff_lt : normSqVec (alphaInf N - alphaVec N t) < normSqVec (alphaInf N) := by
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hε0 : 0 ≤ (eps N) ^ 2 := sq_nonneg _
    have hε1 : (eps N) ^ 2 ≤ 1 := eps_sq_le_one hN
    have h1 : normSqVec (TMat (eps N) *ᵥ alphaInf N) < normSqVec (alphaInf N) := by
      have hdrop := normSqVec_sub_TMat_mulVec hε0 hε1 (alphaInf N)
      have hεpos : 0 < (eps N) ^ 2 := by rw [eps_sq (by omega)]; positivity
      have h2pos : 0 < 2 - (eps N) ^ 2 := by linarith
      have hx0 : (alphaInf N 0) ^ 2 = (N : ℝ) - 1 := by simp [Real.sq_sqrt hN1.le]
      have hterm1 : 0 < (eps N) ^ 2 * (2 - (eps N) ^ 2) * (alphaInf N 0) ^ 2 := by
        rw [hx0]; positivity
      have hterm2 : 0 ≤ (eps N) ^ 2 *
          (Real.sqrt ((eps N) ^ 2) * alphaInf N 1 +
            Real.sqrt (2 * (1 - (eps N) ^ 2)) * alphaInf N 2) ^ 2 := by positivity
      linarith
    have hpow_le : ∀ k : ℕ, ∀ y : Fin 3 → ℝ,
        normSqVec ((TMat (eps N) ^ k) *ᵥ y) ≤ normSqVec y := by
      intro k y
      induction k generalizing y with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec]
        exact (ih _).trans (normSqVec_TMat_mulVec_le hε1 y)
    rw [alphaInf_sub_alphaVec hN]
    have ht1 : t = (t - 1) + 1 := by omega
    rw [ht1, pow_succ, ← Matrix.mulVec_mulVec]
    exact (hpow_le (t - 1) _).trans_lt h1
  by_contra hle
  push Not at hle
  have hzero : normSqVec (alphaVec N t) = 0 := le_antisymm hle (normSqVec_nonneg _)
  have ha0 : alphaVec N t = 0 := by
    ext i
    rw [normSqVec_def] at hzero
    induction i using fin3_cases <;>
      · rw [Pi.zero_apply]
        nlinarith [sq_nonneg (alphaVec N t 0), sq_nonneg (alphaVec N t 1),
          sq_nonneg (alphaVec N t 2)]
  rw [ha0, sub_zero] at hdiff_lt
  exact lt_irrefl _ hdiff_lt

/-- Exact formula for `findingProb N uStar t uStar` in terms of `alphaVec N t`. -/
theorem findingProb_marked_eq {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ) :
    findingProb N uStar t uStar =
      (alphaVec N t 0) ^ 2 / normSqVec (alphaVec N t) := by
  rw [findingProb_def, unnormProb_marked_eq hN, sum_unnormProb_eq_normSqVec hN]

/-- Pointwise convergence $\lim_{t\to\infty} \Psi_t(a) = \Psi_\infty(a)$ for every dart
$a \in \tilde{A}$ and every $N \ge 2$. -/
theorem tendsto_walkState {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N)
    (a : (hedgehogGraph N).Dart) :
    Tendsto (fun t ↦ walkState N uStar t a) atTop (𝓝 (stationaryState uStar a)) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have ha_tend : Tendsto (fun t ↦ abcSeq N t 0) atTop (𝓝 1) := by
    have h0 := (tendsto_pi_nhds.mp (tendsto_alphaVec hN) 0).div_const (Real.sqrt ((N : ℝ) - 1))
    have hne : Real.sqrt ((N : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hN1).ne'
    simpa [alphaVec_zero, hne] using h0
  have hb_tend : Tendsto (fun t ↦ abcSeq N t 1) atTop (𝓝 (-1)) := by
    have h1 := (tendsto_pi_nhds.mp (tendsto_alphaVec hN) 1).div_const (Real.sqrt ((N : ℝ) - 1))
    have hne : Real.sqrt ((N : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hN1).ne'
    simpa [alphaVec_one, hne, neg_div] using h1
  have hc_tend : 3 ≤ N → Tendsto (fun t ↦ abcSeq N t 2) atTop (𝓝 0) := fun hN3 ↦ by
    have hN2gt : 0 < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    have hne : Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hN1 hN2gt)).ne'
    have h2 := (tendsto_pi_nhds.mp (tendsto_alphaVec hN) 2).div_const
      (Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2)))
    simpa [alphaVec_two, hne] using h2
  have hcoe : ∀ {f : ℕ → ℝ} {x : ℝ}, Tendsto f atTop (𝓝 x) →
      Tendsto (fun t ↦ (f t : ℂ)) atTop (𝓝 (x : ℂ)) :=
    fun h ↦ Complex.continuous_ofReal.continuousAt.tendsto.comp h
  rw [stationaryState_apply]
  by_cases h_int : a.fst.2 = 0 ∧ a.snd.2 = 0
  · rw [ite_eq_left h_int]
    have ha_int : isInternalDart a := (isInternalDart_iff _).mpr h_int
    rw [tendsto_congr (fun t ↦ walkState_internal hN uStar t ha_int)]
    by_cases hs : a.snd.1 = uStar
    · simp only [ite_eq_left hs]
      simpa [Complex.ofReal_one] using hcoe ha_tend
    · by_cases hf : a.fst.1 = uStar
      · simp only [ite_eq_right hs, ite_eq_left hf]
        simpa [Complex.ofReal_neg, Complex.ofReal_one] using hcoe hb_tend
      · simp only [ite_eq_right hs, ite_eq_right hf]
        have hfst_ne_snd : a.fst.1 ≠ a.snd.1 := fun h ↦
          a.fst_ne_snd (Prod.ext h (h_int.1.trans h_int.2.symm))
        have hN3 : 3 ≤ N := by
          have hcard : ({a.fst.1, a.snd.1, uStar} : Finset (Fin N)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair]
            · exact hs
            · simp [hfst_ne_snd, hf]
          have hle := Finset.card_le_univ ({a.fst.1, a.snd.1, uStar} : Finset (Fin N))
          simpa [Finset.card_fin, hcard] using hle
        simpa [Complex.ofReal_zero] using hcoe (hc_tend hN3)
  · rw [ite_eq_right h_int]
    by_cases h_in : a.fst.2 = a.snd.2 + 1
    · rw [ite_eq_left h_in]
      exact tendsto_const_nhds.congr (fun t ↦ (walkState_inward_tail hN uStar t h_in).symm)
    · rw [ite_eq_right h_in]
      have hadj := (hedgehogGraph_adj N a.fst a.snd).mp a.adj
      have hout : a.snd.2 = a.fst.2 + 1 := by
        rcases hadj with ⟨h1, h2, _⟩ | ⟨_, h | h⟩
        · exact absurd ⟨h1, h2⟩ h_int
        · exact absurd h h_in
        · exact h
      have hbase : ∀ v : Fin N, Tendsto (fun t ↦ walkState N uStar t
          ⟨((v, 0), (v, 1)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩)
          atTop (𝓝 (-1 : ℂ)) := by
        intro v
        have hev : (fun t ↦ walkState N uStar (t + 1)
            ⟨((v, 0), (v, 1)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩) =
            fun t ↦ if v = uStar then
              -(-1 + (2 / (N : ℂ)) * (1 + ((N : ℂ) - 1) * (abcSeq N t 0 : ℂ)))
            else
              -1 + (2 / (N : ℂ)) *
                (1 + (abcSeq N t 1 : ℂ) + ((N : ℂ) - 2) * (abcSeq N t 2 : ℂ)) := by
          ext t
          have hdeg := degree_hedgehogGraph_base (by omega : 0 < N) v
          have hsum : (∑ b ∈ incomingDarts N (v, 0), walkState N uStar t b) =
              1 + ∑ w ∈ (Finset.univ.erase v).attach,
                walkState N uStar t (internalDart N (Finset.ne_of_mem_erase w.2)) := by
            rw [sum_incomingDarts_base]
            congr 1
            exact walkState_inward_tail hN uStar t rfl
          rw [walkState_succ, walkStep_apply, hdeg, hsum]
          have hsymm_tail : walkState N uStar t
              (⟨((v, 0), (v, 1)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩ :
                (hedgehogGraph N).Dart).symm = 1 :=
            walkState_inward_tail hN uStar t rfl
          rw [hsymm_tail]
          by_cases hv : v = uStar
          · have hpair : ((v, 0) : Fin N × ℕ) = (uStar, 0) := by simp [hv]
            have hterm : ∀ w : {x // x ∈ Finset.univ.erase v},
                walkState N uStar t (internalDart N (Finset.ne_of_mem_erase w.2)) =
                  (abcSeq N t 0 : ℂ) := fun w ↦ by
              rw [walkState_internal hN uStar t ((isInternalDart_iff _).mpr ⟨by simp, by simp⟩)]
              simp [hv]
            simp_rw [hterm, Finset.sum_const, Finset.card_attach,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            rw [ite_eq_left hpair, ite_eq_left hv]
            ring
          · have hpair : ((v, 0) : Fin N × ℕ) ≠ (uStar, 0) := fun h ↦ hv (congrArg Prod.fst h)
            have hterm : ∀ w : {x // x ∈ Finset.univ.erase v},
                walkState N uStar t (internalDart N (Finset.ne_of_mem_erase w.2)) =
                  if w.1 = uStar then (abcSeq N t 1 : ℂ) else (abcSeq N t 2 : ℂ) := fun w ↦ by
              rw [walkState_internal hN uStar t ((isInternalDart_iff _).mpr ⟨by simp, by simp⟩)]
              simp [hv]
            simp_rw [hterm]
            rw [sum_internal_erase_eq hN hv, ite_eq_right hpair, ite_eq_right hv, one_mul]
            ring
        rw [← tendsto_add_atTop_iff_nat 1, hev]
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        by_cases hv : v = uStar
        · simp only [ite_eq_left hv]
          have ht1 : Tendsto (fun t ↦
              -(-1 + (2 / (N : ℂ)) * (1 + ((N : ℂ) - 1) * (abcSeq N t 0 : ℂ))))
              atTop (𝓝 (-(-1 + (2 / (N : ℂ)) * (1 + ((N : ℂ) - 1) * (1 : ℂ))))) := by
            refine Tendsto.neg (Tendsto.add tendsto_const_nhds (Tendsto.mul tendsto_const_nhds
              (Tendsto.add tendsto_const_nhds (Tendsto.mul tendsto_const_nhds
                (by simpa [Complex.ofReal_one] using hcoe ha_tend)))))
          convert ht1 using 2
          field_simp
          ring
        · simp only [ite_eq_right hv]
          by_cases hN2 : N = 2
          · subst hN2
            have ht2 : Tendsto (fun t ↦ -1 + (2 / (2 : ℂ)) *
                (1 + (abcSeq 2 t 1 : ℂ) + ((2 : ℂ) - 2) * (abcSeq 2 t 2 : ℂ)))
                atTop (𝓝 (-1 + (2 / (2 : ℂ)) * (1 + (-1 : ℂ) + 0))) := by
              have hzero : ∀ t, ((2 : ℂ) - 2) * (abcSeq 2 t 2 : ℂ) = 0 := fun _ ↦ by ring
              simp_rw [hzero]
              exact Tendsto.add tendsto_const_nhds (Tendsto.mul tendsto_const_nhds
                (Tendsto.add (Tendsto.add tendsto_const_nhds
                  (by simpa [Complex.ofReal_neg, Complex.ofReal_one] using hcoe hb_tend))
                  tendsto_const_nhds))
            convert ht2 using 2
            norm_num
          · have hN3 : 3 ≤ N := by omega
            have ht2 : Tendsto (fun t ↦ -1 + (2 / (N : ℂ)) *
                (1 + (abcSeq N t 1 : ℂ) + ((N : ℂ) - 2) * (abcSeq N t 2 : ℂ)))
                atTop (𝓝 (-1 + (2 / (N : ℂ)) *
                  (1 + (-1 : ℂ) + ((N : ℂ) - 2) * (0 : ℂ)))) :=
              Tendsto.add tendsto_const_nhds (Tendsto.mul tendsto_const_nhds
                (Tendsto.add (Tendsto.add tendsto_const_nhds
                  (by simpa [Complex.ofReal_neg, Complex.ofReal_one] using hcoe hb_tend))
                  (Tendsto.mul tendsto_const_nhds
                    (by simpa [Complex.ofReal_zero] using hcoe (hc_tend hN3)))))
            convert ht2 using 2
            ring
      have hshift : ∀ k : ℕ, ∀ v : Fin N, Tendsto (fun t ↦ walkState N uStar t
          ⟨((v, k), (v, k + 1)), (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩)
          atTop (𝓝 (-1 : ℂ)) := by
        intro k v
        induction k with
        | zero => exact hbase v
        | succ k ih =>
          have hstep : ∀ t, walkState N uStar (t + 1)
              ⟨((v, k + 1), (v, k + 2)),
                (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩ =
              walkState N uStar t
                ⟨((v, k), (v, k + 1)),
                  (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩ := by
            intro t
            have hdeg := degree_hedgehogGraph_tail N v k
            have hne : ((v, k + 1) : Fin N × ℕ) ≠ (uStar, 0) := by
              intro h; have := congrArg Prod.snd h; simp at this
            have hpair : (⟨((v, k), (v, k + 1)),
                  (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩ :
                  (hedgehogGraph N).Dart) ≠
                ⟨((v, k + 2), (v, k + 1)),
                  (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩ := by
              intro h; have := congrArg (fun d : (hedgehogGraph N).Dart ↦ d.fst.2) h; simp at this
            rw [walkState_succ, walkStep_apply, ite_eq_right hne, one_mul,
              hdeg, incomingDarts_tail_eq v k, Finset.sum_pair hpair]
            simp only [SimpleGraph.Dart.symm_mk, Prod.swap_prod_mk, Nat.cast_ofNat,
              div_self (two_ne_zero' ℂ), one_mul]
            ring
          rw [← tendsto_add_atTop_iff_nat 1]
          simpa [hstep] using ih
      have ha1 : a.snd.1 = a.fst.1 := by
        rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, _⟩
        · exact absurd ⟨h1, h2⟩ h_int
        · exact h1.symm
      have ha_eq : a = ⟨((a.fst.1, a.fst.2), (a.fst.1, a.fst.2 + 1)),
          (hedgehogGraph_adj N _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext ha1 hout))
      rw [ha_eq]
      exact hshift a.fst.2 a.fst.1

/-- For every $N \ge 2$ and every marked vertex $u_*$, the normalized finding probability
$\nu_t(u_*)$ converges to $1/2$ as $t \to \infty$. -/
theorem tendsto_findingProb_marked {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) :
    Tendsto (fun t ↦ findingProb N uStar t uStar) atTop (𝓝 (1 / 2)) := by
  have heq : (fun t ↦ findingProb N uStar t uStar) =
      fun t ↦ (alphaVec N t 0) ^ 2 / normSqVec (alphaVec N t) := by
    ext t; exact findingProb_marked_eq hN uStar t
  rw [heq]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlim0 : Tendsto (fun t ↦ (alphaVec N t 0) ^ 2) atTop (𝓝 ((N : ℝ) - 1)) := by
    have h := (tendsto_pi_nhds.mp (tendsto_alphaVec hN) 0).pow 2
    simpa [alphaInf_zero, Real.sq_sqrt hN1.le] using h
  have hlim_den : Tendsto (fun t ↦ normSqVec (alphaVec N t)) atTop (𝓝 (2 * ((N : ℝ) - 1))) := by
    have h0 := (tendsto_pi_nhds.mp (tendsto_alphaVec hN) 0).pow 2
    have h1 := (tendsto_pi_nhds.mp (tendsto_alphaVec hN) 1).pow 2
    have h2 := (tendsto_pi_nhds.mp (tendsto_alphaVec hN) 2).pow 2
    simp_rw [normSqVec_def]
    have hsum := (h0.add h1).add h2
    simpa [alphaInf_zero, alphaInf_one, alphaInf_two, Real.sq_sqrt hN1.le, two_mul] using hsum
  have hden0 : (2 * ((N : ℝ) - 1)) ≠ 0 := by linarith
  have hdiv := hlim0.div hlim_den hden0
  have hhalf : ((N : ℝ) - 1) / (2 * ((N : ℝ) - 1)) = 1 / 2 := by
    have : (N : ℝ) - 1 ≠ 0 := hN1.ne'
    field_simp
  rwa [hhalf] at hdiv

/-- For every $N \ge 2$, the limiting finding probability at the marked vertex is identically
$\mu_N(u_*) = 1/2$. -/
theorem limitDist_eq_half {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) :
    limitDist N uStar uStar = 1 / 2 := by
  rw [limitDist_def]
  exact (tendsto_findingProb_marked hN uStar).limUnder_eq

/-- For any family of marked vertices $u_*(N) \in V(K_N)$, the stationary finding probability
satisfies $\lim_{N\to\infty} \mu_N(u_*(N)) = 1/2$. -/
theorem tendsto_limitDist_marked (uStar : (N : ℕ) → 2 ≤ N → Fin N) :
    Tendsto (fun N ↦ if h : 2 ≤ N then limitDist N (uStar N h) (uStar N h) else 0)
      atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [dite_eq_left hN, limitDist_eq_half hN (uStar N hN)]

/-- Existence and minimality specification of the internal $\ell^2$-mixing time $t_N(\theta)$ for
every $N \ge 2$ and $\theta \in \mathbb{R}$. -/
theorem mixingTime_spec {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (θ : ℝ) :
    0 < mixingTime N uStar θ ∧
    (∀ t : ℕ, mixingTime N uStar θ < t →
      internalNorm N (stationaryState uStar - walkState N uStar t) < Real.exp (-θ)) ∧
    ∀ s : ℕ, 0 < s →
      (∀ t : ℕ, s < t →
        internalNorm N (stationaryState uStar - walkState N uStar t) < Real.exp (-θ)) →
      mixingTime N uStar θ ≤ s := by
  let S : Set ℕ := {s : ℕ | 0 < s ∧
    ∀ t : ℕ, s < t → internalNorm N (stationaryState uStar - walkState N uStar t) < Real.exp (-θ)}
  have hnorm_tend : Tendsto
      (fun t ↦ internalNorm N (stationaryState uStar - walkState N uStar t)) atTop (𝓝 0) := by
    have hsq : Tendsto
        (fun t ↦ internalNormSq N (stationaryState uStar - walkState N uStar t)) atTop (𝓝 0) := by
      simp_rw [internalNormSq_diff_eq hN uStar]
      have hsub : Tendsto (fun t ↦ alphaInf N - alphaVec N t) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := alphaInf N)).sub (tendsto_alphaVec hN)
      have h0 := ((tendsto_pi_nhds.mp hsub) 0).pow 2
      have h1 := ((tendsto_pi_nhds.mp hsub) 1).pow 2
      have h2 := ((tendsto_pi_nhds.mp hsub) 2).pow 2
      simp_rw [normSqVec_def]
      simpa using (h0.add h1).add h2
    simp only [internalNorm_def]
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  have hS_ne : S.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
      (hnorm_tend.eventually_lt_const (Real.exp_pos (-θ)))
    refine ⟨max s₀ 1, lt_max_iff.mpr (Or.inr zero_lt_one), fun t ht ↦ ?_⟩
    exact hs₀ t (le_trans (le_max_left _ _) ht.le)
  have hmem : mixingTime N uStar θ ∈ S := by
    rw [mixingTime_def]
    exact Nat.sInf_mem hS_ne
  refine ⟨hmem.1, hmem.2, fun s hs1 hs2 ↦ ?_⟩
  rw [mixingTime_def]
  exact Nat.sInf_le ⟨hs1, hs2⟩

end Papers.arxiv_2207_10633
