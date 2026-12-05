module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09852.DeltaVanishing

import Mathlib.Tactic.FinCases

/-!
# Second Collision Family, Unexplained Word Collisions, and Completeness Question

This module formalizes under standard Lean axioms the second infinite family of $(1, 2)$-entry
collisions (Theorem 3.2), counterexamples to the published *Algebraic Combinatorics* `barWord4`
variant (Footnote 1), the non-coverage example for $M_q(\cdot)_{12}$, the single-step collision
equivalence relation, a length-$12$ two-step collision witness, and the open completeness question
from Section 3.2 of Sébastien Labbé, Mélodie Lapointe, and Wolfgang Steiner, *A $q$-analog of the
Markoff injectivity conjecture holds* (`arXiv:2212.09852v4`,
`qmarkoff.tex`, lines 663–673, 786–814).

## Main declarations

- **Counterexamples to the published `barWord4` variant (Footnote 1)**:
  `not_laurentWordMatrix12_identity2_barWord4`, `not_laurentMu12_identity2_barWord4`.
- **Second collision family under `hatWord4` (Theorem 3.2)**: `qWordMatrix_identity2`,
  `qMu_identity2`, `laurentWordMatrix12_identity2`, `polyWordMatrix_identity2`,
  `laurentMu12_identity2`, `polyMu12_identity2`, `identity2_witness_nontrivial`.
- **Unexplained $M_q(\cdot)_{12}$ collision witness**:
  `laurentWordMatrix12_collision_not_identity1_or_identity2`, showing that
  $x = \mathtt{110000011}$ and $y = \mathtt{100010001}$ satisfy $M_q(x)_{12} = M_q(y)_{12}$ while
  belonging neither to Equation `\label{e:identityM1}` nor to Equation `\label{e:identityM2}`
  (under either `hatWord4` or `barWord4`).
- **Single-step collision relation, chained witness, and completeness question**:
  `IsMuQ12StepPair`, `IsMuQ12StepPair.symm`, `laurentMu12_eq_of_isMuQ12StepPair`,
  `laurentMu12_eq_of_eqvGen_isMuQ12StepPair`, `two_step_muQ12_collision_witness`,
  `MuQ12CollisionCompletenessQuestion`.

## Source correspondence

Anchored to `qmarkoff.tex`, Subsection 3.2 (`arXiv:2212.09852v4`,
lines 663–673, 786–814):
- Theorem 3.2 (`\label{t:identity2}`, Eqs. `\label{e:identityM2}` and `\label{e:identitymu2}`,
  lines 667–673; proof lines 786–799) is stated in `arXiv:2212.09852v4` with `hatWord4`
  ($\widehat{v}$, defined on line 663). Footnote 1 (line 668) notes that the published *Algebraic
  Combinatorics* version erroneously stated Theorem 3.2 with `barWord4` ($\overline{v}$), which is
  verified on $w = \mathtt{0}$, $v = \mathtt{02}$, $k = m = n = 0$ by
  `not_laurentWordMatrix12_identity2_barWord4` and `not_laurentMu12_identity2_barWord4`.
- Minor proof-text slips in the proof of Theorem 3.2 (`v4`): line 788 writes
  $\varphi_w(\overline{v})$ where $\varphi_w(\widehat{v})$ is intended (as on line 695), and lines
  794 and 798 write $\eta_{\mathtt{0}\sigma(w)\mathtt{1}}$ where
  $\varphi_{\mathtt{0}\sigma(w)\mathtt{1}}$ is intended (with the `_{12}` subscript also omitted on
  line 794).
- Unexplained $M_q(\cdot)_{12}$-collision example $\mathtt{110000011}, \mathtt{100010001}$
  (lines 801–807).
- Open completeness question for $\mu_q(\cdot)_{12}$ (Question 3.5, lines 810–814).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Counterexamples to the Published `barWord4` Variant -/

private def stepWord1 (b : Bool) (p : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if b then (p.1 + p.2.2.1, p.2.1 + p.2.2.2, p.2.2.1, p.2.2.2)
  else (p.1, p.2.1, p.1 + p.2.2.1, p.2.1 + p.2.2.2)

private def wordMat1 (w : List Bool) : ℤ × ℤ × ℤ × ℤ := w.foldr stepWord1 (1, 0, 0, 1)

private lemma qWordMatrix_one_eq (w : List Bool) :
    qWordMatrix (1 : ℤ) w =
      Matrix.of ![![(wordMat1 w).1, (wordMat1 w).2.1],
        ![(wordMat1 w).2.2.1, (wordMat1 w).2.2.2]] := by
  induction w with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [wordMat1]
  | cons b w ih =>
    rw [qWordMatrix_cons, ih]
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [wordMat1, stepWord1, Matrix.mul_apply, Fin.sum_univ_two]

private def sigmaLocal (w : List Bool) : List Bool :=
  w.flatMap fun b ↦ cond b [true, true, false, false] [true, false]

private lemma sigmaWord_eq_sigmaLocal (w : List Bool) : sigmaWord w = sigmaLocal w := by
  induction w with
  | nil => simp [sigmaLocal]
  | cons b w ih => simp [sigmaLocal, ih]

/-- Counterexample showing that the published *Algebraic Combinatorics* `barWord4` variant
$M_q(\mathtt{1} \varphi_w(v) w \mathtt{1})_{12} =
M_q(\mathtt{1} \varphi_w(\overline{v}) w \mathtt{1})_{12}$ fails on $w = \mathtt{0}$ and
$v = \mathtt{02}$. -/
theorem not_laurentWordMatrix12_identity2_barWord4 :
    laurentWordMatrix12 ([true] ++ phiWord [false] [0, 2] ++ [false] ++ [true]) ≠
      laurentWordMatrix12 ([true] ++ phiWord [false] (barWord4 [0, 2]) ++ [false] ++ [true]) := by
  rw [ne_eq, laurentWordMatrix12_eq_iff_polyWordMatrix_eq]
  intro h
  have hev := congrArg (Polynomial.eval 1) h
  rw [eval_polyWordMatrix, eval_polyWordMatrix, qWordMatrix_one_eq, qWordMatrix_one_eq] at hev
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, barWord4_cons,
    barWord4_nil, barFin4_zero, barFin4_two, phiWord_cons, phiWord_nil, phiGen_zero, phiGen_one,
    phiGen_two, phiGen_three, barWord_cons, barWord_nil, Bool.not_false, List.nil_append,
    List.cons_append, List.append_nil] at hev
  exact absurd hev (by decide)

/-- Counterexample showing that the published *Algebraic Combinatorics* `barWord4` variant
$\mu_q(\mathtt{0} \psi_w(v) w \mathtt{1})_{12} =
\mu_q(\mathtt{0} \psi_w(\overline{v}) w \mathtt{1})_{12}$ fails on $w = \mathtt{0}$ and
$v = \mathtt{02}$. -/
theorem not_laurentMu12_identity2_barWord4 :
    laurentMu12 ([false] ++ psiWord [false] [0, 2] ++ [false] ++ [true]) ≠
      laurentMu12 ([false] ++ psiWord [false] (barWord4 [0, 2]) ++ [false] ++ [true]) := by
  rw [ne_eq, laurentMu12_eq_iff_polyMu12_eq]
  intro h
  have hev := congrArg (Polynomial.eval 1) h
  rw [eval_one_polyMu12, eval_one_polyMu12, qMu_eq_qWordMatrix_sigmaWord,
    qMu_eq_qWordMatrix_sigmaWord, sigmaWord_eq_sigmaLocal, sigmaWord_eq_sigmaLocal,
    qWordMatrix_one_eq, qWordMatrix_one_eq] at hev
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, barWord4_cons,
    barWord4_nil, barFin4_zero, barFin4_two, psiWord_cons, psiWord_nil, psiGen_zero, psiGen_one,
    psiGen_two, psiGen_three, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.append_nil] at hev
  exact absurd hev (by decide)

/-! ### 2. Second Collision Family under `hatWord4` -/

section SecondFamilyCommRing

variable {R : Type*} [CommRing R]

private lemma qWordMatrix_phiWord_hatWord4_01 (q : R) (w : List Bool) (v : List (Fin 4)) :
    qWordMatrix q ([true] ++ phiWord w v ++ w ++ [true]) 0 1 =
      qWordMatrix q ([true] ++ phiWord w (hatWord4 v) ++ w ++ [true]) 0 1 := by
  have h0 := deltaGen_eq_zero_of_isAlternating0123 q w (isAlternating0123_tauWord v)
  rw [deltaGen_def, sub_eq_zero] at h0
  rwa [phiWord_eq_etaWord_tauWord,
    show [true] ++ phiWord w (hatWord4 v) ++ w ++ [true] =
      [true] ++ w ++ etaPrimeWord w (barWord4 (tauWord v)) ++ [true] by
        calc [true] ++ phiWord w (hatWord4 v) ++ w ++ [true]
            = [true] ++ (phiWord w (hatWord4 v) ++ w) ++ [true] := by simp [List.append_assoc]
          _ = _ := by rw [phiWord_hatWord4_append_eq]; simp [List.append_assoc]]

/-- Second family of $(1, 2)$-entry identities over any commutative ring $R$:
$M_q(\mathtt{0}^k \mathtt{1} \varphi_w(v) w \mathtt{1} \mathtt{0}^m)_{12} =
M_q(\mathtt{0}^k \mathtt{1} \varphi_w(\widehat{v}) w \mathtt{1} \mathtt{0}^n)_{12}$. -/
theorem qWordMatrix_identity2 (q : R) (w : List Bool) (v : List (Fin 4)) (k m n : ℕ) :
    qWordMatrix q
        (List.replicate k false ++ [true] ++ phiWord w v ++ w ++ [true] ++
          List.replicate m false) 0 1 =
      qWordMatrix q
        (List.replicate k false ++ [true] ++ phiWord w (hatWord4 v) ++ w ++ [true] ++
          List.replicate n false) 0 1 := by
  rw [show List.replicate k false ++ [true] ++ phiWord w v ++ w ++ [true] ++
        List.replicate m false =
      List.replicate k false ++ ([true] ++ phiWord w v ++ w ++ [true]) ++ List.replicate m false by
        simp [List.append_assoc],
    show List.replicate k false ++ [true] ++ phiWord w (hatWord4 v) ++ w ++ [true] ++
        List.replicate n false =
      List.replicate k false ++ ([true] ++ phiWord w (hatWord4 v) ++ w ++ [true]) ++
        List.replicate n false by simp [List.append_assoc],
    qWordMatrix_replicate_false_mul_12, qWordMatrix_replicate_false_mul_12,
    qWordMatrix_phiWord_hatWord4_01]

/-- Second family of $q$-Markoff $(1, 2)$-entry identities over any commutative ring $R$:
$\mu_q(\mathtt{0} \psi_w(v) w \mathtt{1})_{12} =
\mu_q(\mathtt{0} \psi_w(\widehat{v}) w \mathtt{1})_{12}$. -/
theorem qMu_identity2 (q : R) (w : List Bool) (v : List (Fin 4)) :
    qMu q ([false] ++ psiWord w v ++ w ++ [true]) 0 1 =
      qMu q ([false] ++ psiWord w (hatWord4 v) ++ w ++ [true]) 0 1 := by
  rw [qMu_eq_qWordMatrix_sigmaWord, qMu_eq_qWordMatrix_sigmaWord]
  have hfmt (u : List (Fin 4)) :
      sigmaWord ([false] ++ psiWord w u ++ w ++ [true]) =
        List.replicate 0 false ++ [true] ++
          phiWord ([false] ++ sigmaWord w ++ [true]) u ++ ([false] ++ sigmaWord w ++ [true]) ++
          [true] ++ List.replicate 2 false := by
    calc sigmaWord ([false] ++ psiWord w u ++ w ++ [true])
        = [true] ++ ([false] ++ sigmaWord (psiWord w u ++ w) ++ [true]) ++
            [true, false, false] := by simp [List.append_assoc]
      _ = _ := by rw [false_sigmaWord_psiWord_append_true]; simp [List.append_assoc]
  rw [hfmt v, hfmt (hatWord4 v)]
  exact qWordMatrix_identity2 q ([false] ++ sigmaWord w ++ [true]) v 0 2 2

end SecondFamilyCommRing

/-- Second family of Laurent $(1, 2)$-entry identities in $\mathbb{Z}[q^{\pm 1}]$. -/
theorem laurentWordMatrix12_identity2 (w : List Bool) (v : List (Fin 4)) (k m n : ℕ) :
    laurentWordMatrix12
        (List.replicate k false ++ [true] ++ phiWord w v ++ w ++ [true] ++ List.replicate m false) =
      laurentWordMatrix12
        (List.replicate k false ++ [true] ++ phiWord w (hatWord4 v) ++ w ++ [true] ++
          List.replicate n false) := by
  rw [laurentWordMatrix12_def, laurentWordMatrix12_def, laurentWordMatrix_def,
    laurentWordMatrix_def]
  exact qWordMatrix_identity2 _ w v k m n

/-- Second family of polynomial $(1, 2)$-entry identities in $\mathbb{Z}[X]$. -/
theorem polyWordMatrix_identity2 (w : List Bool) (v : List (Fin 4)) (k m n : ℕ) :
    polyWordMatrix
        (List.replicate k false ++ [true] ++ phiWord w v ++ w ++ [true] ++
          List.replicate m false) 0 1 =
      polyWordMatrix
        (List.replicate k false ++ [true] ++ phiWord w (hatWord4 v) ++ w ++ [true] ++
          List.replicate n false) 0 1 := by
  rw [polyWordMatrix_def, polyWordMatrix_def]
  exact qWordMatrix_identity2 _ w v k m n

/-- Second family of Laurent $q$-Markoff identities in $\mathbb{Z}[q^{\pm 1}]$. -/
theorem laurentMu12_identity2 (w : List Bool) (v : List (Fin 4)) :
    laurentMu12 ([false] ++ psiWord w v ++ w ++ [true]) =
      laurentMu12 ([false] ++ psiWord w (hatWord4 v) ++ w ++ [true]) := by
  rw [laurentMu12_def, laurentMu12_def, laurentMu_def, laurentMu_def]
  exact qMu_identity2 _ w v

/-- Second family of polynomial $q$-Markoff identities in $\mathbb{Z}[X]$. -/
theorem polyMu12_identity2 (w : List Bool) (v : List (Fin 4)) :
    polyMu12 ([false] ++ psiWord w v ++ w ++ [true]) =
      polyMu12 ([false] ++ psiWord w (hatWord4 v) ++ w ++ [true]) := by
  rw [polyMu12_def, polyMu12_def, polyMu_def, polyMu_def]
  exact qMu_identity2 _ w v

/-- Concrete collision witness under `hatWord4` on $w = \mathtt{01}$ and $v = \mathtt{02}$
producing distinct words with identical $\mu_q(\cdot)_{12}$ that are not inner-word reversals of
one another. -/
theorem identity2_witness_nontrivial :
    let x := [false] ++ psiWord [false, true] [0, 2] ++ [false, true] ++ [true]
    let y := [false] ++ psiWord [false, true] (hatWord4 [0, 2]) ++ [false, true] ++ [true]
    x ≠ y ∧ laurentMu12 x = laurentMu12 y ∧
      ∀ u : List Bool, x = [false] ++ u ++ [true] → y ≠ [false] ++ u.reverse ++ [true] := by
  refine ⟨by simp, laurentMu12_identity2 [false, true] [0, 2], fun u hx ↦ ?_⟩
  have htail : (psiWord [false, true] [0, 2] ++ [false, true]) ++ [true] = u ++ [true] := by
    simpa [List.append_assoc] using hx
  cases List.append_inj_left' htail rfl
  simp

/-! ### 3. Colliding Pair Outside Both $M_q(\cdot)_{12}$ Identity Families -/

private lemma not_identity2_example_of_inv {inv : List (Fin 4) → List (Fin 4)}
    (hinv : inv [] = []) :
    ¬ ∃ (w : List Bool) (v : List (Fin 4)) (k m n : ℕ),
      [true, true, false, false, false, false, false, true, true] =
        List.replicate k false ++ [true] ++ phiWord w v ++ w ++ [true] ++ List.replicate m false ∧
      [true, false, false, false, true, false, false, false, true] =
        List.replicate k false ++ [true] ++ phiWord w (inv v) ++ w ++ [true] ++
          List.replicate n false := by
  rintro ⟨w, v, k, m, n, hx, hy⟩
  have hm : m = 0 := by
    cases m with
    | zero => rfl
    | succ m' =>
      have hrev := congrArg List.reverse hx
      simp only [List.reverse_append, List.reverse_replicate] at hrev
      simp [List.replicate_succ] at hrev
  have hn : n = 0 := by
    cases n with
    | zero => rfl
    | succ n' =>
      have hrev := congrArg List.reverse hy
      simp only [List.reverse_append, List.reverse_replicate] at hrev
      simp [List.replicate_succ] at hrev
  subst hm hn
  cases v with
  | nil =>
    simp only [phiWord_nil, hinv, List.append_nil] at hx hy
    exact absurd (hx.trans hy.symm) (by decide)
  | cons a v' =>
    have hlen := congrArg List.length hx
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      phiWord_cons, length_phiGen, length_phiWord] at hlen
    omega

/-- The colliding pair $x = \mathtt{110000011}$ and $y = \mathtt{100010001}$ satisfies
$M_q(x)_{12} = M_q(y)_{12}$ while belonging neither to the first collision family
$(\mathtt{0}^k \mathtt{1} w \mathtt{1} \mathtt{0}^m,
\mathtt{0}^k \mathtt{1} \overline{w} \mathtt{1} \mathtt{0}^n)$ nor to the second collision family
$(\mathtt{0}^k \mathtt{1} \varphi_w(v) w \mathtt{1} \mathtt{0}^m,
\mathtt{0}^k \mathtt{1} \varphi_w(\iota(v)) w \mathtt{1} \mathtt{0}^n)$ under either
$\iota = \widehat{\cdot}$ (`hatWord4`) or $\iota = \overline{\cdot}$ (`barWord4`). -/
theorem laurentWordMatrix12_collision_not_identity1_or_identity2 :
    let x := [true, true, false, false, false, false, false, true, true]
    let y := [true, false, false, false, true, false, false, false, true]
    x ≠ y ∧
    laurentWordMatrix12 x = laurentWordMatrix12 y ∧
    (¬ ∃ (w : List Bool) (k m n : ℕ),
        x = List.replicate k false ++ [true] ++ w ++ [true] ++ List.replicate m false ∧
        y = List.replicate k false ++ [true] ++ barWord w ++ [true] ++ List.replicate n false) ∧
    (¬ ∃ (w : List Bool) (v : List (Fin 4)) (k m n : ℕ),
        x = List.replicate k false ++ [true] ++ phiWord w v ++ w ++ [true] ++
          List.replicate m false ∧
        y = List.replicate k false ++ [true] ++ phiWord w (hatWord4 v) ++ w ++ [true] ++
          List.replicate n false) ∧
    (¬ ∃ (w : List Bool) (v : List (Fin 4)) (k m n : ℕ),
        x = List.replicate k false ++ [true] ++ phiWord w v ++ w ++ [true] ++
          List.replicate m false ∧
        y = List.replicate k false ++ [true] ++ phiWord w (barWord4 v) ++ w ++ [true] ++
          List.replicate n false) := by
  refine ⟨by decide, laurentWordMatrix12_example_eq, ?_,
    not_identity2_example_of_inv hatWord4_nil, not_identity2_example_of_inv barWord4_nil⟩
  rintro ⟨w, k, m, n, hx, hy⟩
  have hk : k = 0 := by
    cases k with
    | zero => rfl
    | succ k' => simp [List.replicate_succ] at hx
  have hm : m = 0 := by
    cases m with
    | zero => rfl
    | succ m' =>
      have hrev := congrArg List.reverse hx
      simp only [List.reverse_append, List.reverse_replicate] at hrev
      simp [List.replicate_succ] at hrev
  have hn : n = 0 := by
    cases n with
    | zero => rfl
    | succ n' =>
      have hrev := congrArg List.reverse hy
      simp only [List.reverse_append, List.reverse_replicate] at hrev
      simp [List.replicate_succ] at hrev
  subst hk hm hn
  simp only [List.replicate_zero, List.nil_append, List.append_nil, List.cons_append] at hx hy
  have hw : [true, false, false, false, false, false, true] = w :=
    List.append_inj_left' (List.cons.inj hx).2 rfl
  have hbw : [false, false, false, true, false, false, false] = barWord w :=
    List.append_inj_left' (List.cons.inj hy).2 rfl
  rw [← hw] at hbw
  simp at hbw

/-! ### 4. Single-Step Collision Relation, Chained Witness, and Completeness Question -/

/-- Symmetric single-step collision relation on binary words generated by inner-word reversal
$(\mathtt{0} w \mathtt{1}, \mathtt{0} \widetilde{w} \mathtt{1})$ and four-letter substitution
$(\mathtt{0} \psi_w(v) w \mathtt{1}, \mathtt{0} \psi_w(\widehat{v}) w \mathtt{1})$. -/
def IsMuQ12StepPair (x y : List Bool) : Prop :=
  (∃ w : List Bool, x = false :: w ++ [true] ∧ y = false :: w.reverse ++ [true]) ∨
    (∃ (w : List Bool) (v : List (Fin 4)),
      x = [false] ++ psiWord w v ++ w ++ [true] ∧
        y = [false] ++ psiWord w (hatWord4 v) ++ w ++ [true])

theorem isMuQ12StepPair_def (x y : List Bool) :
    IsMuQ12StepPair x y =
      ((∃ w : List Bool, x = false :: w ++ [true] ∧ y = false :: w.reverse ++ [true]) ∨
        (∃ (w : List Bool) (v : List (Fin 4)),
          x = [false] ++ psiWord w v ++ w ++ [true] ∧
            y = [false] ++ psiWord w (hatWord4 v) ++ w ++ [true])) := by rfl

@[simp, grind =] theorem isMuQ12StepPair_iff {x y : List Bool} :
    IsMuQ12StepPair x y ↔
      (∃ w : List Bool, x = false :: w ++ [true] ∧ y = false :: w.reverse ++ [true]) ∨
        (∃ (w : List Bool) (v : List (Fin 4)),
          x = [false] ++ psiWord w v ++ w ++ [true] ∧
            y = [false] ++ psiWord w (hatWord4 v) ++ w ++ [true]) := by rfl

/-- Symmetry of the single-step collision relation `IsMuQ12StepPair`. -/
theorem IsMuQ12StepPair.symm {x y : List Bool} (h : IsMuQ12StepPair x y) :
    IsMuQ12StepPair y x := by
  rcases h with ⟨w, rfl, rfl⟩ | ⟨w, v, rfl, rfl⟩
  · exact Or.inl ⟨w.reverse, rfl, by simp⟩
  · exact Or.inr ⟨w, hatWord4 v, rfl, by simp⟩

/-- Every single-step pair preserves `laurentMu12`. -/
theorem laurentMu12_eq_of_isMuQ12StepPair {x y : List Bool} (h : IsMuQ12StepPair x y) :
    laurentMu12 x = laurentMu12 y := by
  rcases h with ⟨w, rfl, rfl⟩ | ⟨w, v, rfl, rfl⟩
  · exact laurentMu12_identity1 w
  · exact laurentMu12_identity2 w v

/-- Every pair in the equivalence closure `Relation.EqvGen IsMuQ12StepPair` has equal
`laurentMu12`. -/
theorem laurentMu12_eq_of_eqvGen_isMuQ12StepPair {x y : List Bool}
    (h : Relation.EqvGen IsMuQ12StepPair x y) : laurentMu12 x = laurentMu12 y := by
  induction h with
  | rel _ _ hstep => exact laurentMu12_eq_of_isMuQ12StepPair hstep
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma getElem?_ten_of_eq_psiWord {t w : List Bool} (u : List (Fin 4)) (hw : w ≠ [])
    (ht_len : t.length = 12) (heq : t = [false] ++ psiWord w u ++ w ++ [true]) :
    t[10]? = some (w.getLast hw) := by
  have hw_sp : w.dropLast ++ [w.getLast hw] = w := List.dropLast_append_getLast hw
  have hfmt : [false] ++ psiWord w u ++ w ++ [true] =
      ([false] ++ psiWord w u ++ w.dropLast) ++ [w.getLast hw, true] := by
    calc [false] ++ psiWord w u ++ w ++ [true]
        = [false] ++ psiWord w u ++ (w.dropLast ++ [w.getLast hw]) ++ [true] := by
            congr 1; congr 1; exact hw_sp.symm
      _ = _ := by simp [List.append_assoc]
  have hpref : ([false] ++ psiWord w u ++ w.dropLast).length = 10 := by
    have h1 := congrArg List.length (heq.trans hfmt)
    simp only [ht_len, List.length_append, List.length_cons, List.length_nil] at h1 ⊢
    omega
  rw [heq, hfmt, List.getElem?_append_right (by omega), hpref]
  rfl

/-- Concrete length-$12$ two-step chained collision witness related under
`Relation.EqvGen IsMuQ12StepPair` (hence sharing the same `laurentMu12`) while not related in a
single step `IsMuQ12StepPair`. -/
theorem two_step_muQ12_collision_witness :
    let x := [false, false, true, false, true, true, false, false, true, false, true, true]
    let y := [false, true, false, false, true, false, true, false, true, true, false, true]
    Relation.EqvGen IsMuQ12StepPair x y ∧ ¬ IsMuQ12StepPair x y ∧
      laurentMu12 x = laurentMu12 y := by
  intro x y
  set z : List Bool :=
    [false, false, true, true, false, true, false, true, false, false, true, true]
  have hxz : IsMuQ12StepPair x z := Or.inr ⟨[false, true], [0], by simp [x], by simp [z]⟩
  have hzy : IsMuQ12StepPair z y :=
    Or.inl ⟨[false, true, true, false, true, false, true, false, false, true], rfl, rfl⟩
  have heqv : Relation.EqvGen IsMuQ12StepPair x y :=
    Relation.EqvGen.trans x z y (Relation.EqvGen.rel x z hxz) (Relation.EqvGen.rel z y hzy)
  refine ⟨heqv, ?_, laurentMu12_eq_of_eqvGen_isMuQ12StepPair heqv⟩
  rintro (⟨w, hxw, hyw⟩ | ⟨w, v, hxw, hyw⟩)
  · have htail : [false, true, false, true, true, false, false, true, false, true] ++ [true] =
        w ++ [true] := (List.cons.inj hxw).2
    cases List.append_inj_left' htail rfl
    exact absurd hyw (by decide)
  · rcases eq_or_ne w [] with rfl | hw_ne
    · have hlen := congrArg List.length hxw
      simp only [List.length_append, List.length_singleton, List.length_nil,
        length_psiWord] at hlen
      have hx_len : x.length = 12 := rfl
      omega
    · have hxy10 : x[10]? = y[10]? :=
        (getElem?_ten_of_eq_psiWord v hw_ne rfl hxw).trans
          (getElem?_ten_of_eq_psiWord (hatWord4 v) hw_ne rfl hyw).symm
      exact absurd hxy10 (by decide)

/-- Open completeness question asking whether there exist binary words $x, y \in
\{\mathtt{0}, \mathtt{1}\}^*$ with $\mu_q(x)_{12} = \mu_q(y)_{12}$ that are not connected by the
equivalence closure of `IsMuQ12StepPair`. -/
def MuQ12CollisionCompletenessQuestion : Prop :=
  ∃ x y : List Bool, laurentMu12 x = laurentMu12 y ∧ ¬ Relation.EqvGen IsMuQ12StepPair x y

theorem muQ12CollisionCompletenessQuestion_def :
    MuQ12CollisionCompletenessQuestion =
      (∃ x y : List Bool, laurentMu12 x = laurentMu12 y ∧
        ¬ Relation.EqvGen IsMuQ12StepPair x y) := by rfl

@[simp, grind =] theorem muQ12CollisionCompletenessQuestion_iff :
    MuQ12CollisionCompletenessQuestion ↔
      ∃ x y : List Bool, laurentMu12 x = laurentMu12 y ∧
        ¬ Relation.EqvGen IsMuQ12StepPair x y := by rfl

end Papers.arxiv_2212_09852
