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

public import Papers.arxiv_2212_09852.WordInvolutions

import Mathlib.Tactic.FinCases

/-!
# Four-Letter Involutions, Substitutions, and Alternating Words

This module formalizes under standard Lean axioms the four-letter involutions, substitution
homomorphisms $\varphi_w, \psi_w, \eta_w, \eta'_w, \tau$, alternating-word predicates, and
antipalindromic intertwining identities from Section 3.2 of Sébastien Labbé, Mélodie Lapointe, and
Wolfgang Steiner, *A $q$-analog of the Markoff injectivity conjecture holds* (`arXiv:2212.09852v4`,
`qmarkoff.tex`, lines 651–706).

## Main declarations

- **Four-letter involutions**: `barFin4`, `barWord4`, `hatFin4`, `hatWord4`,
  `hatWord4_eq_barWord4_of_mem_zero_one`, together with involutive and length APIs.
- **Substitution homomorphisms**: `phiGen`, `phiWord`, `psiGen`, `psiWord`, `etaGen`, `etaWord`,
  `etaPrimeGen`, `etaPrimeWord`, `tauGen`, `tauWord`, their length formulas (`length_phiGen`,
  `length_phiWord`, `length_psiGen`, `length_psiWord`, `length_etaGen`, `length_etaWord`,
  `length_etaPrimeGen`, `length_etaPrimeWord`, `length_tauGen`, `length_tauWord`), and
  factorization identities `phiWord_eq_etaWord_tauWord`, `phiWord_hatWord4_append_eq`,
  `false_sigmaWord_psiWord_append_true`.
- **Alternating languages and antipalindromic symmetries**: `IsAlternating0123`,
  `IsAlternating0123ZeroOne`, `IsAlternating0123.append`, `IsAlternating0123.even_length`,
  `isAlternating0123_tauWord`, `range_tauWord`, `barWord_etaWord_append_of_isAlternating0123`,
  `barWord_append_etaPrimeWord_of_isAlternating0123`,
  `barWord_etaWord_append_of_isAlternating0123ZeroOne`,
  `barWord_append_etaPrimeWord_of_isAlternating0123ZeroOne`.

## Source correspondence

Anchored to `qmarkoff.tex`, Subsection 3.2 (`arXiv:2212.09852v4`,
lines 651–706):
- Four-letter morphisms $\varphi_w, \psi_w$ (lines 651–662), involution $\widehat{v}$ (`hatWord4`,
  line 663) with $\widehat{w} = \overline{w}$ for $w \in \{\mathtt{0}, \mathtt{1}\}^*$ (line 664;
  `hatWord4_eq_barWord4_of_mem_zero_one`), and extension of $\overline{v}$ (`barWord4`, line 665).
- Decomposition $\varphi_w = \eta_w \circ \tau$ (lines 675–684) with $\eta_w$ (lines 678–680) and
  $\tau(\mathtt{0}) = \mathtt{02}, \tau(\mathtt{1}) = \mathtt{13},
  \tau(\mathtt{2}) = \mathtt{03}, \tau(\mathtt{3}) = \mathtt{12}$ (lines 681–682), right-suffixed
  morphism $\eta'_w$ (lines 685–692), and conjugate-suffix identity
  $\varphi_w(\widehat{v}) w = w \eta'_w(\overline{\tau(v)})$ (lines 693–697).
- Alternating image $\tau(\{\mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}\}^*) =
  (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$ (lines 703–706), together with the
  antipalindromic symmetries used in Lemma 3.3 and the $\psi_w$-$\varphi$ intertwining identity used
  in the proof of Theorem 3.2 (lines 793–798).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Four-Letter Involutions -/

/-- Four-letter involution $\overline{a}$ on `Fin 4` exchanging $0 \leftrightarrow 1$ and
$2 \leftrightarrow 3$. -/
def barFin4 : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

theorem barFin4_def (a : Fin 4) :
    barFin4 a = match a with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 := by rfl

@[simp, grind =] theorem barFin4_zero : barFin4 0 = 1 := by rfl
@[simp, grind =] theorem barFin4_one : barFin4 1 = 0 := by rfl
@[simp, grind =] theorem barFin4_two : barFin4 2 = 3 := by rfl
@[simp, grind =] theorem barFin4_three : barFin4 3 = 2 := by rfl

@[simp, grind =] theorem barFin4_barFin4 (a : Fin 4) : barFin4 (barFin4 a) = a := by
  fin_cases a <;> rfl

/-- Four-letter word involution $\overline{v}$ reversing `v` and applying `barFin4` letterwise. -/
def barWord4 (v : List (Fin 4)) : List (Fin 4) := v.reverse.map barFin4

theorem barWord4_def (v : List (Fin 4)) : barWord4 v = v.reverse.map barFin4 := by rfl

@[simp, grind =] theorem barWord4_nil : barWord4 [] = [] := by rfl

@[simp, grind =] theorem barWord4_cons (a : Fin 4) (v : List (Fin 4)) :
    barWord4 (a :: v) = barWord4 v ++ [barFin4 a] := by
  simp [barWord4]

@[grind =] theorem barWord4_singleton (a : Fin 4) : barWord4 [a] = [barFin4 a] := by simp

@[simp, grind =] theorem barWord4_append (u v : List (Fin 4)) :
    barWord4 (u ++ v) = barWord4 v ++ barWord4 u := by
  simp [barWord4]

@[simp, grind =] theorem barWord4_barWord4 (v : List (Fin 4)) : barWord4 (barWord4 v) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [ih]

@[simp, grind =] theorem length_barWord4 (v : List (Fin 4)) : (barWord4 v).length = v.length := by
  simp [barWord4]

/-- Four-letter involution $\widehat{a}$ exchanging $0 \leftrightarrow 1$ and fixing $2, 3$. -/
def hatFin4 : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 3

theorem hatFin4_def (a : Fin 4) :
    hatFin4 a = match a with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 := by rfl

@[simp, grind =] theorem hatFin4_zero : hatFin4 0 = 1 := by rfl
@[simp, grind =] theorem hatFin4_one : hatFin4 1 = 0 := by rfl
@[simp, grind =] theorem hatFin4_two : hatFin4 2 = 2 := by rfl
@[simp, grind =] theorem hatFin4_three : hatFin4 3 = 3 := by rfl

@[simp, grind =] theorem hatFin4_hatFin4 (a : Fin 4) : hatFin4 (hatFin4 a) = a := by
  fin_cases a <;> rfl

/-- Four-letter word involution $\widehat{v}$ reversing `v` and applying `hatFin4`. -/
def hatWord4 (v : List (Fin 4)) : List (Fin 4) := v.reverse.map hatFin4

theorem hatWord4_def (v : List (Fin 4)) : hatWord4 v = v.reverse.map hatFin4 := by rfl

@[simp, grind =] theorem hatWord4_nil : hatWord4 [] = [] := by rfl

@[simp, grind =] theorem hatWord4_cons (a : Fin 4) (v : List (Fin 4)) :
    hatWord4 (a :: v) = hatWord4 v ++ [hatFin4 a] := by
  simp [hatWord4]

@[grind =] theorem hatWord4_singleton (a : Fin 4) : hatWord4 [a] = [hatFin4 a] := by simp

@[simp, grind =] theorem hatWord4_append (u v : List (Fin 4)) :
    hatWord4 (u ++ v) = hatWord4 v ++ hatWord4 u := by
  simp [hatWord4]

@[simp, grind =] theorem hatWord4_hatWord4 (v : List (Fin 4)) : hatWord4 (hatWord4 v) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [ih]

@[simp, grind =] theorem length_hatWord4 (v : List (Fin 4)) : (hatWord4 v).length = v.length := by
  simp [hatWord4]

/-- For $v \in \{\mathtt{0}, \mathtt{1}\}^*$, the two four-letter involutions agree:
$\widehat{v} = \overline{v}$. -/
theorem hatWord4_eq_barWord4_of_mem_zero_one {v : List (Fin 4)} (hv : ∀ a ∈ v, a = 0 ∨ a = 1) :
    hatWord4 v = barWord4 v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ih' := ih fun b hb ↦ hv b (List.mem_cons_of_mem _ hb)
    rcases hv a List.mem_cons_self with rfl | rfl
    · rw [hatWord4_cons, barWord4_cons, hatFin4_zero, barFin4_zero, ih']
    · rw [hatWord4_cons, barWord4_cons, hatFin4_one, barFin4_one, ih']

/-! ### 2. Four-Letter Substitution Homomorphisms -/

/-- Letter assignment for $\varphi_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}\}^* \to
\{\mathtt{0}, \mathtt{1}\}^*$. -/
def phiGen (w : List Bool) : Fin 4 → List Bool
  | 0 => w ++ [false, true, true, false] ++ barWord w ++ [false, true, true, false]
  | 1 => w ++ [true, false, false, true] ++ barWord w ++ [true, false, false, true]
  | 2 => w ++ [false, true, true, false] ++ barWord w ++ [true, false, false, true]
  | 3 => w ++ [true, false, false, true] ++ barWord w ++ [false, true, true, false]

@[simp, grind =] theorem phiGen_zero (w : List Bool) :
    phiGen w 0 = w ++ [false, true, true, false] ++ barWord w ++ [false, true, true, false] := by
  rfl

@[simp, grind =] theorem phiGen_one (w : List Bool) :
    phiGen w 1 = w ++ [true, false, false, true] ++ barWord w ++ [true, false, false, true] := by
  rfl

@[simp, grind =] theorem phiGen_two (w : List Bool) :
    phiGen w 2 = w ++ [false, true, true, false] ++ barWord w ++ [true, false, false, true] := by
  rfl

@[simp, grind =] theorem phiGen_three (w : List Bool) :
    phiGen w 3 = w ++ [true, false, false, true] ++ barWord w ++ [false, true, true, false] := by
  rfl

@[simp, grind =] theorem length_phiGen (w : List Bool) (a : Fin 4) :
    (phiGen w a).length = 2 * w.length + 8 := by
  fin_cases a <;> simp <;> omega

/-- Substitution homomorphism $\varphi_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}\}^* \to
\{\mathtt{0}, \mathtt{1}\}^*$ parameterized by $w$. -/
def phiWord (w : List Bool) (v : List (Fin 4)) : List Bool := v.flatMap (phiGen w)

theorem phiWord_def (w : List Bool) (v : List (Fin 4)) :
    phiWord w v = v.flatMap (phiGen w) := by rfl

@[simp, grind =] theorem phiWord_nil (w : List Bool) : phiWord w [] = [] := by rfl

@[simp, grind =] theorem phiWord_cons (w : List Bool) (a : Fin 4) (v : List (Fin 4)) :
    phiWord w (a :: v) = phiGen w a ++ phiWord w v := by rfl

@[grind =] theorem phiWord_singleton (w : List Bool) (a : Fin 4) :
    phiWord w [a] = phiGen w a := by simp

@[simp, grind =] theorem phiWord_append (w : List Bool) (u v : List (Fin 4)) :
    phiWord w (u ++ v) = phiWord w u ++ phiWord w v := by
  simp [phiWord]

@[simp, grind =] theorem length_phiWord (w : List Bool) (v : List (Fin 4)) :
    (phiWord w v).length = v.length * (2 * w.length + 8) := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih, Nat.add_mul]; omega

/-- Letter assignment for $\psi_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}\}^* \to
\{\mathtt{0}, \mathtt{1}\}^*$. -/
def psiGen (w : List Bool) : Fin 4 → List Bool
  | 0 => w ++ [false, true] ++ w.reverse ++ [false, true]
  | 1 => w ++ [true, false] ++ w.reverse ++ [true, false]
  | 2 => w ++ [false, true] ++ w.reverse ++ [true, false]
  | 3 => w ++ [true, false] ++ w.reverse ++ [false, true]

@[simp, grind =] theorem psiGen_zero (w : List Bool) :
    psiGen w 0 = w ++ [false, true] ++ w.reverse ++ [false, true] := by rfl

@[simp, grind =] theorem psiGen_one (w : List Bool) :
    psiGen w 1 = w ++ [true, false] ++ w.reverse ++ [true, false] := by rfl

@[simp, grind =] theorem psiGen_two (w : List Bool) :
    psiGen w 2 = w ++ [false, true] ++ w.reverse ++ [true, false] := by rfl

@[simp, grind =] theorem psiGen_three (w : List Bool) :
    psiGen w 3 = w ++ [true, false] ++ w.reverse ++ [false, true] := by rfl

@[simp, grind =] theorem length_psiGen (w : List Bool) (a : Fin 4) :
    (psiGen w a).length = 2 * w.length + 4 := by
  fin_cases a <;> simp <;> omega

/-- Substitution homomorphism $\psi_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}\}^* \to
\{\mathtt{0}, \mathtt{1}\}^*$ parameterized by $w$. -/
def psiWord (w : List Bool) (v : List (Fin 4)) : List Bool := v.flatMap (psiGen w)

theorem psiWord_def (w : List Bool) (v : List (Fin 4)) :
    psiWord w v = v.flatMap (psiGen w) := by rfl

@[simp, grind =] theorem psiWord_nil (w : List Bool) : psiWord w [] = [] := by rfl

@[simp, grind =] theorem psiWord_cons (w : List Bool) (a : Fin 4) (v : List (Fin 4)) :
    psiWord w (a :: v) = psiGen w a ++ psiWord w v := by rfl

@[grind =] theorem psiWord_singleton (w : List Bool) (a : Fin 4) :
    psiWord w [a] = psiGen w a := by simp

@[simp, grind =] theorem psiWord_append (w : List Bool) (u v : List (Fin 4)) :
    psiWord w (u ++ v) = psiWord w u ++ psiWord w v := by
  simp [psiWord]

@[simp, grind =] theorem length_psiWord (w : List Bool) (v : List (Fin 4)) :
    (psiWord w v).length = v.length * (2 * w.length + 4) := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih, Nat.add_mul]; omega

/-- Letter assignment for $\eta_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}\}^* \to
\{\mathtt{0}, \mathtt{1}\}^*$. -/
def etaGen (w : List Bool) : Fin 4 → List Bool
  | 0 => w ++ [false, true, true, false]
  | 1 => w ++ [true, false, false, true]
  | 2 => barWord w ++ [false, true, true, false]
  | 3 => barWord w ++ [true, false, false, true]

@[simp, grind =] theorem etaGen_zero (w : List Bool) :
    etaGen w 0 = w ++ [false, true, true, false] := by rfl

@[simp, grind =] theorem etaGen_one (w : List Bool) :
    etaGen w 1 = w ++ [true, false, false, true] := by rfl

@[simp, grind =] theorem etaGen_two (w : List Bool) :
    etaGen w 2 = barWord w ++ [false, true, true, false] := by rfl

@[simp, grind =] theorem etaGen_three (w : List Bool) :
    etaGen w 3 = barWord w ++ [true, false, false, true] := by rfl

@[simp, grind =] theorem length_etaGen (w : List Bool) (a : Fin 4) :
    (etaGen w a).length = w.length + 4 := by
  fin_cases a <;> simp

/-- Left-prefixed substitution homomorphism $\eta_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2},
\mathtt{3}\}^* \to \{\mathtt{0}, \mathtt{1}\}^*$. -/
def etaWord (w : List Bool) (v : List (Fin 4)) : List Bool := v.flatMap (etaGen w)

theorem etaWord_def (w : List Bool) (v : List (Fin 4)) :
    etaWord w v = v.flatMap (etaGen w) := by rfl

@[simp, grind =] theorem etaWord_nil (w : List Bool) : etaWord w [] = [] := by rfl

@[simp, grind =] theorem etaWord_cons (w : List Bool) (a : Fin 4) (v : List (Fin 4)) :
    etaWord w (a :: v) = etaGen w a ++ etaWord w v := by rfl

@[grind =] theorem etaWord_singleton (w : List Bool) (a : Fin 4) :
    etaWord w [a] = etaGen w a := by simp

@[simp, grind =] theorem etaWord_append (w : List Bool) (u v : List (Fin 4)) :
    etaWord w (u ++ v) = etaWord w u ++ etaWord w v := by
  simp [etaWord]

@[simp, grind =] theorem length_etaWord (w : List Bool) (u : List (Fin 4)) :
    (etaWord w u).length = u.length * (w.length + 4) := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Nat.add_mul]; omega

/-- Letter assignment for $\eta'_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}\}^* \to
\{\mathtt{0}, \mathtt{1}\}^*$. -/
def etaPrimeGen (w : List Bool) : Fin 4 → List Bool
  | 0 => [false, true, true, false] ++ w
  | 1 => [true, false, false, true] ++ w
  | 2 => [false, true, true, false] ++ barWord w
  | 3 => [true, false, false, true] ++ barWord w

@[simp, grind =] theorem etaPrimeGen_zero (w : List Bool) :
    etaPrimeGen w 0 = [false, true, true, false] ++ w := by rfl

@[simp, grind =] theorem etaPrimeGen_one (w : List Bool) :
    etaPrimeGen w 1 = [true, false, false, true] ++ w := by rfl

@[simp, grind =] theorem etaPrimeGen_two (w : List Bool) :
    etaPrimeGen w 2 = [false, true, true, false] ++ barWord w := by rfl

@[simp, grind =] theorem etaPrimeGen_three (w : List Bool) :
    etaPrimeGen w 3 = [true, false, false, true] ++ barWord w := by rfl

@[simp, grind =] theorem length_etaPrimeGen (w : List Bool) (a : Fin 4) :
    (etaPrimeGen w a).length = w.length + 4 := by
  fin_cases a <;> simp

/-- Right-suffixed substitution homomorphism $\eta'_w : \{\mathtt{0}, \mathtt{1}, \mathtt{2},
\mathtt{3}\}^* \to \{\mathtt{0}, \mathtt{1}\}^*$. -/
def etaPrimeWord (w : List Bool) (v : List (Fin 4)) : List Bool := v.flatMap (etaPrimeGen w)

theorem etaPrimeWord_def (w : List Bool) (v : List (Fin 4)) :
    etaPrimeWord w v = v.flatMap (etaPrimeGen w) := by rfl

@[simp, grind =] theorem etaPrimeWord_nil (w : List Bool) : etaPrimeWord w [] = [] := by rfl

@[simp, grind =] theorem etaPrimeWord_cons (w : List Bool) (a : Fin 4) (v : List (Fin 4)) :
    etaPrimeWord w (a :: v) = etaPrimeGen w a ++ etaPrimeWord w v := by rfl

@[grind =] theorem etaPrimeWord_singleton (w : List Bool) (a : Fin 4) :
    etaPrimeWord w [a] = etaPrimeGen w a := by simp

@[simp, grind =] theorem etaPrimeWord_append (w : List Bool) (u v : List (Fin 4)) :
    etaPrimeWord w (u ++ v) = etaPrimeWord w u ++ etaPrimeWord w v := by
  simp [etaPrimeWord]

@[simp, grind =] theorem length_etaPrimeWord (w : List Bool) (u : List (Fin 4)) :
    (etaPrimeWord w u).length = u.length * (w.length + 4) := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Nat.add_mul]; omega

/-- Letter assignment for the doubling substitution $\tau$ ($0 \mapsto 02, 1 \mapsto 13,
2 \mapsto 03, 3 \mapsto 12$). -/
def tauGen : Fin 4 → List (Fin 4)
  | 0 => [0, 2]
  | 1 => [1, 3]
  | 2 => [0, 3]
  | 3 => [1, 2]

@[simp, grind =] theorem tauGen_zero : tauGen 0 = [0, 2] := by rfl
@[simp, grind =] theorem tauGen_one : tauGen 1 = [1, 3] := by rfl
@[simp, grind =] theorem tauGen_two : tauGen 2 = [0, 3] := by rfl
@[simp, grind =] theorem tauGen_three : tauGen 3 = [1, 2] := by rfl

@[simp, grind =] theorem length_tauGen (a : Fin 4) : (tauGen a).length = 2 := by
  fin_cases a <;> rfl

/-- Doubling substitution homomorphism $\tau$ factoring $\varphi_w = \eta_w \circ \tau$. -/
def tauWord (v : List (Fin 4)) : List (Fin 4) := v.flatMap tauGen

theorem tauWord_def (v : List (Fin 4)) : tauWord v = v.flatMap tauGen := by rfl

@[simp, grind =] theorem tauWord_nil : tauWord [] = [] := by rfl

@[simp, grind =] theorem tauWord_cons (a : Fin 4) (v : List (Fin 4)) :
    tauWord (a :: v) = tauGen a ++ tauWord v := by rfl

@[grind =] theorem tauWord_singleton (a : Fin 4) : tauWord [a] = tauGen a := by simp

@[simp, grind =] theorem tauWord_append (u v : List (Fin 4)) :
    tauWord (u ++ v) = tauWord u ++ tauWord v := by
  simp [tauWord]

@[simp, grind =] theorem length_tauWord (v : List (Fin 4)) : (tauWord v).length = 2 * v.length := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih]; omega

/-! ### 3. Factorization and Intertwining Identities -/

/-- Exact composition identity $\varphi_w(v) = \eta_w(\tau(v))$. -/
theorem phiWord_eq_etaWord_tauWord (w : List Bool) (v : List (Fin 4)) :
    phiWord w v = etaWord w (tauWord v) := by
  induction v with
  | nil => rfl
  | cons a v ih => fin_cases a <;> simp [ih, List.append_assoc]

private lemma phiGen_hatFin4_append_eq (w : List Bool) (a : Fin 4) :
    phiGen w (hatFin4 a) ++ w = w ++ etaPrimeWord w (barWord4 (tauGen a)) := by
  fin_cases a <;> simp [List.append_assoc]

/-- Exact conjugate-suffix identity $\varphi_w(\widehat{v}) w = w \eta'_w(\overline{\tau(v)})$. -/
theorem phiWord_hatWord4_append_eq (w : List Bool) (v : List (Fin 4)) :
    phiWord w (hatWord4 v) ++ w = w ++ etaPrimeWord w (barWord4 (tauWord v)) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    calc phiWord w (hatWord4 (a :: v)) ++ w
        = phiWord w (hatWord4 v) ++ (phiGen w (hatFin4 a) ++ w) := by
            simp [List.append_assoc]
      _ = (phiWord w (hatWord4 v) ++ w) ++ etaPrimeWord w (barWord4 (tauGen a)) := by
            rw [phiGen_hatFin4_append_eq, List.append_assoc]
      _ = w ++ etaPrimeWord w (barWord4 (tauWord (a :: v))) := by
            rw [ih]; simp [List.append_assoc]

private lemma false_sigmaWord_psiGen (w : List Bool) (a : Fin 4) :
    [false] ++ sigmaWord (psiGen w a) =
      phiGen ([false] ++ sigmaWord w ++ [true]) a ++ [false] := by
  fin_cases a <;> simp [List.append_assoc]

private lemma false_sigmaWord_psiWord (w : List Bool) (v : List (Fin 4)) :
    [false] ++ sigmaWord (psiWord w v) =
      phiWord ([false] ++ sigmaWord w ++ [true]) v ++ [false] := by
  induction v with
  | nil => simp
  | cons a v ih =>
    calc [false] ++ sigmaWord (psiWord w (a :: v))
        = ([false] ++ sigmaWord (psiGen w a)) ++ sigmaWord (psiWord w v) := by simp
      _ = phiGen ([false] ++ sigmaWord w ++ [true]) a ++ ([false] ++ sigmaWord (psiWord w v)) := by
            rw [false_sigmaWord_psiGen, List.append_assoc]
      _ = phiWord ([false] ++ sigmaWord w ++ [true]) (a :: v) ++ [false] := by
            rw [ih]; simp [List.append_assoc]

/-- Intertwining identity $\mathtt{0}\sigma(\psi_w(v) w)\mathtt{1} =
\varphi_{\mathtt{0}\sigma(w)\mathtt{1}}(v)\,\mathtt{0}\sigma(w)\mathtt{1}$. -/
theorem false_sigmaWord_psiWord_append_true (w : List Bool) (v : List (Fin 4)) :
    [false] ++ sigmaWord (psiWord w v ++ w) ++ [true] =
      phiWord ([false] ++ sigmaWord w ++ [true]) v ++ ([false] ++ sigmaWord w ++ [true]) := by
  calc [false] ++ sigmaWord (psiWord w v ++ w) ++ [true]
      = ([false] ++ sigmaWord (psiWord w v)) ++ sigmaWord w ++ [true] := by
          simp [List.append_assoc]
    _ = phiWord ([false] ++ sigmaWord w ++ [true]) v ++ ([false] ++ sigmaWord w ++ [true]) := by
          rw [false_sigmaWord_psiWord]; simp [List.append_assoc]

/-! ### 4. Alternating Words and Antipalindromic Symmetries -/

/-- Inductive predicate for the alternating language
$(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$ over `Fin 4`. -/
inductive IsAlternating0123 : List (Fin 4) → Prop
  | nil : IsAlternating0123 []
  | cons₂ {a b : Fin 4} {v : List (Fin 4)} :
      (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) → IsAlternating0123 v →
        IsAlternating0123 (a :: b :: v)

/-- Predicate for the odd-length alternating language
$(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*\{\mathtt{0}, \mathtt{1}\}$. -/
def IsAlternating0123ZeroOne (u : List (Fin 4)) : Prop :=
  ∃ u₀ b, IsAlternating0123 u₀ ∧ (b = 0 ∨ b = 1) ∧ u = u₀ ++ [b]

theorem isAlternating0123ZeroOne_def (u : List (Fin 4)) :
    IsAlternating0123ZeroOne u =
      (∃ u₀ b, IsAlternating0123 u₀ ∧ (b = 0 ∨ b = 1) ∧ u = u₀ ++ [b]) := by rfl

@[simp, grind =] theorem isAlternating0123ZeroOne_iff {u : List (Fin 4)} :
    IsAlternating0123ZeroOne u ↔
      ∃ u₀ b, IsAlternating0123 u₀ ∧ (b = 0 ∨ b = 1) ∧ u = u₀ ++ [b] := by rfl

/-- Concatenation closure of $(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$. -/
theorem IsAlternating0123.append {u v : List (Fin 4)}
    (hu : IsAlternating0123 u) (hv : IsAlternating0123 v) : IsAlternating0123 (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons₂ ha hb _ ih => exact .cons₂ ha hb ih

/-- Every word in $(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$ has even length. -/
theorem IsAlternating0123.even_length {u : List (Fin 4)} (hu : IsAlternating0123 u) :
    Even u.length := by
  induction hu with
  | nil => simp
  | cons₂ _ _ _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, by simp [hk]; omega⟩

/-- Every image $\tau(v)$ belongs to $(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$. -/
theorem isAlternating0123_tauWord (v : List (Fin 4)) : IsAlternating0123 (tauWord v) := by
  induction v with
  | nil => exact .nil
  | cons a v ih => fin_cases a <;> exact .cons₂ (by simp) (by simp) ih

/-- The range of `tauWord` equals $(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$. -/
theorem range_tauWord : Set.range tauWord = {v | IsAlternating0123 v} := by
  ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ isAlternating0123_tauWord x, fun hv ↦ ?_⟩
  induction hv with
  | nil => exact ⟨[], rfl⟩
  | cons₂ ha hb _ ih =>
    obtain ⟨x, rfl⟩ := ih
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨0 :: x, rfl⟩
    · exact ⟨2 :: x, rfl⟩
    · exact ⟨3 :: x, rfl⟩
    · exact ⟨1 :: x, rfl⟩

/-- Antipalindromic symmetry $\overline{\eta_w(u) w} = \eta_w(\overline{u}) \overline{w}$ for
$u \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$. -/
theorem barWord_etaWord_append_of_isAlternating0123 (w : List Bool) {u : List (Fin 4)}
    (hu : IsAlternating0123 u) :
    barWord (etaWord w u ++ w) = etaWord w (barWord4 u) ++ barWord w := by
  induction hu with
  | nil => simp
  | @cons₂ a b v ha hb _ ih =>
    rw [show etaWord w (a :: b :: v) ++ w = etaGen w a ++ etaGen w b ++ (etaWord w v ++ w) by
      simp [List.append_assoc], barWord_append, ih]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [List.append_assoc]

/-- Antipalindromic symmetry $\overline{\overline{w} \eta'_w(u)} = w \eta'_w(\overline{u})$ for
$u \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$. -/
theorem barWord_append_etaPrimeWord_of_isAlternating0123 (w : List Bool) {u : List (Fin 4)}
    (hu : IsAlternating0123 u) :
    barWord (barWord w ++ etaPrimeWord w u) = w ++ etaPrimeWord w (barWord4 u) := by
  induction hu with
  | nil => simp
  | @cons₂ a b v ha hb _ ih =>
    have hp : ∃ p : List Bool, etaPrimeGen w a ++ etaPrimeGen w b = p ++ barWord w ∧
        barWord (barWord w ++ p) = etaPrimeGen w (barFin4 b) ++ etaPrimeGen w (barFin4 a) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨[false, true, true, false] ++ w ++ [false, true, true, false],
          by simp [List.append_assoc], by simp [List.append_assoc]⟩
      · exact ⟨[false, true, true, false] ++ w ++ [true, false, false, true],
          by simp [List.append_assoc], by simp [List.append_assoc]⟩
      · exact ⟨[true, false, false, true] ++ w ++ [false, true, true, false],
          by simp [List.append_assoc], by simp [List.append_assoc]⟩
      · exact ⟨[true, false, false, true] ++ w ++ [true, false, false, true],
          by simp [List.append_assoc], by simp [List.append_assoc]⟩
    obtain ⟨p, hp₁, hp₂⟩ := hp
    rw [show barWord w ++ etaPrimeWord w (a :: b :: v) =
      (barWord w ++ p) ++ (barWord w ++ etaPrimeWord w v) by
        calc barWord w ++ etaPrimeWord w (a :: b :: v)
            = barWord w ++ (etaPrimeGen w a ++ etaPrimeGen w b) ++ etaPrimeWord w v := by
                simp [List.append_assoc]
          _ = _ := by rw [hp₁]; simp [List.append_assoc],
      barWord_append, ih, hp₂]
    simp [List.append_assoc]

/-- Antipalindromic symmetry $\overline{\eta_w(u) \overline{w}} = \eta_w(\overline{u})
\overline{w}$ for $u \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*\{\mathtt{0},
\mathtt{1}\}$. -/
theorem barWord_etaWord_append_of_isAlternating0123ZeroOne (w : List Bool) {u : List (Fin 4)}
    (hu : IsAlternating0123ZeroOne u) :
    barWord (etaWord w u ++ barWord w) = etaWord w (barWord4 u) ++ barWord w := by
  obtain ⟨u₀, b, hu₀, rfl | rfl, rfl⟩ := hu
  · rw [show etaWord w (u₀ ++ [0]) ++ barWord w =
      (etaWord w u₀ ++ w) ++ ([false, true, true, false] ++ barWord w) by simp [List.append_assoc],
      barWord_append, barWord_etaWord_append_of_isAlternating0123 w hu₀]
    simp [List.append_assoc]
  · rw [show etaWord w (u₀ ++ [1]) ++ barWord w =
      (etaWord w u₀ ++ w) ++ ([true, false, false, true] ++ barWord w) by simp [List.append_assoc],
      barWord_append, barWord_etaWord_append_of_isAlternating0123 w hu₀]
    simp [List.append_assoc]

/-- Antipalindromic symmetry $\overline{\overline{w} \eta'_w(u)} = \overline{w}
\eta'_w(\overline{u})$ for $u \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*
\{\mathtt{0}, \mathtt{1}\}$. -/
theorem barWord_append_etaPrimeWord_of_isAlternating0123ZeroOne (w : List Bool) {u : List (Fin 4)}
    (hu : IsAlternating0123ZeroOne u) :
    barWord (barWord w ++ etaPrimeWord w u) = barWord w ++ etaPrimeWord w (barWord4 u) := by
  obtain ⟨u₀, b, hu₀, rfl | rfl, rfl⟩ := hu
  · rw [show barWord w ++ etaPrimeWord w (u₀ ++ [0]) =
      (barWord w ++ etaPrimeWord w u₀) ++ ([false, true, true, false] ++ w) by
        simp [List.append_assoc],
      barWord_append, barWord_append_etaPrimeWord_of_isAlternating0123 w hu₀]
    simp [List.append_assoc]
  · rw [show barWord w ++ etaPrimeWord w (u₀ ++ [1]) =
      (barWord w ++ etaPrimeWord w u₀) ++ ([true, false, false, true] ++ w) by
        simp [List.append_assoc],
      barWord_append, barWord_append_etaPrimeWord_of_isAlternating0123 w hu₀]
    simp [List.append_assoc]

end Papers.arxiv_2212_09852
