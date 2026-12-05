module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2208_09373.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Example for Lemma `l:edp` and Corollary `c:edp`

Formalization of the asymptotically tight family $G_\ell$ from Section 2 (`main.tex:272-309`) of
Zeev Nutov, *A $2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint
$st$-paths* (`arXiv:2208.09373`).

## Main definitions

* `TightVert ℓ q`: the $n = q + \ell^2 + 2$ vertices of the subdivided graph $G_\ell$, consisting
  of the $q + 2$ nodes of the base $st$-path $P$ together with $\ell^2 = 2k - \ell$ subdivision
  nodes eliminating parallel edges incident to $s$ and $t$ (`main.tex:274-301`).
* `tightGraph ℓ q`: the resulting simple undirected graph $G_\ell$ with
  $k = \ell(\ell+1)/2$, $m = q\ell + \ell(\ell+1)/2 + \ell^2$, and $n = q + \ell^2 + 2$.

## Main results

* `card_tightVert`: $|V(G_\ell)| = q + \ell^2 + 2$ (`main.tex:300`).
* `card_edgeFinsetOf_tightGraph`: $|E(G_\ell)| = q\ell + \ell(\ell+1)/2 + \ell^2$
  (`main.tex:299`).
* `isMinimallyEdgeConnected_tightGraph`: $G_\ell$ is minimally $k$-$st$-edge-connected for
  $k = \ell(\ell+1)/2$ whenever $1 \le \ell$ and $2\ell \le q$ (`main.tex:288`).
* `exists_tight_example`: for every $0 < \varepsilon < 1$, choosing
  $\ell = \lceil 1/\varepsilon \rceil$ and $q = \ell^4 - \ell^2$ yields a simple minimally
  $k$-$st$-edge-connected graph with
  $m / n > (1 - \varepsilon)(\ell + 1) > (1 - \varepsilon)\sqrt{2k}$ (`main.tex:302-309`).
-/

public section

namespace Papers.arxiv_2208_09373

open Finset

/-- Vertex set of the subdivided tight-example graph $G_\ell$ (`main.tex:274-301`):
* `main i` (`i : Fin (q + 2)`) are the nodes of the $st$-path $P$ (`0` is $s$, `q + 1` is $t$,
  and `1, ..., q` are the $q$ internal nodes).
* `subS r j hjr` ($0 \le j \le r < \ell$) subdivides the $s$-incident edge $(0, j+1)$ in $F_{r+1}$
  ($k = \ell(\ell+1)/2$ nodes).
* `subT r j hjr` ($0 \le j < r < \ell$) subdivides the duplicate $t$-incident edge
  $(q - j, q + 1)$ in $F_{r+1}$ ($k - \ell = \ell(\ell-1)/2$ nodes). -/
inductive TightVert (ℓ q : ℕ) : Type
  | main (i : Fin (q + 2))
  | subS (r j : Fin ℓ) (hjr : j.val ≤ r.val)
  | subT (r j : Fin ℓ) (hjr : j.val < r.val)
  deriving DecidableEq

/-- Source vertex $s$ of `tightGraph ℓ q`. -/
def tightSource (ℓ q : ℕ) : TightVert ℓ q := TightVert.main ⟨0, by omega⟩

/-- Sink vertex $t$ of `tightGraph ℓ q`. -/
def tightSink (ℓ q : ℕ) : TightVert ℓ q := TightVert.main ⟨q + 1, by omega⟩

/-- Equivalence of `TightVert ℓ q` with a sum of finite subtypes, giving a canonical `Fintype`
instance and exact cardinality $q + \ell^2 + 2$. -/
def tightVertEquiv (ℓ q : ℕ) :
    TightVert ℓ q ≃
      Fin (q + 2) ⊕
        ({p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val} ⊕ {p : Fin ℓ × Fin ℓ // p.2.val < p.1.val}) where
  toFun
    | .main i => Sum.inl i
    | .subS r j h => Sum.inr (Sum.inl ⟨(r, j), h⟩)
    | .subT r j h => Sum.inr (Sum.inr ⟨(r, j), h⟩)
  invFun
    | Sum.inl i => .main i
    | Sum.inr (Sum.inl ⟨(r, j), h⟩) => .subS r j h
    | Sum.inr (Sum.inr ⟨(r, j), h⟩) => .subT r j h
  left_inv
    | .main _ => rfl
    | .subS _ _ _ => rfl
    | .subT _ _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl ⟨(_, _), _⟩) => rfl
    | Sum.inr (Sum.inr ⟨(_, _), _⟩) => rfl

instance instFintypeTightVert (ℓ q : ℕ) : Fintype (TightVert ℓ q) :=
  Fintype.ofEquiv _ (tightVertEquiv ℓ q).symm

private theorem two_mul_sum_fin_succ (ℓ : ℕ) :
    2 * ∑ r : Fin ℓ, (r.val + 1) = ℓ * (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private theorem lowerTri_le_eq_lt_add (ℓ : ℕ) :
    ℓ * (ℓ + 1) / 2 = ℓ * (ℓ - 1) / 2 + ℓ := by
  cases ℓ with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    have h2a : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h2b : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd)
    omega

private theorem lowerTri_le_add_lt (ℓ : ℕ) :
    ℓ * (ℓ + 1) / 2 + ℓ * (ℓ - 1) / 2 = ℓ ^ 2 := by
  cases ℓ with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    have h1 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd)
    have h3 : (m + 1) * (m + 1 + 1) + (m + 1) * m = 2 * (m + 1) ^ 2 := by ring
    omega

/-- Number of pairs `(r, j) : Fin ℓ × Fin ℓ` with `j ≤ r` is `ℓ * (ℓ + 1) / 2`. -/
private theorem card_lowerTri_le (ℓ : ℕ) :
    Fintype.card {p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val} = ℓ * (ℓ + 1) / 2 := by
  have h1 : Fintype.card {p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val} =
      (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val ≤ p.1.val).card :=
    Fintype.card_subtype _
  rw [h1]
  have h2 : (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val ≤ p.1.val).card =
      ∑ r : Fin ℓ, (r.val + 1) := by
    have hunion : (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val ≤ p.1.val) =
        Finset.univ.biUnion fun r : Fin ℓ ↦
          (Finset.univ.filter fun j : Fin ℓ ↦ j.val ≤ r.val).image fun j ↦ (r, j) := by
      ext ⟨r, j⟩
      simp
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      have hbij : (Finset.univ.filter fun j : Fin ℓ ↦ j.val ≤ r.val).card =
          (Finset.range (r.val + 1)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp ha; omega⟩,
            rfl⟩)
      rw [hbij, Finset.card_range]
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj h2').1.symm
  rw [h2]
  have hsum := two_mul_sum_fin_succ ℓ
  omega

/-- Number of pairs `(r, j) : Fin ℓ × Fin ℓ` with `j < r` is `ℓ * (ℓ - 1) / 2`. -/
private theorem card_lowerTri_lt (ℓ : ℕ) :
    Fintype.card {p : Fin ℓ × Fin ℓ // p.2.val < p.1.val} = ℓ * (ℓ - 1) / 2 := by
  have hsplit : Fintype.card {p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val} =
      Fintype.card {p : Fin ℓ × Fin ℓ // p.2.val < p.1.val} + ℓ := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val < p.1.val)
        (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val = p.1.val) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val ≤ p.1.val) =
        (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val < p.1.val) ∪
        (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val = p.1.val) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdiag : (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val = p.1.val).card = ℓ := by
      have hbij : (Finset.univ.filter fun p : Fin ℓ × Fin ℓ ↦ p.2.val = p.1.val).card =
          (Finset.univ : Finset (Fin ℓ)).card :=
        Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h (Fin.ext <|
            (Finset.mem_filter.mp hp₁).2.trans ((congrArg Fin.val h).trans
              (Finset.mem_filter.mp hp₂).2.symm)))
          (fun r _ ↦ ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag]
  have hle := card_lowerTri_le ℓ
  have htri := lowerTri_le_eq_lt_add ℓ
  omega

/-- Vertex count of the tight example: $|V(G_\ell)| = q + \ell^2 + 2$ (`main.tex:300`). -/
theorem card_tightVert (ℓ q : ℕ) :
    Fintype.card (TightVert ℓ q) = q + ℓ ^ 2 + 2 := by
  rw [Fintype.card_congr (tightVertEquiv ℓ q), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, card_lowerTri_le, card_lowerTri_lt]
  have hsum := lowerTri_le_add_lt ℓ
  omega

/-- Forward directed arcs of the tight-example graph $G_\ell$ (`main.tex:279-295`). -/
def tightArc (ℓ q : ℕ) : TightVert ℓ q → TightVert ℓ q → Prop
  | .main i, .subS _ _ _ => i.val = 0
  | .subS _ j _, .main i => i.val = j.val + 1
  | .main a, .main b =>
      (1 ≤ a.val ∧ a.val < b.val ∧ b.val ≤ q ∧ b.val - a.val ≤ ℓ) ∨
      (b.val = q + 1 ∧ ∃ r : Fin ℓ, a.val = q - r.val ∧ 1 ≤ a.val)
  | .main a, .subT _ j _ => a.val = q - j.val ∧ 1 ≤ a.val
  | .subT _ _ _, .main b => b.val = q + 1
  | _, _ => False

private def tightLevel {ℓ q : ℕ} : TightVert ℓ q → ℕ
  | .main i =>
      if i.val = 0 then 0
      else if i.val = q + 1 then q + 3
      else i.val + 1
  | .subS _ _ _ => 1
  | .subT _ _ _ => q + 2

private theorem tightLevel_lt_of_tightArc {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q)
    {u v : TightVert ℓ q} (h : tightArc ℓ q u v) :
    tightLevel u < tightLevel v := by
  cases u with
  | main a =>
    cases v with
    | main b =>
      rcases h with ⟨ha1, hab, hbq, _⟩ | ⟨hb, r, ha, ha1⟩
      · have ha0 : a.val ≠ 0 := by omega
        have haq : a.val ≠ q + 1 := by omega
        have hb0 : b.val ≠ 0 := by omega
        have hbq' : b.val ≠ q + 1 := by omega
        simp only [tightLevel, ha0, haq, hb0, hbq', ↓reduceIte]
        omega
      · have ha0 : a.val ≠ 0 := by omega
        have haq : a.val ≠ q + 1 := by omega
        have hq0 : q + 1 ≠ 0 := Nat.succ_ne_zero q
        simp only [tightLevel, ha0, haq, hb, hq0, ↓reduceIte]
        omega
    | subS r j hjr =>
      have ha0 : a.val = 0 := h
      simp [tightLevel, ha0]
    | subT r j hjr =>
      obtain ⟨ha, ha1⟩ := h
      have ha0 : a.val ≠ 0 := by omega
      have haq : a.val ≠ q + 1 := by omega
      simp only [tightLevel, ha0, haq, ↓reduceIte]
      omega
  | subS r j hjr =>
    cases v with
    | main b =>
      have hb : b.val = j.val + 1 := h
      have hb0 : b.val ≠ 0 := by omega
      have hbq : b.val ≠ q + 1 := by omega
      simp only [tightLevel, hb0, hbq, ↓reduceIte]
      omega
    | subS _ _ _ => exact h.elim
    | subT _ _ _ => exact h.elim
  | subT r j hjr =>
    cases v with
    | main b =>
      have hb : b.val = q + 1 := h
      have hq0 : q + 1 ≠ 0 := Nat.succ_ne_zero q
      simp only [tightLevel, hb, hq0, ↓reduceIte]
      omega
    | subS _ _ _ => exact h.elim
    | subT _ _ _ => exact h.elim

private theorem tightArc_asymm {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) {u v : TightVert ℓ q}
    (h : tightArc ℓ q u v) : ¬ tightArc ℓ q v u := fun h' ↦
  lt_asymm (tightLevel_lt_of_tightArc hℓq h) (tightLevel_lt_of_tightArc hℓq h')

private theorem tightArc_irrefl {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) (u : TightVert ℓ q) :
    ¬ tightArc ℓ q u u := fun h ↦ lt_irrefl _ (tightLevel_lt_of_tightArc hℓq h)

/-- The subdivided simple undirected graph $G_\ell$ from Section 2 (`main.tex:274-301`), valid
for parameters $1 \le \ell$ and $2\ell \le q$. -/
def tightGraph (ℓ q : ℕ) (hℓq : 2 * ℓ ≤ q) : SimpleGraph (TightVert ℓ q) where
  Adj u v := tightArc ℓ q u v ∨ tightArc ℓ q v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ h.elim (tightArc_irrefl hℓq u) (tightArc_irrefl hℓq u)⟩

/-- Edge count of the tight example: $|E(G_\ell)| = q\ell + \ell(\ell+1)/2 + \ell^2$
(`main.tex:299`). -/
theorem card_edgeFinsetOf_tightGraph {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) :
    (edgeFinsetOf (tightGraph ℓ q hℓq)).card = q * ℓ + ℓ * (ℓ + 1) / 2 + ℓ ^ 2 := by
  classical
  let D : Digraph (TightVert ℓ q) := ⟨tightArc ℓ q⟩
  have hbij : (edgeFinsetOf (tightGraph ℓ q hℓq)).card = (digraphArcFinset D).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun e he ↦ ?_)
    · exact mem_edgeFinsetOf.mpr (Or.inl (mem_digraphArcFinset.mp hp))
    · have h1 : tightArc ℓ q p₁.1 p₁.2 := mem_digraphArcFinset.mp hp₁
      have h2 : tightArc ℓ q p₂.1 p₂.2 := mem_digraphArcFinset.mp hp₂
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact absurd (ha ▸ hb ▸ h1) (tightArc_asymm hℓq h2)
    · have heG := mem_edgeFinsetOf.mp he
      induction e using Sym2.ind with
      | _ x y =>
        rcases heG with hxy | hyx
        · exact ⟨(x, y), mem_digraphArcFinset.mpr hxy, rfl⟩
        · exact ⟨(y, x), mem_digraphArcFinset.mpr hyx, Sym2.eq_swap⟩
  rw [hbij]
  -- Partition the arcs of `D` into the 6 disjoint arc families.
  let A1 : Finset (TightVert ℓ q × TightVert ℓ q) :=
    (Finset.univ : Finset {p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val}).image fun x ↦
      (tightSource ℓ q, TightVert.subS x.1.1 x.1.2 x.2)
  let A2 : Finset (TightVert ℓ q × TightVert ℓ q) :=
    (Finset.univ : Finset {p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val}).image fun x ↦
      (TightVert.subS x.1.1 x.1.2 x.2, TightVert.main ⟨x.1.2.val + 1, by omega⟩)
  let A3 : Finset (TightVert ℓ q × TightVert ℓ q) :=
    ((Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))).filter fun p ↦
      1 ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ q ∧ p.2.val - p.1.val ≤ ℓ).image
        fun p ↦ (TightVert.main p.1, TightVert.main p.2)
  let A4 : Finset (TightVert ℓ q × TightVert ℓ q) :=
    (Finset.univ : Finset (Fin ℓ)).image fun r ↦
      (TightVert.main ⟨q - r.val, by omega⟩, tightSink ℓ q)
  let A5 : Finset (TightVert ℓ q × TightVert ℓ q) :=
    (Finset.univ : Finset {p : Fin ℓ × Fin ℓ // p.2.val < p.1.val}).image fun x ↦
      (TightVert.main ⟨q - x.1.2.val, by omega⟩, TightVert.subT x.1.1 x.1.2 x.2)
  let A6 : Finset (TightVert ℓ q × TightVert ℓ q) :=
    (Finset.univ : Finset {p : Fin ℓ × Fin ℓ // p.2.val < p.1.val}).image fun x ↦
      (TightVert.subT x.1.1 x.1.2 x.2, tightSink ℓ q)
  have hpart : digraphArcFinset D = A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 := by
    ext ⟨u, v⟩
    simp only [mem_digraphArcFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, A1, A2, A3, A4, A5, A6, D, tightSource, tightSink]
    cases u with
    | main a =>
      cases v with
      | main b =>
        simp only [tightArc, Prod.mk.injEq, TightVert.main.injEq, reduceCtorEq, false_and,
          and_false, exists_false, false_or, or_false]
        constructor
        · rintro (h | ⟨hb, r, ha, _⟩)
          · exact Or.inl ⟨(a, b), h, rfl, rfl⟩
          · exact Or.inr ⟨r, Fin.ext ha.symm, Fin.ext hb.symm⟩
        · rintro (⟨⟨a', b'⟩, h, rfl, rfl⟩ | ⟨r, ha, hb⟩)
          · exact Or.inl h
          · refine Or.inr ⟨congrArg Fin.val hb.symm, r, congrArg Fin.val ha.symm, ?_⟩
            have := congrArg Fin.val ha
            dsimp at this
            omega
      | subS r j hjr =>
        simp only [tightArc, Prod.mk.injEq, TightVert.main.injEq, TightVert.subS.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        constructor
        · intro ha0
          exact ⟨⟨(r, j), hjr⟩, Fin.ext ha0.symm, rfl, rfl⟩
        · rintro ⟨_, ha0, _, _⟩
          exact congrArg Fin.val ha0.symm
      | subT r j hjr =>
        simp only [tightArc, Prod.mk.injEq, TightVert.main.injEq, TightVert.subT.injEq,
          reduceCtorEq, and_false, exists_false, false_or, or_false]
        constructor
        · rintro ⟨ha, _⟩
          exact ⟨⟨(r, j), hjr⟩, Fin.ext ha.symm, rfl, rfl⟩
        · rintro ⟨⟨⟨r', j'⟩, hjr'⟩, ha, rfl, rfl⟩
          have ha' := congrArg Fin.val ha.symm
          dsimp at ha'
          exact ⟨ha', by omega⟩
    | subS r j hjr =>
      cases v with
      | main b =>
        simp only [tightArc, Prod.mk.injEq, TightVert.main.injEq, TightVert.subS.injEq,
          reduceCtorEq, false_and, and_false, exists_false, false_or, or_false]
        constructor
        · intro hb
          exact ⟨⟨(r, j), hjr⟩, ⟨rfl, rfl⟩, Fin.ext hb.symm⟩
        · rintro ⟨⟨⟨r', j'⟩, hjr'⟩, ⟨rfl, rfl⟩, hb⟩
          exact congrArg Fin.val hb.symm
      | subS _ _ _ => simp [tightArc]
      | subT _ _ _ => simp [tightArc]
    | subT r j hjr =>
      cases v with
      | main b =>
        simp only [tightArc, Prod.mk.injEq, TightVert.main.injEq, TightVert.subT.injEq,
          reduceCtorEq, false_and, and_false, exists_false, false_or]
        constructor
        · intro hb
          exact ⟨⟨(r, j), hjr⟩, ⟨rfl, rfl⟩, Fin.ext hb.symm⟩
        · rintro ⟨_, _, hb⟩
          exact congrArg Fin.val hb.symm
      | subS _ _ _ => simp [tightArc]
      | subT _ _ _ => simp [tightArc]
  -- Pairwise disjointness of the 6 families.
  have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    simp [tightSource] at h
  have hd12_3 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
  have hd123_4 : Disjoint (A1 ∪ A2 ∪ A3) A4 := Finset.disjoint_left.mpr fun p h123 h4 ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h4
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp [tightSink] at h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
    · obtain ⟨q', hq', h⟩ := Finset.mem_image.mp h3
      have hbq := (Finset.mem_filter.mp hq').2.2.2.1
      have h2 := congrArg Fin.val (TightVert.main.inj (Prod.mk.inj h).2)
      dsimp [tightSink] at h2
      omega
  have hd1234_5 : Disjoint (A1 ∪ A2 ∪ A3 ∪ A4) A5 := Finset.disjoint_left.mpr fun p h1234 h5 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h5
    rcases Finset.mem_union.mp h1234 with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h3; simp at h
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h4; simp [tightSink] at h
  have hd12345_6 : Disjoint (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) A6 :=
    Finset.disjoint_left.mpr fun p h12345 h6 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h6
      rcases Finset.mem_union.mp h12345 with h1234 | h5
      · rcases Finset.mem_union.mp h1234 with h123 | h4
        · rcases Finset.mem_union.mp h123 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp [tightSource] at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h3; simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h4; simp at h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h5; simp at h
  -- Cardinalities of the 6 arc families.
  have hc1 : A1.card = ℓ * (ℓ + 1) / 2 := by
    rw [Finset.card_image_of_injective _ fun x y h ↦ by
      have := TightVert.subS.inj (Prod.mk.inj h).2
      exact Subtype.ext (Prod.ext this.1 this.2)]
    simpa using card_lowerTri_le ℓ
  have hc2 : A2.card = ℓ * (ℓ + 1) / 2 := by
    rw [Finset.card_image_of_injective _ fun x y h ↦ by
      have := TightVert.subS.inj (Prod.mk.inj h).1
      exact Subtype.ext (Prod.ext this.1 this.2)]
    simpa using card_lowerTri_le ℓ
  have hc4 : A4.card = ℓ := by
    rw [Finset.card_image_of_injective _ fun r₁ r₂ h ↦ by
      have := congrArg Fin.val (TightVert.main.inj (Prod.mk.inj h).1)
      dsimp at this
      exact Fin.ext (by omega)]
    exact Finset.card_fin ℓ
  have hc5 : A5.card = ℓ * (ℓ - 1) / 2 := by
    rw [Finset.card_image_of_injective _ fun x y h ↦ by
      have := TightVert.subT.inj (Prod.mk.inj h).2
      exact Subtype.ext (Prod.ext this.1 this.2)]
    simpa using card_lowerTri_lt ℓ
  have hc6 : A6.card = ℓ * (ℓ - 1) / 2 := by
    rw [Finset.card_image_of_injective _ fun x y h ↦ by
      have := TightVert.subT.inj (Prod.mk.inj h).1
      exact Subtype.ext (Prod.ext this.1 this.2)]
    simpa using card_lowerTri_lt ℓ
  have hc3 : A3.card = q * ℓ - ℓ * (ℓ + 1) / 2 := by
    rw [Finset.card_image_of_injective _ fun p₁ p₂ h ↦
      Prod.ext (TightVert.main.inj (Prod.mk.inj h).1) (TightVert.main.inj (Prod.mk.inj h).2)]
    have hbij : ((Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))).filter fun p ↦
        1 ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ q ∧ p.2.val - p.1.val ≤ ℓ).card =
        ∑ r : Fin ℓ, (q - (r.val + 1)) := by
      have hunion : ((Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))).filter fun p ↦
          1 ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ q ∧ p.2.val - p.1.val ≤ ℓ) =
          Finset.univ.biUnion fun r : Fin ℓ ↦
            (Finset.univ : Finset (Fin (q - (r.val + 1)))).image fun a ↦
              (⟨a.val + 1, by omega⟩, ⟨a.val + 1 + (r.val + 1), by omega⟩) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨ha1, hab, hbq, hdiff⟩
          refine ⟨⟨b.val - a.val - 1, by omega⟩, ⟨a.val - 1, by dsimp; omega⟩, ?_, ?_⟩ <;>
            dsimp <;> omega
        · rintro ⟨r, x, hxa, hxb⟩
          omega
      rw [hunion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.card_image_of_injective _ fun x y h ↦ by
          have := congrArg Fin.val (Prod.mk.inj h).1
          dsimp at this
          exact Fin.ext (by omega), Finset.card_fin]
      · intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨x₂, _, h⟩ := Finset.mem_image.mp hp₂
        have h1 := congrArg Fin.val (Prod.mk.inj h).1
        have h2 := congrArg Fin.val (Prod.mk.inj h).2
        dsimp at h1 h2
        exact hne (Fin.ext (by omega))
    rw [hbij]
    have hsum : ∑ r : Fin ℓ, (q - (r.val + 1)) = q * ℓ - ℓ * (ℓ + 1) / 2 := by
      have hle : ∀ r : Fin ℓ, r.val + 1 ≤ q := fun r ↦ by omega
      have hadd : (∑ r : Fin ℓ, (q - (r.val + 1))) + (∑ r : Fin ℓ, (r.val + 1)) = q * ℓ := by
        rw [← Finset.sum_add_distrib]
        calc ∑ r : Fin ℓ, (q - (r.val + 1) + (r.val + 1))
            = ∑ _r : Fin ℓ, q := Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hle r)
          _ = ℓ * q := by simp
          _ = q * ℓ := mul_comm _ _
      have htri : ∑ r : Fin ℓ, (r.val + 1) = ℓ * (ℓ + 1) / 2 := by
        have h2 := two_mul_sum_fin_succ ℓ
        omega
      omega
    exact hsum
  rw [hpart, Finset.card_union_of_disjoint hd12345_6, Finset.card_union_of_disjoint hd1234_5,
    Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12, hc1, hc2, hc3, hc4, hc5, hc6]
  have h1 := lowerTri_le_add_lt ℓ
  have h2 := lowerTri_le_eq_lt_add ℓ
  have hle : ℓ * (ℓ + 1) / 2 ≤ q * ℓ := by
    have : ℓ * (ℓ + 1) ≤ 2 * (q * ℓ) := by nlinarith
    omega
  omega

private theorem tightGraph_adj_of_arc {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) {u v : TightVert ℓ q}
    (h : tightArc ℓ q u v) : (tightGraph ℓ q hℓq).Adj u v :=
  Or.inl h

/-- Construct the forward internal jump walk along vertices `x, x + step, x + 2*step, ...`
from `TightVert.main x` to `tightSink ℓ q`, belonging to path `(r, j)` with `step = r.val + 1`. -/
private def jumpWalkToSink {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) (r : Fin ℓ)
    (x : ℕ) (hx1 : 1 ≤ x) (hxq : x ≤ q) :
    (tightGraph ℓ q hℓq).Walk (TightVert.main ⟨x, by omega⟩) (tightSink ℓ q) :=
  if hstep : x + (r.val + 1) ≤ q then
    SimpleGraph.Walk.cons
      (tightGraph_adj_of_arc hℓq (show tightArc ℓ q (TightVert.main ⟨x, by omega⟩)
        (TightVert.main ⟨x + (r.val + 1), by omega⟩) from
        Or.inl ⟨hx1, by dsimp; omega, hstep, by dsimp; omega⟩))
      (jumpWalkToSink hℓq r (x + (r.val + 1)) (by omega) hstep)
  else
    if heq : q - x = r.val then
      SimpleGraph.Walk.cons
        (tightGraph_adj_of_arc hℓq (show tightArc ℓ q (TightVert.main ⟨x, by omega⟩)
          (tightSink ℓ q) from Or.inr ⟨rfl, r, by dsimp; omega, hx1⟩))
        SimpleGraph.Walk.nil
    else
      SimpleGraph.Walk.cons
        (tightGraph_adj_of_arc hℓq (show tightArc ℓ q (TightVert.main ⟨x, by omega⟩)
          (TightVert.subT r ⟨q - x, by omega⟩ (by dsimp; omega)) from ⟨by dsimp; omega, hx1⟩))
        (SimpleGraph.Walk.cons
          (tightGraph_adj_of_arc hℓq (show tightArc ℓ q
            (TightVert.subT r ⟨q - x, by omega⟩ (by dsimp; omega)) (tightSink ℓ q) from rfl))
          SimpleGraph.Walk.nil)
termination_by q - x
decreasing_by omega

/-- All internal vertices on `jumpWalkToSink` have strictly higher `tightLevel` than `x`,
so `jumpWalkToSink` is a simple path whose arcs all increase `tightLevel` and carry step `r` and
congruence class `x % (r + 1)`. -/
private theorem jumpWalkToSink_props {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) (r : Fin ℓ)
    (x : ℕ) (hx1 : 1 ≤ x) (hxq : x ≤ q) :
    (∀ v ∈ (jumpWalkToSink hℓq r x hx1 hxq).support,
      v = TightVert.main ⟨x, by omega⟩ ∨
        tightLevel (TightVert.main (ℓ := ℓ) (q := q) ⟨x, by omega⟩) < tightLevel v) ∧
    (jumpWalkToSink hℓq r x hx1 hxq).IsPath ∧
    (∀ e ∈ (jumpWalkToSink hℓq r x hx1 hxq).edges,
      (∃ a b : Fin (q + 2), e = s(TightVert.main a, TightVert.main b) ∧
        ((1 ≤ a.val ∧ b.val ≤ q ∧ b.val - a.val = r.val + 1 ∧
            a.val % (r.val + 1) = x % (r.val + 1)) ∨
         (b.val = q + 1 ∧ a.val = q - r.val ∧ a.val % (r.val + 1) = x % (r.val + 1)))) ∨
      (∃ (j' : Fin ℓ) (hlt : j'.val < r.val),
        (e = s(TightVert.main ⟨q - j'.val, by omega⟩, TightVert.subT r j' hlt) ∨
         e = s(TightVert.subT r j' hlt, tightSink ℓ q)) ∧
        (q - j'.val) % (r.val + 1) = x % (r.val + 1))) := by
  unfold jumpWalkToSink
  split_ifs with hstep heq
  · obtain ⟨hsupp, hpath, hedges⟩ := jumpWalkToSink_props hℓq r (x + (r.val + 1)) (by omega) hstep
    have hlev_lt : tightLevel (TightVert.main (ℓ := ℓ) (q := q) ⟨x, by omega⟩) <
        tightLevel (TightVert.main (ℓ := ℓ) (q := q) ⟨x + (r.val + 1), by omega⟩) :=
      tightLevel_lt_of_tightArc hℓq (show tightArc ℓ q
        (TightVert.main ⟨x, by omega⟩) (TightVert.main ⟨x + (r.val + 1), by omega⟩) from
        Or.inl ⟨hx1, by dsimp; omega, hstep, by dsimp; omega⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · rcases hsupp v hv' with rfl | hlt
        · exact Or.inr hlev_lt
        · exact Or.inr (hlev_lt.trans hlt)
    · refine SimpleGraph.Walk.IsPath.cons hpath fun hmem ↦ ?_
      rcases hsupp _ hmem with heq' | hlt
      · have := congrArg Fin.val (TightVert.main.inj heq'); dsimp at this; omega
      · exact lt_irrefl _ (hlev_lt.trans hlt)
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inl ⟨⟨x, by omega⟩, ⟨x + (r.val + 1), by omega⟩, rfl,
          Or.inl ⟨hx1, hstep, by dsimp; omega, rfl⟩⟩
      · have hmod : (x + (r.val + 1)) % (r.val + 1) = x % (r.val + 1) := Nat.add_mod_right _ _
        rcases hedges e he' with ⟨a, b, rfl, h⟩ | ⟨j', hlt, hdisj, hm⟩
        · exact Or.inl ⟨a, b, rfl, h.imp
            (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4.trans hmod⟩)
            (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hmod⟩)⟩
        · exact Or.inr ⟨j', hlt, hdisj, hm.trans hmod⟩
  · have hlev_lt : tightLevel (TightVert.main (ℓ := ℓ) (q := q) ⟨x, by omega⟩) <
        tightLevel (tightSink ℓ q) :=
      tightLevel_lt_of_tightArc hℓq (show tightArc ℓ q
        (TightVert.main ⟨x, by omega⟩) (tightSink ℓ q) from
        Or.inr ⟨rfl, r, by dsimp; omega, hx1⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv'
        subst hv'
        exact Or.inr hlev_lt
    · refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil fun hmem ↦ ?_
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
      exact lt_irrefl _ (hmem ▸ hlev_lt)
    · intro e he
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
      subst he
      exact Or.inl ⟨⟨x, by omega⟩, ⟨q + 1, by omega⟩, rfl, Or.inr ⟨rfl, by dsimp; omega, rfl⟩⟩
  · let jEnd : Fin ℓ := ⟨q - x, by omega⟩
    have hlt : jEnd.val < r.val := by dsimp [jEnd]; omega
    have hlev1 : tightLevel (TightVert.main (ℓ := ℓ) (q := q) ⟨x, by omega⟩) <
        tightLevel (TightVert.subT r jEnd hlt) :=
      tightLevel_lt_of_tightArc hℓq (show tightArc ℓ q
        (TightVert.main ⟨x, by omega⟩) (TightVert.subT r jEnd hlt) from
        ⟨by dsimp [jEnd]; omega, hx1⟩)
    have hlev2 : tightLevel (TightVert.subT r jEnd hlt) < tightLevel (tightSink ℓ q) :=
      tightLevel_lt_of_tightArc hℓq (show tightArc ℓ q
        (TightVert.subT r jEnd hlt) (tightSink ℓ q) from rfl)
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hlev1
      · exact Or.inr (hlev1.trans hlev2)
    · refine SimpleGraph.Walk.IsPath.cons
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil fun hm ↦ ?_) fun hm ↦ ?_
      · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hm
        exact lt_irrefl _ (hm ▸ hlev2)
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · exact lt_irrefl _ (hm ▸ hlev1)
        · exact lt_irrefl _ (hm ▸ hlev1.trans hlev2)
    · intro e he
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      have hqx : q - jEnd.val = x := by dsimp [jEnd]; omega
      rcases he with rfl | rfl
      · exact Or.inr ⟨jEnd, hlt, Or.inl (by congr 2; exact Fin.ext hqx.symm), by rw [hqx]⟩
      · exact Or.inr ⟨jEnd, hlt, Or.inr rfl, by rw [hqx]⟩
termination_by q - x
decreasing_by omega

/-- Full $st$-path $P_{r, j}$ in `tightGraph ℓ q` for `0 ≤ j ≤ r < ℓ`. -/
private def tightPath {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) (r j : Fin ℓ) (hjr : j.val ≤ r.val) :
    (tightGraph ℓ q hℓq).Walk (tightSource ℓ q) (tightSink ℓ q) :=
  let h1 : (tightGraph ℓ q hℓq).Adj (tightSource ℓ q) (TightVert.subS r j hjr) := Or.inl rfl
  let h2 : (tightGraph ℓ q hℓq).Adj (TightVert.subS r j hjr)
      (TightVert.main ⟨j.val + 1, by omega⟩) := Or.inl rfl
  SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
    (jumpWalkToSink hℓq r (j.val + 1) (by omega) (by omega)))

/-- Predicate that every step of a walk follows the forward orientation `tightArc`. -/
private def IsForwardWalk {ℓ q : ℕ} {hℓq : 2 * ℓ ≤ q} :
    ∀ {u v : TightVert ℓ q}, (tightGraph ℓ q hℓq).Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := x) _ rest => tightArc ℓ q u x ∧ IsForwardWalk rest

private theorem isForwardWalk_jumpWalkToSink {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) (r : Fin ℓ)
    (x : ℕ) (hx1 : 1 ≤ x) (hxq : x ≤ q) :
    IsForwardWalk (jumpWalkToSink hℓq r x hx1 hxq) := by
  unfold jumpWalkToSink
  split_ifs with hstep heq
  · exact ⟨Or.inl ⟨hx1, by dsimp; omega, hstep, by dsimp; omega⟩,
      isForwardWalk_jumpWalkToSink hℓq r (x + (r.val + 1)) (by omega) hstep⟩
  · exact ⟨Or.inr ⟨rfl, r, by dsimp; omega, hx1⟩, trivial⟩
  · exact ⟨⟨by dsimp; omega, hx1⟩, rfl, trivial⟩
termination_by q - x
decreasing_by omega

private theorem isForwardWalk_tightPath {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) (r j : Fin ℓ)
    (hjr : j.val ≤ r.val) :
    IsForwardWalk (tightPath hℓq r j hjr) :=
  ⟨rfl, rfl, isForwardWalk_jumpWalkToSink hℓq r (j.val + 1) (by omega) (by omega)⟩

/-- Any downward-closed vertex cut `S` under `tightArc` separating `s` from `t` has at most `k`
crossing edges in `tightGraph`. -/
private theorem card_undirectedCutEdges_tightGraph_le {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q)
    {S : Finset (TightVert ℓ q)}
    (hdown : ∀ u v, tightArc ℓ q u v → v ∈ S → u ∈ S) :
    (undirectedCutEdges (tightGraph ℓ q hℓq) S).card ≤ ℓ * (ℓ + 1) / 2 := by
  classical
  let idxType := {p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val}
  have hcover : ∀ u v, tightArc ℓ q u v → ∃ p : idxType,
      s(u, v) ∈ (tightPath hℓq p.1.1 p.1.2 p.2).edges := by
    have hjump_edge : ∀ (r : Fin ℓ) (x : ℕ) (hx1 : 1 ≤ x) (hxq : x ≤ q),
        ∀ (a : ℕ) (ha1 : x ≤ a) (haq : a ≤ q) (hmod : (a - x) % (r.val + 1) = 0),
        (∀ hnext : a + (r.val + 1) ≤ q,
          s(TightVert.main ⟨a, by omega⟩, TightVert.main ⟨a + (r.val + 1), by omega⟩) ∈
            (jumpWalkToSink hℓq r x hx1 hxq).edges) ∧
        (a = q - r.val →
          s(TightVert.main ⟨a, by omega⟩, tightSink ℓ q) ∈
            (jumpWalkToSink hℓq r x hx1 hxq).edges) ∧
        (∀ (j' : Fin ℓ) (hlt : j'.val < r.val), a = q - j'.val →
          s(TightVert.main ⟨a, by omega⟩, TightVert.subT r j' hlt) ∈
            (jumpWalkToSink hℓq r x hx1 hxq).edges ∧
          s(TightVert.subT r j' hlt, tightSink ℓ q) ∈
            (jumpWalkToSink hℓq r x hx1 hxq).edges) := by
      intro r x hx1 hxq
      suffices ∀ d : ℕ, ∀ x : ℕ, (hx1 : 1 ≤ x) → (hxq : x ≤ q) → q - x = d →
          ∀ (a : ℕ) (ha1 : x ≤ a) (haq : a ≤ q) (hmod : (a - x) % (r.val + 1) = 0),
          (∀ hnext : a + (r.val + 1) ≤ q,
            s(TightVert.main ⟨a, by omega⟩, TightVert.main ⟨a + (r.val + 1), by omega⟩) ∈
              (jumpWalkToSink hℓq r x hx1 hxq).edges) ∧
          (a = q - r.val →
            s(TightVert.main ⟨a, by omega⟩, tightSink ℓ q) ∈
              (jumpWalkToSink hℓq r x hx1 hxq).edges) ∧
          (∀ (j' : Fin ℓ) (hlt : j'.val < r.val), a = q - j'.val →
            s(TightVert.main ⟨a, by omega⟩, TightVert.subT r j' hlt) ∈
              (jumpWalkToSink hℓq r x hx1 hxq).edges ∧
            s(TightVert.subT r j' hlt, tightSink ℓ q) ∈
              (jumpWalkToSink hℓq r x hx1 hxq).edges) from
        this (q - x) x hx1 hxq rfl
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro x hx1 hxq hd a ha1 haq hmod
        unfold jumpWalkToSink
        by_cases hax : a = x
        · subst hax
          split_ifs with hstep heq
          · refine ⟨fun _ ↦ List.mem_cons_self, fun ha' ↦ by omega, fun j' hlt ha' ↦ by omega⟩
          · refine ⟨fun hnext ↦ by omega, fun _ ↦ List.mem_cons_self, fun j' hlt ha' ↦ by omega⟩
          · refine ⟨fun hnext ↦ by omega, fun ha' ↦ by omega, fun j' hlt ha' ↦ ?_⟩
            rcases j' with ⟨jval, hjlt⟩
            have hjeq : jval = q - a := by dsimp at ha'; omega
            subst hjeq
            exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · have hax_ge : x + (r.val + 1) ≤ a := by
            have hpos : 0 < a - x := by omega
            have hdvd : r.val + 1 ∣ a - x := Nat.dvd_of_mod_eq_zero hmod
            have hle := Nat.le_of_dvd hpos hdvd
            omega
          have hstep : x + (r.val + 1) ≤ q := by omega
          simp only [hstep, ↓reduceDIte]
          have hmod' : (a - (x + (r.val + 1))) % (r.val + 1) = 0 := by
            have heq' : a - x = (a - (x + (r.val + 1))) + (r.val + 1) := by omega
            rw [heq', Nat.add_mod_right] at hmod
            exact hmod
          obtain ⟨h1, h2, h3⟩ := ih (q - (x + (r.val + 1))) (by omega)
            (x + (r.val + 1)) (by omega) hstep rfl a hax_ge haq hmod'
          exact ⟨fun hn ↦ List.mem_cons_of_mem _ (h1 hn),
            fun ha' ↦ List.mem_cons_of_mem _ (h2 ha'),
            fun j' hlt ha' ↦ ⟨List.mem_cons_of_mem _ (h3 j' hlt ha').1,
              List.mem_cons_of_mem _ (h3 j' hlt ha').2⟩⟩
    intro u v huv
    cases u with
    | main a =>
      cases v with
      | main b =>
        rcases huv with ⟨ha1, hab, hbq, hdiff⟩ | ⟨hb, r, ha, ha1⟩
        · let r : Fin ℓ := ⟨b.val - a.val - 1, by omega⟩
          let jVal : ℕ := (a.val - 1) % (r.val + 1)
          have hrpos : 0 < r.val + 1 := by omega
          have hjlt : jVal < r.val + 1 := Nat.mod_lt (a.val - 1) hrpos
          let j : Fin ℓ := ⟨jVal, by omega⟩
          have hjr : j.val ≤ r.val := by dsimp [j]; omega
          refine ⟨⟨(r, j), hjr⟩, ?_⟩
          simp only [tightPath]
          refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          have hle : j.val + 1 ≤ a.val := by
            have := Nat.mod_le (a.val - 1) (r.val + 1); dsimp [j, jVal]; omega
          have hmod : (a.val - (j.val + 1)) % (r.val + 1) = 0 := by
            have hdiv : a.val - (j.val + 1) = (r.val + 1) * ((a.val - 1) / (r.val + 1)) := by
              have := Nat.div_add_mod (a.val - 1) (r.val + 1)
              dsimp [j, jVal]
              omega
            rw [hdiv, Nat.mul_mod_right]
          have hmem := (hjump_edge r (j.val + 1) (by omega) (by omega) a.val hle
            (by omega) hmod).1 (by dsimp [r]; omega)
          have hr_val : r.val = b.val - a.val - 1 := rfl
          have hb_eq : (⟨a.val + (r.val + 1), by omega⟩ : Fin (q + 2)) = b :=
            Fin.ext (by dsimp; omega)
          have hsym : s(TightVert.main (ℓ := ℓ) ⟨a.val, by omega⟩,
              TightVert.main (ℓ := ℓ) ⟨a.val + (r.val + 1), by omega⟩) =
              s(TightVert.main a, TightVert.main b) := by
            rw [hb_eq]
          exact hsym ▸ hmem
        · let jVal : ℕ := (a.val - 1) % (r.val + 1)
          have hrpos : 0 < r.val + 1 := by omega
          have hjlt : jVal < r.val + 1 := Nat.mod_lt (a.val - 1) hrpos
          let j : Fin ℓ := ⟨jVal, by omega⟩
          have hjr : j.val ≤ r.val := by dsimp [j]; omega
          refine ⟨⟨(r, j), hjr⟩, ?_⟩
          simp only [tightPath]
          refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          have hle : j.val + 1 ≤ a.val := by
            have := Nat.mod_le (a.val - 1) (r.val + 1); dsimp [j, jVal]; omega
          have hmod : (a.val - (j.val + 1)) % (r.val + 1) = 0 := by
            have hdiv : a.val - (j.val + 1) = (r.val + 1) * ((a.val - 1) / (r.val + 1)) := by
              have := Nat.div_add_mod (a.val - 1) (r.val + 1)
              dsimp [j, jVal]
              omega
            rw [hdiv, Nat.mul_mod_right]
          have hmem := (hjump_edge r (j.val + 1) (by omega) (by omega) a.val hle
            (by omega) hmod).2.1 ha
          have hb_eq : tightSink ℓ q = TightVert.main b := by
            simp only [tightSink, TightVert.main.injEq]
            exact Fin.ext hb.symm
          have hsym : s(TightVert.main (ℓ := ℓ) ⟨a.val, by omega⟩, tightSink ℓ q) =
              s(TightVert.main a, TightVert.main b) := by
            rw [hb_eq]
          exact hsym ▸ hmem
      | subS r j hjr =>
        refine ⟨⟨(r, j), hjr⟩, ?_⟩
        have ha0 : TightVert.main a = tightSource ℓ q := by
          simp only [tightSource, TightVert.main.injEq]
          exact Fin.ext huv
        rw [ha0]
        exact List.mem_cons_self
      | subT r j' hlt =>
        obtain ⟨ha, ha1⟩ := huv
        let jVal : ℕ := (a.val - 1) % (r.val + 1)
        have hrpos : 0 < r.val + 1 := by omega
        have hjlt : jVal < r.val + 1 := Nat.mod_lt (a.val - 1) hrpos
        let j : Fin ℓ := ⟨jVal, by omega⟩
        have hjr : j.val ≤ r.val := by dsimp [j]; omega
        refine ⟨⟨(r, j), hjr⟩, ?_⟩
        simp only [tightPath]
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        have hle : j.val + 1 ≤ a.val := by
          have := Nat.mod_le (a.val - 1) (r.val + 1); dsimp [j, jVal]; omega
        have hmod : (a.val - (j.val + 1)) % (r.val + 1) = 0 := by
          have hdiv : a.val - (j.val + 1) = (r.val + 1) * ((a.val - 1) / (r.val + 1)) := by
            have := Nat.div_add_mod (a.val - 1) (r.val + 1)
            dsimp [j, jVal]
            omega
          rw [hdiv, Nat.mul_mod_right]
        exact (hjump_edge r (j.val + 1) (by omega) (by omega) a.val hle (by omega) hmod).2.2
          j' hlt ha |>.1
    | subS r j hjr =>
      cases v with
      | main b =>
        refine ⟨⟨(r, j), hjr⟩, ?_⟩
        have hb : TightVert.main (ℓ := ℓ) b = TightVert.main (ℓ := ℓ) ⟨j.val + 1, by omega⟩ := by
          simp only [TightVert.main.injEq]
          exact Fin.ext huv
        rw [hb]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      | subS _ _ _ => exact huv.elim
      | subT _ _ _ => exact huv.elim
    | subT r j' hlt =>
      cases v with
      | main b =>
        let aVal : ℕ := q - j'.val
        have ha1 : 1 ≤ aVal := by dsimp [aVal]; omega
        let jVal : ℕ := (aVal - 1) % (r.val + 1)
        have hrpos : 0 < r.val + 1 := by omega
        have hjlt : jVal < r.val + 1 := Nat.mod_lt (aVal - 1) hrpos
        let j : Fin ℓ := ⟨jVal, by omega⟩
        have hjr : j.val ≤ r.val := by dsimp [j]; omega
        refine ⟨⟨(r, j), hjr⟩, ?_⟩
        simp only [tightPath]
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        have hle : j.val + 1 ≤ aVal := by
          have := Nat.mod_le (aVal - 1) (r.val + 1); dsimp [j, jVal]; omega
        have hmod : (aVal - (j.val + 1)) % (r.val + 1) = 0 := by
          have hdiv : aVal - (j.val + 1) = (r.val + 1) * ((aVal - 1) / (r.val + 1)) := by
            have := Nat.div_add_mod (aVal - 1) (r.val + 1)
            dsimp [j, jVal]
            omega
          rw [hdiv, Nat.mul_mod_right]
        have hmem := (hjump_edge r (j.val + 1) (by omega) (by omega) aVal hle (by omega) hmod).2.2
          j' hlt rfl |>.2
        have hb_eq : tightSink ℓ q = TightVert.main b := by
          simp only [tightSink, TightVert.main.injEq]
          exact Fin.ext huv.symm
        have hsym : s(TightVert.subT r j' hlt, tightSink ℓ q) =
            s(TightVert.subT r j' hlt, TightVert.main b) := by
          rw [hb_eq]
        exact hsym ▸ hmem
      | subS _ _ _ => exact huv.elim
      | subT _ _ _ => exact huv.elim
  have hwalk_cross_le : ∀ {u v : TightVert ℓ q} (w : (tightGraph ℓ q hℓq).Walk u v),
      IsForwardWalk w →
      ((w.edges.toFinset).filter fun e ↦ e ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S).card ≤
        if u ∈ S then 1 else 0 := by
    intro u v w
    induction w with
    | nil =>
      intro _
      simp
    | @cons u x v hux rest ih =>
      rintro ⟨harc, hrest⟩
      have hih := ih hrest
      have hsub : ((SimpleGraph.Walk.cons hux rest).edges.toFinset.filter
          fun e ↦ e ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S) ⊆
          (if s(u, x) ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S then {s(u, x)} else ∅) ∪
          (rest.edges.toFinset.filter fun e ↦ e ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S) := by
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons] at he1
        rcases Finset.mem_insert.mp he1 with rfl | he1'
        · exact Finset.mem_union_left _ (by simp [he2])
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he1', he2⟩)
      have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      by_cases huS : u ∈ S
      · by_cases hxS : x ∈ S
        · have hnotcut : s(u, x) ∉ undirectedCutEdges (tightGraph ℓ q hℓq) S := by
            rw [mem_undirectedCutEdges]
            simp [huS, hxS]
          simp only [hnotcut, ↓reduceIte, Finset.card_empty, zero_add] at hcard_le
          simp only [huS, hxS, ↓reduceIte] at hih ⊢
          omega
        · have hcut : s(u, x) ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S :=
            mem_undirectedCutEdges.mpr ⟨hux, Or.inl ⟨huS, hxS⟩⟩
          simp only [hcut, ↓reduceIte, Finset.card_singleton] at hcard_le
          simp only [huS, hxS, ↓reduceIte] at hih ⊢
          omega
      · have hxS : x ∉ S := fun hx ↦ huS (hdown u x harc hx)
        have hnotcut : s(u, x) ∉ undirectedCutEdges (tightGraph ℓ q hℓq) S := by
          rw [mem_undirectedCutEdges]
          simp [huS, hxS]
        simp only [hnotcut, ↓reduceIte, Finset.card_empty, zero_add] at hcard_le
        simp only [huS, hxS, ↓reduceIte] at hih ⊢
        omega
  have hsub_union : undirectedCutEdges (tightGraph ℓ q hℓq) S ⊆
      (Finset.univ : Finset idxType).biUnion fun p ↦
        ((tightPath hℓq p.1.1 p.1.2 p.2).edges.toFinset).filter
          fun e ↦ e ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj := (mem_undirectedCutEdges.mp he).1
      rcases hadj with hxy | hyx
      · obtain ⟨p, hp⟩ := hcover x y hxy
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, he⟩⟩
      · obtain ⟨p, hp⟩ := hcover y x hyx
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by simpa only [Sym2.eq_swap] using hp), he⟩⟩
  calc (undirectedCutEdges (tightGraph ℓ q hℓq) S).card
      ≤ ((Finset.univ : Finset idxType).biUnion fun p ↦
          ((tightPath hℓq p.1.1 p.1.2 p.2).edges.toFinset).filter
            fun e ↦ e ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S).card :=
        Finset.card_le_card hsub_union
    _ ≤ ∑ p : idxType, (((tightPath hℓq p.1.1 p.1.2 p.2).edges.toFinset).filter
          fun e ↦ e ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : idxType, 1 := Finset.sum_le_sum fun p _ ↦
        (hwalk_cross_le _ (isForwardWalk_tightPath hℓq p.1.1 p.1.2 p.2)).trans
          (by split_ifs <;> omega)
    _ = Fintype.card idxType := by simp
    _ = ℓ * (ℓ + 1) / 2 := card_lowerTri_le ℓ

/-- The subdivided tight-example graph $G_\ell$ is minimally $k$-$st$-edge-connected for
$k = \ell(\ell+1)/2$ whenever $2\ell \le q$ (`main.tex:288, 298`). -/
theorem isMinimallyEdgeConnected_tightGraph {ℓ q : ℕ} (hℓq : 2 * ℓ ≤ q) :
    IsMinimallyEdgeConnected (tightGraph ℓ q hℓq) (tightSource ℓ q) (tightSink ℓ q)
      (ℓ * (ℓ + 1) / 2) := by
  classical
  let idxType := {p : Fin ℓ × Fin ℓ // p.2.val ≤ p.1.val}
  let idxEquiv : Fin (ℓ * (ℓ + 1) / 2) ≃ idxType :=
    (Fintype.equivFinOfCardEq (card_lowerTri_le ℓ)).symm
  -- Step 1: `k` pairwise edge-disjoint simple `s`-`t` paths.
  have hpaths : HasEdgeDisjointPaths (tightGraph ℓ q hℓq) (tightSource ℓ q) (tightSink ℓ q)
      (ℓ * (ℓ + 1) / 2) := by
    rw [hasEdgeDisjointPaths_iff]
    let W : Fin (ℓ * (ℓ + 1) / 2) →
        (tightGraph ℓ q hℓq).Walk (tightSource ℓ q) (tightSink ℓ q) :=
      fun i ↦ tightPath hℓq (idxEquiv i).1.1 (idxEquiv i).1.2 (idxEquiv i).2
    refine ⟨W, fun i ↦ ?_, fun i j hij e hei hej ↦ ?_⟩
    · set p := idxEquiv i
      obtain ⟨hsupp, hjp, -⟩ := jumpWalkToSink_props hℓq p.1.1 (p.1.2.val + 1) (by omega) (by omega)
      have hlev_subS : tightLevel (TightVert.subS p.1.1 p.1.2 p.2) <
          tightLevel (TightVert.main (ℓ := ℓ) (q := q) ⟨p.1.2.val + 1, by omega⟩) :=
        tightLevel_lt_of_tightArc hℓq (show tightArc ℓ q
          (TightVert.subS p.1.1 p.1.2 p.2) (TightVert.main ⟨p.1.2.val + 1, by omega⟩) from rfl)
      have hlev_src : tightLevel (tightSource ℓ q) <
          tightLevel (TightVert.subS p.1.1 p.1.2 p.2) :=
        tightLevel_lt_of_tightArc hℓq (show tightArc ℓ q
          (tightSource ℓ q) (TightVert.subS p.1.1 p.1.2 p.2) from rfl)
      refine SimpleGraph.Walk.IsPath.cons
        (SimpleGraph.Walk.IsPath.cons hjp fun hmem ↦ ?_) fun hmem ↦ ?_
      · rcases hsupp _ hmem with heq | hlt
        · simp at heq
        · exact lt_irrefl _ (hlev_subS.trans hlt)
      · rcases List.mem_cons.mp hmem with heq | hmem'
        · simp [tightSource] at heq
        · rcases hsupp _ hmem' with heq | hlt
          · have := congrArg Fin.val (TightVert.main.inj heq); simp at this
          · exact lt_irrefl _ (hlev_src.trans (hlev_subS.trans hlt))
    · -- Uniqueness of `(r, j)` from any edge `e` on `tightPath`.
      have hedge_id : ∀ (p₁ p₂ : idxType),
          e ∈ (tightPath hℓq p₁.1.1 p₁.1.2 p₁.2).edges →
          e ∈ (tightPath hℓq p₂.1.1 p₂.1.2 p₂.2).edges → p₁ = p₂ := by
        intro p₁ p₂ h₁ h₂
        have hcls : ∀ p : idxType, e ∈ (tightPath hℓq p.1.1 p.1.2 p.2).edges →
            e = s(tightSource ℓ q, TightVert.subS p.1.1 p.1.2 p.2) ∨
            e = s(TightVert.subS p.1.1 p.1.2 p.2, TightVert.main ⟨p.1.2.val + 1, by omega⟩) ∨
            (∃ a b : Fin (q + 2), e = s(TightVert.main a, TightVert.main b) ∧
              ((1 ≤ a.val ∧ b.val ≤ q ∧ b.val - a.val = p.1.1.val + 1 ∧
                  a.val % (p.1.1.val + 1) = (p.1.2.val + 1) % (p.1.1.val + 1)) ∨
               (b.val = q + 1 ∧ a.val = q - p.1.1.val ∧
                  a.val % (p.1.1.val + 1) = (p.1.2.val + 1) % (p.1.1.val + 1)))) ∨
            (∃ (j' : Fin ℓ) (hlt : j'.val < p.1.1.val),
              (e = s(TightVert.main ⟨q - j'.val, by omega⟩, TightVert.subT p.1.1 j' hlt) ∨
               e = s(TightVert.subT p.1.1 j' hlt, tightSink ℓ q)) ∧
              (q - j'.val) % (p.1.1.val + 1) = (p.1.2.val + 1) % (p.1.1.val + 1)) := by
          intro p hp
          change e ∈ s(tightSource ℓ q, TightVert.subS p.1.1 p.1.2 p.2) ::
            s(TightVert.subS p.1.1 p.1.2 p.2, TightVert.main ⟨p.1.2.val + 1, by omega⟩) ::
            (jumpWalkToSink hℓq p.1.1 (p.1.2.val + 1) (by omega) (by omega)).edges at hp
          rcases List.mem_cons.mp hp with rfl | hp1
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hp1 with rfl | hp'
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ((jumpWalkToSink_props hℓq p.1.1 (p.1.2.val + 1)
                (by omega) (by omega)).2.2 e hp'))
        have hmod_inj : ∀ (r : Fin ℓ) (j₁ j₂ : Fin ℓ), j₁.val ≤ r.val → j₂.val ≤ r.val →
            (j₁.val + 1) % (r.val + 1) = (j₂.val + 1) % (r.val + 1) → j₁ = j₂ := by
          intro r j₁ j₂ h1 h2 hm
          by_cases hj1 : j₁.val = r.val <;> by_cases hj2 : j₂.val = r.val
          · exact Fin.ext (hj1.trans hj2.symm)
          · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm
            omega
          · rw [hj2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
            exact Fin.ext (by omega)
        rcases hcls p₁ h₁ with h1 | h1 | ⟨a₁, b₁, he1, hc1⟩ | ⟨j₁, hlt1, hc1, hm1⟩ <;>
          rcases hcls p₂ h₂ with h2 | h2 | ⟨a₂, b₂, he2, hc2⟩ | ⟨j₂, hlt2, hc2, hm2⟩
        · -- `s(src, subS)` vs `s(src, subS)`
          rw [h1] at h2
          rcases Sym2.eq_iff.mp h2 with ⟨_, hb⟩ | ⟨ha, _⟩
          · obtain ⟨hr, hj⟩ := TightVert.subS.inj hb
            exact Subtype.ext (Prod.ext hr hj)
          · simp [tightSource] at ha
        · -- `s(src, subS)` vs `s(subS, main)`
          rw [h1] at h2
          rcases Sym2.eq_iff.mp h2 with ⟨ha, _⟩ | ⟨_, hb⟩
          · simp [tightSource] at ha
          · obtain ⟨hr, hj⟩ := TightVert.subS.inj hb
            exact Subtype.ext (Prod.ext hr hj)
        · -- `s(src, subS)` vs `s(main, main)`
          rw [h1] at he2
          rcases Sym2.eq_iff.mp he2 with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp at hb
        · -- `s(src, subS)` vs `subT`
          rw [h1] at hc2
          rcases hc2 with h2' | h2' <;> rcases Sym2.eq_iff.mp h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [tightSource, tightSink] at ha hb
        · -- `s(subS, main)` vs `s(src, subS)`
          rw [h1] at h2
          rcases Sym2.eq_iff.mp h2 with ⟨ha, _⟩ | ⟨ha, _⟩
          · simp [tightSource] at ha
          · obtain ⟨hr, hj⟩ := TightVert.subS.inj ha
            exact Subtype.ext (Prod.ext hr hj)
        · -- both `s(subS, main)`
          rw [h1] at h2
          rcases Sym2.eq_iff.mp h2 with ⟨ha, _⟩ | ⟨ha, _⟩
          · obtain ⟨hr, hj⟩ := TightVert.subS.inj ha
            exact Subtype.ext (Prod.ext hr hj)
          · simp at ha
        · -- `s(subS, main)` vs `s(main, main)`
          rw [h1] at he2
          rcases Sym2.eq_iff.mp he2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp at ha
        · -- `s(subS, main)` vs `subT`
          rw [h1] at hc2
          rcases hc2 with h2' | h2' <;> rcases Sym2.eq_iff.mp h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [tightSink] at ha hb
        · -- `s(main, main)` vs `s(src, subS)`
          rw [h2] at he1
          rcases Sym2.eq_iff.mp he1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [tightSource] at ha hb
        · -- `s(main, main)` vs `s(subS, main)`
          rw [h2] at he1
          rcases Sym2.eq_iff.mp he1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp at ha hb
        · -- both `s(main, main)`
          rw [he1] at he2
          have hord1 : a₁.val < b₁.val := by
            rcases hc1 with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
          have hord2 : a₂.val < b₂.val := by
            rcases hc2 with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
          have hab : a₁ = a₂ ∧ b₁ = b₂ := by
            rcases Sym2.eq_iff.mp he2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact ⟨TightVert.main.inj ha, TightVert.main.inj hb⟩
            · have h1' := congrArg Fin.val (TightVert.main.inj ha)
              have h2' := congrArg Fin.val (TightVert.main.inj hb)
              omega
          obtain ⟨rfl, rfl⟩ := hab
          rcases hc1 with ⟨_, hbq1, hd1, hm1⟩ | ⟨hb1, ha1, hm1⟩ <;>
            rcases hc2 with ⟨_, hbq2, hd2, hm2⟩ | ⟨hb2, ha2, hm2⟩
          · have hr : p₁.1.1 = p₂.1.1 := Fin.ext (by omega)
            have hj : p₁.1.2 = p₂.1.2 := hmod_inj p₁.1.1 p₁.1.2 p₂.1.2 p₁.2 (hr ▸ p₂.2)
              (by rw [← hm1, hr, hm2])
            exact Subtype.ext (Prod.ext hr hj)
          · omega
          · omega
          · have hr : p₁.1.1 = p₂.1.1 := Fin.ext (by omega)
            have hj : p₁.1.2 = p₂.1.2 := hmod_inj p₁.1.1 p₁.1.2 p₂.1.2 p₁.2 (hr ▸ p₂.2)
              (by rw [← hm1, hr, hm2])
            exact Subtype.ext (Prod.ext hr hj)
        · -- `s(main, main)` vs `subT`
          rw [he1] at hc2
          rcases hc2 with h2' | h2' <;> rcases Sym2.eq_iff.mp h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [tightSink] at ha hb
        · -- `subT` vs `s(src, subS)`
          rw [h2] at hc1
          rcases hc1 with h1' | h1' <;> rcases Sym2.eq_iff.mp h1' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [tightSource, tightSink] at ha hb
        · -- `subT` vs `s(subS, main)`
          rw [h2] at hc1
          rcases hc1 with h1' | h1' <;> rcases Sym2.eq_iff.mp h1' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [tightSink] at ha hb
        · -- `subT` vs `s(main, main)`
          rw [he2] at hc1
          rcases hc1 with h1' | h1' <;> rcases Sym2.eq_iff.mp h1' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [tightSink] at ha hb
        · -- both `subT`
          have hrj : p₁.1.1 = p₂.1.1 ∧ j₁ = j₂ := by
            rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
            · rw [h1'] at h2'
              rcases Sym2.eq_iff.mp h2' with ⟨_, hb⟩ | ⟨ha, _⟩
              · exact TightVert.subT.inj hb
              · simp at ha
            · rw [h1'] at h2'
              rcases Sym2.eq_iff.mp h2' with ⟨ha, _⟩ | ⟨_, hb⟩
              · simp at ha
              · exact TightVert.subT.inj hb
            · rw [h1'] at h2'
              rcases Sym2.eq_iff.mp h2' with ⟨ha, _⟩ | ⟨ha, _⟩
              · simp at ha
              · exact TightVert.subT.inj ha
            · rw [h1'] at h2'
              rcases Sym2.eq_iff.mp h2' with ⟨ha, _⟩ | ⟨ha, _⟩
              · exact TightVert.subT.inj ha
              · simp [tightSink] at ha
          obtain ⟨hr, rfl⟩ := hrj
          have hj : p₁.1.2 = p₂.1.2 := hmod_inj p₁.1.1 p₁.1.2 p₂.1.2 p₁.2 (hr ▸ p₂.2)
            (by rw [← hm1, hr, hm2])
          exact Subtype.ext (Prod.ext hr hj)
      exact hij (idxEquiv.injective (hedge_id _ _ hei hej))
  -- Step 2: Minimality via downward-closed cuts of size `≤ k`.
  rw [isMinimallyEdgeConnected_iff_deleteEdge]
  refine ⟨hpaths, fun e he hdel ↦ ?_⟩
  -- For any arc `u → v` of `tightArc`, exhibit a downward-closed cut `S` separating `u` and `v`.
  have hex_cut : ∀ u v : TightVert ℓ q, tightArc ℓ q u v →
      ∃ S : Finset (TightVert ℓ q),
        tightSource ℓ q ∈ S ∧ tightSink ℓ q ∉ S ∧ u ∈ S ∧ v ∉ S ∧
        ∀ x y, tightArc ℓ q x y → y ∈ S → x ∈ S := by
    intro u v huv
    cases u with
    | main a =>
      cases v with
      | main b =>
        rcases huv with ⟨ha1, hab, hbq, _⟩ | ⟨hb, _, _, _⟩
        · let S : Finset (TightVert ℓ q) := Finset.univ.filter fun w ↦
            match w with
            | .main i => i.val ≤ a.val
            | .subS _ _ _ => True
            | .subT _ j _ => q - j.val ≤ a.val
          refine ⟨S, by simp [S, tightSource],
            by simp only [S, tightSink, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            by simp [S], by simp [S]; omega, fun x y hxy hy ↦ ?_⟩
          cases x with
          | main x' =>
            cases y with
            | main y' =>
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              rcases hxy with ⟨_, hlt, _, _⟩ | ⟨hyq, _, _, _⟩ <;> omega
            | subS _ _ _ =>
              have hx0 : x'.val = 0 := hxy
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            | subT _ j _ =>
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              obtain ⟨hx, _⟩ := hxy
              omega
          | subS _ _ _ => simp [S]
          | subT _ _ _ =>
            cases y with
            | main y' =>
              have hyq : y'.val = q + 1 := hxy
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              omega
            | subS _ _ _ => exact hxy.elim
            | subT _ _ _ => exact hxy.elim
        · let S : Finset (TightVert ℓ q) := Finset.univ.erase (tightSink ℓ q)
          have ha_ne : TightVert.main a ≠ tightSink ℓ q := fun h ↦ by
            have := congrArg Fin.val (TightVert.main.inj h)
            dsimp [tightSink] at this
            omega
          have hb_eq : TightVert.main b = tightSink ℓ q := by
            simp only [tightSink, TightVert.main.injEq]
            exact Fin.ext hb
          refine ⟨S, by simp [S, tightSource, tightSink], by simp [S],
            by simp [S, ha_ne], by simp [S, hb_eq], fun x y hxy _ ↦ ?_⟩
          refine Finset.mem_erase.mpr ⟨fun hx ↦ ?_, Finset.mem_univ x⟩
          rw [hx] at hxy
          have hlt := tightLevel_lt_of_tightArc hℓq hxy
          have hmax : ∀ z : TightVert ℓ q, tightLevel z ≤ q + 3 := fun z ↦ by
            cases z with
            | main i => simp only [tightLevel]; split_ifs <;> omega
            | subS _ _ _ => simp only [tightLevel]; omega
            | subT _ _ _ => simp only [tightLevel]; omega
          have hsink : tightLevel (tightSink ℓ q) = q + 3 := by simp [tightLevel, tightSink]
          linarith [hmax y]
      | subS r j hjr =>
        have ha0 : TightVert.main a = tightSource ℓ q := by
          simp only [tightSource, TightVert.main.injEq]; exact Fin.ext huv
        refine ⟨{tightSource ℓ q}, Finset.mem_singleton_self _, by simp [tightSource, tightSink],
          by simp [ha0], by simp [tightSource], fun x y hxy hy ↦ ?_⟩
        rw [Finset.mem_singleton.mp hy] at hxy
        have hlt := tightLevel_lt_of_tightArc hℓq hxy
        have hsrc : tightLevel (tightSource ℓ q) = 0 := by simp [tightLevel, tightSource]
        omega
      | subT r j hjr =>
        obtain ⟨ha, _⟩ := huv
        let S : Finset (TightVert ℓ q) :=
          (Finset.univ.erase (tightSink ℓ q)).erase (TightVert.subT r j hjr)
        have ha_ne : TightVert.main a ≠ tightSink ℓ q := fun h ↦ by
          have := congrArg Fin.val (TightVert.main.inj h)
          dsimp [tightSink] at this
          omega
        refine ⟨S, by simp [S, tightSource, tightSink], by simp [S], by simp [S, ha_ne],
          by simp [S], fun x y hxy hy ↦ ?_⟩
        refine Finset.mem_erase.mpr ⟨fun hx ↦ ?_, Finset.mem_erase.mpr ⟨fun hx' ↦ ?_,
          Finset.mem_univ x⟩⟩
        · rw [hx] at hxy
          cases y with
          | main y' =>
            have hyq : y'.val = q + 1 := hxy
            have hy_eq : TightVert.main y' = tightSink ℓ q := by
              simp only [tightSink, TightVert.main.injEq]; exact Fin.ext hyq
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 hy_eq
          | subS _ _ _ => exact hxy.elim
          | subT _ _ _ => exact hxy.elim
        · rw [hx'] at hxy
          have hlt := tightLevel_lt_of_tightArc hℓq hxy
          have hmax : ∀ z : TightVert ℓ q, tightLevel z ≤ q + 3 := fun z ↦ by
            cases z with
            | main i => simp only [tightLevel]; split_ifs <;> omega
            | subS _ _ _ => simp only [tightLevel]; omega
            | subT _ _ _ => simp only [tightLevel]; omega
          have hsink : tightLevel (tightSink ℓ q) = q + 3 := by simp [tightLevel, tightSink]
          linarith [hmax y]
    | subS r j hjr =>
      cases v with
      | main b =>
        have hb : b.val = j.val + 1 := huv
        have hb_ne : TightVert.main b ≠ tightSource ℓ q := fun h ↦ by
          have := congrArg Fin.val (TightVert.main.inj h)
          dsimp [tightSource] at this
          omega
        let S : Finset (TightVert ℓ q) := {tightSource ℓ q, TightVert.subS r j hjr}
        refine ⟨S, by simp [S], by simp [S, tightSource, tightSink], by simp [S],
          by simp [S, hb_ne], fun x y hxy hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with hy' | hy'
        · rw [hy'] at hxy
          have hlt := tightLevel_lt_of_tightArc hℓq hxy
          have hsrc : tightLevel (tightSource ℓ q) = 0 := by simp [tightLevel, tightSource]
          omega
        · rw [Finset.mem_singleton.mp hy'] at hxy
          cases x with
          | main x' =>
            have hx0 : x'.val = 0 := hxy
            have hx_eq : TightVert.main x' = tightSource ℓ q := by
              simp only [tightSource, TightVert.main.injEq]; exact Fin.ext hx0
            simp [S, hx_eq]
          | subS _ _ _ => exact hxy.elim
          | subT _ _ _ => exact hxy.elim
      | subS _ _ _ => exact huv.elim
      | subT _ _ _ => exact huv.elim
    | subT r j hjr =>
      cases v with
      | main b =>
        let S : Finset (TightVert ℓ q) := Finset.univ.erase (tightSink ℓ q)
        have hb_eq : TightVert.main b = tightSink ℓ q := by
          simp only [tightSink, TightVert.main.injEq]; exact Fin.ext huv
        refine ⟨S, by simp [S, tightSource, tightSink], by simp [S], by simp [S, tightSink],
          by simp [S, hb_eq], fun x y hxy _ ↦ ?_⟩
        refine Finset.mem_erase.mpr ⟨fun hx ↦ ?_, Finset.mem_univ x⟩
        rw [hx] at hxy
        have hlt := tightLevel_lt_of_tightArc hℓq hxy
        have hmax : ∀ z : TightVert ℓ q, tightLevel z ≤ q + 3 := fun z ↦ by
          cases z with
          | main i => simp only [tightLevel]; split_ifs <;> omega
          | subS _ _ _ => simp only [tightLevel]; omega
          | subT _ _ _ => simp only [tightLevel]; omega
        have hsink : tightLevel (tightSink ℓ q) = q + 3 := by simp [tightLevel, tightSink]
        linarith [hmax y]
      | subS _ _ _ => exact huv.elim
      | subT _ _ _ => exact huv.elim
  induction e using Sym2.ind with
  | _ x y =>
    have hxy_or : tightArc ℓ q x y ∨ tightArc ℓ q y x := he
    obtain ⟨u, v, huv, he_eq⟩ : ∃ u v, tightArc ℓ q u v ∧ s(x, y) = s(u, v) := by
      rcases hxy_or with h | h
      · exact ⟨x, y, h, rfl⟩
      · exact ⟨y, x, h, Sym2.eq_swap⟩
    rw [he_eq] at hdel
    obtain ⟨S, hsS, htS, huS, hvS, hdown⟩ := hex_cut u v huv
    have hcut_del := hdel.card_le_cut hsS htS
    have hsub : undirectedCutEdges ((tightGraph ℓ q hℓq).deleteEdges {s(u, v)}) S ⊆
        (undirectedCutEdges (tightGraph ℓ q hℓq) S).erase s(u, v) := by
      intro e' he'
      induction e' using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj, hcross⟩ := mem_undirectedCutEdges.mp he'
        rw [SimpleGraph.deleteEdges_adj] at hadj
        exact Finset.mem_erase.mpr ⟨hadj.2, mem_undirectedCutEdges.mpr ⟨hadj.1, hcross⟩⟩
    have hmem : s(u, v) ∈ undirectedCutEdges (tightGraph ℓ q hℓq) S :=
      mem_undirectedCutEdges.mpr ⟨Or.inl huv, Or.inl ⟨huS, hvS⟩⟩
    have hcard_lt : (undirectedCutEdges ((tightGraph ℓ q hℓq).deleteEdges {s(u, v)}) S).card <
        (undirectedCutEdges (tightGraph ℓ q hℓq) S).card := by
      calc (undirectedCutEdges ((tightGraph ℓ q hℓq).deleteEdges {s(u, v)}) S).card
          ≤ ((undirectedCutEdges (tightGraph ℓ q hℓq) S).erase s(u, v)).card :=
            Finset.card_le_card hsub
        _ < (undirectedCutEdges (tightGraph ℓ q hℓq) S).card := Finset.card_erase_lt_of_mem hmem
    have hcut_le := card_undirectedCutEdges_tightGraph_le hℓq hdown
    omega

/-- **Asymptotic tightness of Lemma `l:edp` and Corollary `c:edp`** (`main.tex:302-309`):
for every $0 < \varepsilon < 1$, taking $\ell = \lceil 1/\varepsilon \rceil$,
$q = \ell^4 - \ell^2$, and $k = \ell(\ell+1)/2$, the simple graph $G_\ell$ is minimally
$k$-$st$-edge-connected with $n = q + \ell^2 + 2$ vertices,
$m = q\ell + \ell(\ell+1)/2 + \ell^2$ edges, and
$m / n > (1 - \varepsilon)(\ell + 1) > (1 - \varepsilon)\sqrt{2k}$. -/
theorem exists_tight_example {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ℓ : ℕ := ⌈(1 : ℝ) / ε⌉₊
    let q : ℕ := ℓ ^ 4 - ℓ ^ 2
    let k : ℕ := ℓ * (ℓ + 1) / 2
    ∃ (hℓq : 2 * ℓ ≤ q),
      1 ≤ k ∧
      IsMinimallyEdgeConnected (tightGraph ℓ q hℓq) (tightSource ℓ q) (tightSink ℓ q) k ∧
      Fintype.card (TightVert ℓ q) = q + ℓ ^ 2 + 2 ∧
      (edgeFinsetOf (tightGraph ℓ q hℓq)).card = q * ℓ + k + ℓ ^ 2 ∧
      ((edgeFinsetOf (tightGraph ℓ q hℓq)).card : ℝ) / (Fintype.card (TightVert ℓ q) : ℝ) >
        (1 - ε) * ((ℓ : ℝ) + 1) ∧
      ((edgeFinsetOf (tightGraph ℓ q hℓq)).card : ℝ) / (Fintype.card (TightVert ℓ q) : ℝ) >
        (1 - ε) * Real.sqrt (2 * (k : ℝ)) := by
  intro ℓ q k
  have h1_lt : (1 : ℝ) < 1 / ε := by
    rw [one_lt_div hε0]
    exact hε1
  have hℓ_ge_inv : 1 / ε ≤ (ℓ : ℝ) := Nat.le_ceil (1 / ε)
  have hℓ2 : 2 ≤ ℓ := by
    have h1 : (1 : ℝ) < (ℓ : ℝ) := h1_lt.trans_le hℓ_ge_inv
    have h1' : 1 < ℓ := by exact_mod_cast h1
    omega
  have hℓsq_le : ℓ ^ 2 ≤ ℓ ^ 4 := by
    have h4 : 4 ≤ ℓ ^ 2 := by nlinarith
    have hpow : ℓ ^ 4 = (ℓ ^ 2) * (ℓ ^ 2) := by ring
    nlinarith
  have hℓq : 2 * ℓ ≤ q := by
    dsimp [q]
    have h4 : 4 ≤ ℓ ^ 2 := by nlinarith
    have hpow : ℓ ^ 4 = (ℓ ^ 2) * (ℓ ^ 2) := by ring
    have h2 : 2 * ℓ + ℓ ^ 2 ≤ ℓ ^ 4 := by nlinarith
    omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hq_cast : (q : ℝ) = (ℓ : ℝ) ^ 4 - (ℓ : ℝ) ^ 2 := by
    dsimp [q]
    rw [Nat.cast_sub hℓsq_le]
    push_cast
    ring
  have hk_cast : (2 : ℝ) * (k : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    dsimp [k]
    have hdvd : 2 ∣ ℓ * (ℓ + 1) := (Nat.even_mul_succ_self ℓ).two_dvd
    have hmul : 2 * (ℓ * (ℓ + 1) / 2) = ℓ * (ℓ + 1) := Nat.mul_div_cancel' hdvd
    exact_mod_cast hmul
  have hmain_gt :
      ((edgeFinsetOf (tightGraph ℓ q hℓq)).card : ℝ) / (Fintype.card (TightVert ℓ q) : ℝ) >
        (1 - ε) * ((ℓ : ℝ) + 1) := by
    rw [card_edgeFinsetOf_tightGraph hℓq, card_tightVert ℓ q]
    have hden_pos : (0 : ℝ) < ((q + ℓ ^ 2 + 2 : ℕ) : ℝ) := by positivity
    have hstep1 : ((ℓ : ℝ) ^ 2 - 1) / (ℓ : ℝ) <
        ((q * ℓ + k + ℓ ^ 2 : ℕ) : ℝ) / ((q + ℓ ^ 2 + 2 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ hℓ_pos hden_pos]
      push_cast
      rw [hq_cast]
      have hkR : (k : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by linarith
      rw [hkR]
      have hdiff : (ℓ : ℝ) * (((ℓ : ℝ) ^ 4 - (ℓ : ℝ) ^ 2) * (ℓ : ℝ) +
          (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 + (ℓ : ℝ) ^ 2) -
          ((ℓ : ℝ) ^ 2 - 1) * ((ℓ : ℝ) ^ 4 - (ℓ : ℝ) ^ 2 + (ℓ : ℝ) ^ 2 + 2) =
          3 / 2 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1) + 2 := by ring
      have hpos : (0 : ℝ) < 3 / 2 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1) + 2 := by nlinarith
      linarith
    have hstep2 : (1 - ε) * ((ℓ : ℝ) + 1) ≤ ((ℓ : ℝ) ^ 2 - 1) / (ℓ : ℝ) := by
      have hinv : (1 : ℝ) / (ℓ : ℝ) ≤ ε := by
        rw [div_le_iff₀ hℓ_pos]
        have := (div_le_iff₀ hε0).mp hℓ_ge_inv
        linarith
      have heq : ((ℓ : ℝ) ^ 2 - 1) / (ℓ : ℝ) = (1 - 1 / (ℓ : ℝ)) * ((ℓ : ℝ) + 1) := by
        field_simp
        ring
      rw [heq]
      nlinarith
    linarith
  refine ⟨hℓq, ?_, isMinimallyEdgeConnected_tightGraph hℓq, card_tightVert ℓ q,
    card_edgeFinsetOf_tightGraph hℓq, hmain_gt, ?_⟩
  · dsimp [k]
    have : 2 ≤ ℓ * (ℓ + 1) := by nlinarith
    omega
  · have hsqrt_lt : Real.sqrt (2 * (k : ℝ)) < (ℓ : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity), hk_cast]
      nlinarith
    have h1m : 0 < 1 - ε := by linarith
    nlinarith

end Papers.arxiv_2208_09373

