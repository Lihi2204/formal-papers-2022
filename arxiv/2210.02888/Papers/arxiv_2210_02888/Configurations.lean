module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Arauza Rivera, Matt McClinton, David
   Smith, "A Mathematical Foundation for the Numberlink Game", arXiv:2210.02888 (v1),
   https://arxiv.org/abs/2210.02888. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Bisnomial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2210_02888.Grid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Connection Configurations, Enumerative Properties, Builder Application, and Guaranteed Edges

Formalizes connection configurations $\Phi_k[p]$ (`Phi`, `PhiOn`, `nodePhi`, `nodeAvailPhi`),
their enumerative properties via `Combinatorics.bisnomial`, builder updates, feasible
configurations $\Phi_{\Gamma_k}[p]$, guaranteed connections $\omega^*(p)$, solution soundness,
and the worked example on $\Gamma_2, \Gamma'_2$ from *A Mathematical Foundation for the
Numberlink Game* (`arXiv:2210.02888v1`), proved under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)
- Section 2.2 (`main.tex:398`, `main.tex:502`): `card_phi_two_three`, `card_phi_two_three_ne_four`,
  `card_phi_two_seven`, `card_phi_one_three`, `card_phi_ten_twenty`
- Definition 4 (`main.tex:400-411`): `Phi`, `mem_phi_iff`, `nodePhi`, `availDirs`, `PhiOn`,
  `nodeAvailPhi`
- Definition 5 (`main.tex:421-438`): `FeasibleConfig`, `phiFeasible`, `omegaStar`,
  `solutionConfig`, `solutionConfig_mem_phiFeasible`, `omegaStar_le_solutionConfig`,
  `exists_isolated_solved_subset_of_not_connected`
- Section 2.3 (`main.tex:452-470`, `pics/defofphi.png`): `phi_two_two`, `card_phi_two_two`,
  `defofphiGrid`, `defofphiGrid'`, `phiFeasible_defofphiGrid`, `omegaStar_defofphiGrid`,
  `phiFeasible_defofphiGrid'`, `omegaStar_defofphiGrid'`, `defofphiGrid'_sol_contains`,
  `defofphiSolution`, `defofphiSolution_solves_defofphiGrid'`,
  `defofphiSolution_solves_defofphiGrid`
- Section 3.1 (`main.tex:506-515`, Fig. `where2start_table`): `card_phi_eq_bisnomial`,
  `card_phiOn_eq_bisnomial`, `card_nodeAvailPhi_eq_bisnomial`, `card_phi_symm`,
  `card_phiOn_symm`, `card_phi_four_mul`, `bisnomial_le_floor_mid`, `card_phi_le_two_mul`,
  `card_phiOn_le_floor_mid`, `card_phiOn_mul_eq_one`, `card_nodeAvailPhi_mul_eq_one`,
  `card_phiOn_eq_choose_of_le`, `card_phiOn_eq_of_le_k`, tail formulas `bisnomial_two_tail`,
  `bisnomial_three_tail`, `bisnomial_four_tail`, `card_phi_tail`, `card_phiOn_two_tail`,
  `card_phiOn_three_tail`, `card_phiOn_four_tail`
- Section 3.2 (`main.tex:529-539`): `BuilderValid`, `applyBuilder`,
  `incidenceCount_add_magn_applyBuilder`

## Formalization notes
- Section 2.2 (`main.tex:398`, `arXiv:2210.02888v1`) contains a minor prose count typo stating
  that a node of magnitude $3$ with $4$ neighbors in a $2$-grid has $4$ ways of creating
  connections. As shown in `card_phi_two_three` and `card_phi_two_three_ne_four` (and consistent
  with Figure `fig:where2start_table`), $|\Phi_2[p]| = 16$, whereas the $4$-configuration count
  applies to a node of magnitude $7$ in a $2$-grid (`card_phi_two_seven`, `main.tex:502`) and
  a node of magnitude $3$ in a $1$-grid (`card_phi_one_three`).
-/

public section

namespace Papers.arxiv_2210_02888

open PaperLib Set
open scoped Graph Sym2

/-! ### Multiset Direction Words and Connection Configurations $\Phi_k[p]$ -/

private theorem sum_dir_univ (f : Dir → ℕ) :
    ∑ d : Dir, f d = f .top + f .right + f .bottom + f .left := by
  have huniv : (Finset.univ : Finset Dir) = {.top, .right, .bottom, .left} := by
    ext d; cases d <;> simp
  rw [huniv]; simp [add_assoc]

private theorem sum_add_sub_of_le {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : (∑ x ∈ s, f x) + ∑ x ∈ s, (g x - f x) = ∑ x ∈ s, g x := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x hx ↦ Nat.add_sub_of_le (h x hx)

/-- Direction multiset with prescribed counts of `.top`, `.right`, `.bottom`, and `.left`. -/
@[expose] def dirMultisetOfCounts (cTop cRight cBottom cLeft : ℕ) : Multiset Dir :=
  Multiset.replicate cTop .top + Multiset.replicate cRight .right +
    Multiset.replicate cBottom .bottom + Multiset.replicate cLeft .left

theorem dirMultisetOfCounts_def (cTop cRight cBottom cLeft : ℕ) :
    dirMultisetOfCounts cTop cRight cBottom cLeft =
      Multiset.replicate cTop .top + Multiset.replicate cRight .right +
        Multiset.replicate cBottom .bottom + Multiset.replicate cLeft .left := rfl

@[simp] theorem count_dirMultisetOfCounts_top (a b c d : ℕ) :
    (dirMultisetOfCounts a b c d).count .top = a := by
  simp [dirMultisetOfCounts_def, Multiset.count_replicate]

@[simp] theorem count_dirMultisetOfCounts_right (a b c d : ℕ) :
    (dirMultisetOfCounts a b c d).count .right = b := by
  simp [dirMultisetOfCounts_def, Multiset.count_replicate]

@[simp] theorem count_dirMultisetOfCounts_bottom (a b c d : ℕ) :
    (dirMultisetOfCounts a b c d).count .bottom = c := by
  simp [dirMultisetOfCounts_def, Multiset.count_replicate]

@[simp] theorem count_dirMultisetOfCounts_left (a b c d : ℕ) :
    (dirMultisetOfCounts a b c d).count .left = d := by
  simp [dirMultisetOfCounts_def, Multiset.count_replicate]

@[simp] theorem card_dirMultisetOfCounts (a b c d : ℕ) :
    (dirMultisetOfCounts a b c d).card = a + b + c + d := by simp [dirMultisetOfCounts_def]

/-- Every direction multiset decomposes uniquely into its four directional counts. -/
theorem eq_dirMultisetOfCounts (ω : Multiset Dir) :
    ω = dirMultisetOfCounts (ω.count .top) (ω.count .right) (ω.count .bottom) (ω.count .left) := by
  ext d; cases d <;> simp

/-- Total cardinality of a direction multiset equals the sum of its four directional counts. -/
theorem card_dir_multiset_eq_sum_counts (ω : Multiset Dir) :
    ω.card = ω.count .top + ω.count .right + ω.count .bottom + ω.count .left := by
  simpa using congrArg Multiset.card (eq_dirMultisetOfCounts ω)

/-- Embedding of 4-tuples of directional counts into `Multiset Dir`. -/
@[expose] def tupleToDirMultiset : ℕ × ℕ × ℕ × ℕ ↪ Multiset Dir where
  toFun t := dirMultisetOfCounts t.1 t.2.1 t.2.2.1 t.2.2.2
  inj' := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    have h1 := congrArg (Multiset.count .top) h; have h2 := congrArg (Multiset.count .right) h
    have h3 := congrArg (Multiset.count .bottom) h; have h4 := congrArg (Multiset.count .left) h
    simp only [count_dirMultisetOfCounts_top, count_dirMultisetOfCounts_right,
      count_dirMultisetOfCounts_bottom, count_dirMultisetOfCounts_left] at h1 h2 h3 h4
    subst h1 h2 h3 h4; rfl

/-- Finite set of all connection configurations of length `n` with each direction `≤ k`. -/
@[expose] def Phi (k n : ℕ) : Finset (Multiset Dir) :=
  ((Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ
      Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    fun t ↦ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n).map tupleToDirMultiset

theorem phi_def (k n : ℕ) :
    Phi k n = ((Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ
        Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
      fun t ↦ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n).map tupleToDirMultiset := rfl

@[simp] theorem mem_phi_iff {k n : ℕ} {ω : Multiset Dir} :
    ω ∈ Phi k n ↔ ω.card = n ∧ ∀ d : Dir, ω.count d ≤ k := by
  rw [phi_def, Finset.mem_map]; constructor
  · rintro ⟨⟨a, b, c, d⟩, ht, rfl⟩; rw [Finset.mem_filter] at ht
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at ht
    refine ⟨by simpa [tupleToDirMultiset] using ht.2, fun dir ↦ ?_⟩
    cases dir <;> simp [tupleToDirMultiset, ht.1.1, ht.1.2.1, ht.1.2.2.1, ht.1.2.2.2]
  · rintro ⟨hcard, hcnt⟩
    let t : ℕ × ℕ × ℕ × ℕ :=
      (ω.count Dir.top, ω.count Dir.right, ω.count Dir.bottom, ω.count Dir.left)
    refine ⟨t, Finset.mem_filter.mpr ⟨?_, (card_dir_multiset_eq_sum_counts ω).symm.trans hcard⟩,
      (eq_dirMultisetOfCounts ω).symm⟩
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, t]
    exact ⟨hcnt .top, hcnt .right, hcnt .bottom, hcnt .left⟩

/-- Connection configurations $\Phi_k[p]$ for a node `p` in a numbered $k$-grid `Γ`. -/
@[expose] def nodePhi (Γ : NumberedGrid) (p : ℕ × ℕ) : Finset (Multiset Dir) := Phi Γ.k (Γ.magn p)

theorem nodePhi_def (Γ : NumberedGrid) (p : ℕ × ℕ) : nodePhi Γ p = Phi Γ.k (Γ.magn p) := rfl

@[simp] theorem mem_nodePhi_iff {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir} :
    ω ∈ nodePhi Γ p ↔ ω.card = Γ.magn p ∧ ∀ d : Dir, ω.count d ≤ Γ.k := mem_phi_iff

/-- Directions in which node `p` has an actual neighbor in `nodes`. -/
@[expose] def availDirs (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Finset Dir :=
  Finset.univ.filter fun d ↦ (neighbor? nodes p d).isSome

theorem availDirs_def (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    availDirs nodes p = Finset.univ.filter fun d ↦ (neighbor? nodes p d).isSome := rfl

@[simp] theorem mem_availDirs_iff {nodes : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {d : Dir} :
    d ∈ availDirs nodes p ↔ (neighbor? nodes p d).isSome := by
  simp [availDirs_def]

/-- Cardinality of `availDirs nodes p` equals `(neighborFinset nodes p).card`. -/
theorem card_availDirs (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    (availDirs nodes p).card = (neighborFinset nodes p).card := by
  refine Finset.card_bij (fun d hd ↦ (neighbor? nodes p d).get (mem_availDirs_iff.mp hd))
    ?_ ?_ ?_
  · intro d hd
    rw [mem_neighborFinset_iff]
    exact ⟨d, (Option.some_get (mem_availDirs_iff.mp hd)).symm⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h₁ : neighbor? nodes p d₁ = some ((neighbor? nodes p d₁).get (mem_availDirs_iff.mp hd₁)) :=
      (Option.some_get (mem_availDirs_iff.mp hd₁)).symm
    have h₂ : neighbor? nodes p d₂ = some ((neighbor? nodes p d₁).get (mem_availDirs_iff.mp hd₁)) :=
      (Option.some_get (mem_availDirs_iff.mp hd₂)).symm.trans (congrArg some heq.symm)
    exact neighbor?_inj_dir h₁ h₂
  · intro q hq
    obtain ⟨d, hd⟩ := mem_neighborFinset_iff.mp hq
    refine ⟨d, mem_availDirs_iff.mpr (Option.isSome_iff_exists.mpr ⟨q, hd⟩), ?_⟩
    exact Option.some.inj ((Option.some_get _).trans hd)

/-- Cardinality of `availDirs Γ.nodes p` equals `Γ.neighborCount p`. -/
theorem card_availDirs_grid (Γ : NumberedGrid) (p : ℕ × ℕ) :
    (availDirs Γ.nodes p).card = Γ.neighborCount p := by
  rw [card_availDirs, NumberedGrid.neighborCount_def]

/-- Connection configurations supported on a subset `S : Finset Dir` of directions. -/
@[expose] def PhiOn (S : Finset Dir) (k n : ℕ) : Finset (Multiset Dir) :=
  (Phi k n).filter fun ω ↦ ∀ d : Dir, 0 < ω.count d → d ∈ S

theorem phiOn_def (S : Finset Dir) (k n : ℕ) :
    PhiOn S k n = (Phi k n).filter fun ω ↦ ∀ d : Dir, 0 < ω.count d → d ∈ S := rfl

@[simp] theorem mem_phiOn_iff {S : Finset Dir} {k n : ℕ} {ω : Multiset Dir} :
    ω ∈ PhiOn S k n ↔ ω.card = n ∧ (∀ d : Dir, ω.count d ≤ k) ∧
      ∀ d : Dir, 0 < ω.count d → d ∈ S := by
  rw [phiOn_def, Finset.mem_filter, mem_phi_iff, and_assoc]

@[simp] theorem phiOn_univ (k n : ℕ) : PhiOn Finset.univ k n = Phi k n := by
  ext ω; simp

/-! ### Enumerative Properties via `Combinatorics.bisnomial` -/

/-- Cardinality of `Phi k n` equals the canonical bisnomial coefficient
`Combinatorics.bisnomial 4 n k`. -/
theorem card_phi_eq_bisnomial (k n : ℕ) :
    (Phi k n).card = Combinatorics.bisnomial 4 n k := by
  rw [Combinatorics.bisnomial_def, Combinatorics.boundedCompCount_def]
  refine Finset.card_bij (fun ω _ i ↦ ω.count (Dir.toFin.symm i)) ?_ ?_ ?_
  · intro ω hω
    rw [mem_phi_iff] at hω
    rw [Combinatorics.mem_boundedWeakCompositions_iff]
    refine ⟨fun i ↦ hω.2 _, ?_⟩
    rw [Fin.sum_univ_four]
    change ω.count .top + ω.count .right + ω.count .bottom + ω.count .left = n
    rw [← card_dir_multiset_eq_sum_counts, hω.1]
  · intro ω₁ _ ω₂ _ h
    ext d
    simpa only [Equiv.symm_apply_apply] using congrFun h (Dir.toFin d)
  · intro f hf
    rw [Combinatorics.mem_boundedWeakCompositions_iff] at hf
    refine ⟨dirMultisetOfCounts (f 0) (f 1) (f 2) (f 3), ?_, ?_⟩
    · rw [mem_phi_iff, card_dirMultisetOfCounts, ← Fin.sum_univ_four]
      refine ⟨hf.2, fun d ↦ ?_⟩
      cases d <;> first
        | simpa using hf.1 0 | simpa using hf.1 1
        | simpa using hf.1 2 | simpa using hf.1 3
    · have h0 : Dir.toFin.symm 0 = .top := rfl
      have h1 : Dir.toFin.symm 1 = .right := rfl
      have h2 : Dir.toFin.symm 2 = .bottom := rfl
      have h3 : Dir.toFin.symm 3 = .left := rfl
      funext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- Cardinality of `PhiOn S k n` equals `Combinatorics.bisnomial S.card n k`. -/
theorem card_phiOn_eq_bisnomial (S : Finset Dir) (k n : ℕ) :
    (PhiOn S k n).card = Combinatorics.bisnomial S.card n k := by
  rw [Combinatorics.bisnomial_def, Combinatorics.boundedCompCount_def]
  let e : ↥S ≃ Fin S.card := S.equivFin
  let fwd : Multiset Dir → Fin S.card → ℕ := fun ω i ↦ ω.count (e.symm i).1
  let inv : (Fin S.card → ℕ) → Multiset Dir := fun f ↦
    ∑ d ∈ S.attach, Multiset.replicate (f (e d)) d.1
  have hcount_inv : ∀ (f : Fin S.card → ℕ) (d : Dir),
      (inv f).count d = if hd : d ∈ S then f (e ⟨d, hd⟩) else 0 := by
    intro f d
    simp only [inv, Multiset.count_sum', Multiset.count_replicate]
    by_cases hd : d ∈ S
    · rw [dite_eq_left hd, Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro x _ hne
        have hx : x.1 ≠ d := fun h ↦ hne (Subtype.ext h)
        simp [hx]
      · intro hmem; exact absurd (Finset.mem_attach S ⟨d, hd⟩) hmem
    · rw [dite_eq_right hd]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx : x.1 ≠ d := fun h ↦ hd (h ▸ x.2)
      simp [hx]
  refine Finset.card_bij' (fun ω _ ↦ fwd ω) (fun f _ ↦ inv f) ?_ ?_ ?_ ?_
  · intro ω hω
    rw [mem_phiOn_iff] at hω
    rw [Combinatorics.mem_boundedWeakCompositions_iff]
    refine ⟨fun i ↦ hω.2.1 _, ?_⟩
    have hsum_attach :
        (∑ i : Fin S.card, ω.count (e.symm i).1) = ∑ d ∈ S.attach, ω.count d.1 := by
      simpa using (Fintype.sum_equiv e.symm (fun i ↦ ω.count (e.symm i).1)
        (fun d ↦ ω.count d.1) (fun _ ↦ rfl))
    have hsum_S : ∑ d ∈ S, ω.count d = ∑ d : Dir, ω.count d := by
      refine Finset.sum_subset (Finset.subset_univ S) fun d _ hdS ↦ ?_
      by_contra hne
      exact hdS (hω.2.2 d (Nat.pos_of_ne_zero hne))
    rw [hsum_attach, Finset.sum_attach S (fun d ↦ ω.count d), hsum_S, sum_dir_univ,
      ← card_dir_multiset_eq_sum_counts, hω.1]
  · intro f hf
    rw [Combinatorics.mem_boundedWeakCompositions_iff] at hf
    rw [mem_phiOn_iff]
    refine ⟨?_, fun d ↦ ?_, fun d hpos ↦ ?_⟩
    · simp only [inv, Multiset.card_sum, Multiset.card_replicate]
      rw [← Finset.univ_eq_attach]
      exact (Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl)).trans hf.2
    · rw [hcount_inv f d]
      split_ifs with hd
      · exact hf.1 _
      · exact Nat.zero_le k
    · rw [hcount_inv f d] at hpos
      by_contra hd
      rw [dite_eq_right hd] at hpos
      exact Nat.not_lt_zero 0 hpos
  · intro ω hω
    rw [mem_phiOn_iff] at hω
    ext d
    rw [hcount_inv (fwd ω) d]
    split_ifs with hd
    · simp [fwd]
    · symm
      by_contra hne
      exact hd (hω.2.2 d (Nat.pos_of_ne_zero hne))
  · intro f _
    funext i
    simp only [fwd]
    rw [hcount_inv f (e.symm i).1, dite_eq_left (e.symm i).2]
    simp

/-- Complement symmetry of `(Phi k n).card` across `4 * k`. -/
theorem card_phi_symm {k n : ℕ} (hn : n ≤ 4 * k) :
    (Phi k n).card = (Phi k (4 * k - n)).card := by
  rw [card_phi_eq_bisnomial, card_phi_eq_bisnomial, Combinatorics.bisnomial_symm hn]

/-- Complement symmetry of `(PhiOn S k n).card` across `S.card * k`. -/
theorem card_phiOn_symm {S : Finset Dir} {k n : ℕ} (hn : n ≤ S.card * k) :
    (PhiOn S k n).card = (PhiOn S k (S.card * k - n)).card := by
  rw [card_phiOn_eq_bisnomial, card_phiOn_eq_bisnomial, Combinatorics.bisnomial_symm hn]

/-- At full capacity `n = 4 * k`, `Phi k (4 * k)` has a single configuration. -/
@[simp] theorem card_phi_four_mul (k : ℕ) : (Phi k (4 * k)).card = 1 := by
  rw [card_phi_eq_bisnomial, Combinatorics.bisnomial_self_mul]

/-- At full capacity `n = S.card * k`, `PhiOn S k (S.card * k)` has a single configuration. -/
@[simp] theorem card_phiOn_mul_eq_one (S : Finset Dir) (k : ℕ) :
    (PhiOn S k (S.card * k)).card = 1 := by
  rw [card_phiOn_eq_bisnomial, Combinatorics.bisnomial_self_mul]

/-- Maximum of `Combinatorics.bisnomial r n k` is achieved at `n = ⌊r * k / 2⌋`. -/
theorem bisnomial_le_floor_mid (r k n : ℕ) :
    Combinatorics.bisnomial r n k ≤ Combinatorics.bisnomial r ((r * k) / 2) k := by
  have hsym :
      Combinatorics.bisnomial r ((r * k + 1) / 2) k =
        Combinatorics.bisnomial r ((r * k) / 2) k := by
    rw [show (r * k + 1) / 2 = r * k - (r * k) / 2 by omega]
    exact Combinatorics.bisnomial_symm (by omega)
  exact hsym ▸ Combinatorics.bisnomial_le_mid r n k

/-- Maximum of `(Phi k n).card` is achieved at magnitude `n = 2 * k`. -/
theorem card_phi_le_two_mul (k n : ℕ) : (Phi k n).card ≤ (Phi k (2 * k)).card := by
  rw [card_phi_eq_bisnomial, card_phi_eq_bisnomial]
  exact (show (4 * k) / 2 = 2 * k by omega) ▸ bisnomial_le_floor_mid 4 k n

/-- Maximum of `(PhiOn S k n).card` is achieved at magnitude `n = ⌊S.card * k / 2⌋`. -/
theorem card_phiOn_le_floor_mid (S : Finset Dir) (k n : ℕ) :
    (PhiOn S k n).card ≤ (PhiOn S k ((S.card * k) / 2)).card := by
  rw [card_phiOn_eq_bisnomial, card_phiOn_eq_bisnomial]
  exact bisnomial_le_floor_mid S.card k n

private theorem choose_three_eq (i : ℕ) : (i + 2).choose 3 = i * (i + 1) * (i + 2) / 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (i + 2) 3
  have hdesc : (i + 2).descFactorial 3 = i * (i + 1) * (i + 2) := by
    simp [Nat.descFactorial_succ]; ring
  rw [hdesc, show Nat.factorial 3 = 6 by decide] at h
  omega

/-- Initial tail formula for `r = 2` (`1 ≤ i ≤ k + 1`). -/
theorem bisnomial_two_sub {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    Combinatorics.bisnomial 2 (i - 1) k = i := by
  rw [Combinatorics.bisnomial_eq_choose_of_le (by omega) (by omega),
    show i - 1 + 2 - 1 = i by omega, Nat.choose_one_right]

/-- Upper tail formula for `r = 2` (`1 ≤ i ≤ k + 1`). -/
theorem bisnomial_two_tail {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    Combinatorics.bisnomial 2 (2 * k + 1 - i) k = i := by
  rw [Combinatorics.bisnomial_eq_choose_sub_of_le (by omega) (by omega) (by omega),
    show 2 * k - (2 * k + 1 - i) + 2 - 1 = i by omega, Nat.choose_one_right]

/-- Initial tail formula for `r = 3` (`1 ≤ i ≤ k + 1`): triangular numbers `i * (i + 1) / 2`. -/
theorem bisnomial_three_sub {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    Combinatorics.bisnomial 3 (i - 1) k = i * (i + 1) / 2 := by
  rw [Combinatorics.bisnomial_eq_choose_of_le (by omega) (by omega),
    show i - 1 + 3 - 1 = i + 1 by omega, show 3 - 1 = 2 by rfl,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Upper tail formula for `r = 3` (`1 ≤ i ≤ k + 1`): triangular numbers `i * (i + 1) / 2`. -/
theorem bisnomial_three_tail {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    Combinatorics.bisnomial 3 (3 * k + 1 - i) k = i * (i + 1) / 2 := by
  rw [Combinatorics.bisnomial_eq_choose_sub_of_le (by omega) (by omega) (by omega),
    show 3 * k - (3 * k + 1 - i) + 3 - 1 = i + 1 by omega, show 3 - 1 = 2 by rfl,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Initial tail formula for `r = 4` (`1 ≤ i ≤ k + 1`): tetrahedral numbers
`i * (i + 1) * (i + 2) / 6`. -/
theorem bisnomial_four_sub {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    Combinatorics.bisnomial 4 (i - 1) k = i * (i + 1) * (i + 2) / 6 := by
  rw [Combinatorics.bisnomial_eq_choose_of_le (by omega) (by omega),
    show i - 1 + 4 - 1 = i + 2 by omega, show 4 - 1 = 3 by rfl, choose_three_eq]

/-- Upper tail formula for `r = 4` (`1 ≤ i ≤ k + 1`): tetrahedral numbers
`i * (i + 1) * (i + 2) / 6`. -/
theorem bisnomial_four_tail {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    Combinatorics.bisnomial 4 (4 * k + 1 - i) k = i * (i + 1) * (i + 2) / 6 := by
  rw [Combinatorics.bisnomial_eq_choose_sub_of_le (by omega) (by omega) (by omega),
    show 4 * k - (4 * k + 1 - i) + 4 - 1 = i + 2 by omega, show 4 - 1 = 3 by rfl,
    choose_three_eq]

/-- Initial tail formula for `(Phi k (i - 1)).card` (`1 ≤ i ≤ k + 1`). -/
theorem card_phi_sub {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    (Phi k (i - 1)).card = i * (i + 1) * (i + 2) / 6 := by
  rw [card_phi_eq_bisnomial, bisnomial_four_sub hi1 hik]

/-- Upper tail formula for `(Phi k (4 * k + 1 - i)).card` (`1 ≤ i ≤ k + 1`). -/
theorem card_phi_tail {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    (Phi k (4 * k + 1 - i)).card = i * (i + 1) * (i + 2) / 6 := by
  rw [card_phi_eq_bisnomial, bisnomial_four_tail hi1 hik]

/-- Upper tail formula for `PhiOn S` with `S.card = 2` (`1 ≤ i ≤ k + 1`). -/
theorem card_phiOn_two_tail {S : Finset Dir} (hS : S.card = 2) {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    (PhiOn S k (2 * k + 1 - i)).card = i := by
  rw [card_phiOn_eq_bisnomial, hS, bisnomial_two_tail hi1 hik]

/-- Upper tail formula for `PhiOn S` with `S.card = 3` (`1 ≤ i ≤ k + 1`). -/
theorem card_phiOn_three_tail {S : Finset Dir} (hS : S.card = 3) {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    (PhiOn S k (3 * k + 1 - i)).card = i * (i + 1) / 2 := by
  rw [card_phiOn_eq_bisnomial, hS, bisnomial_three_tail hi1 hik]

/-- Upper tail formula for `PhiOn S` with `S.card = 4` (`1 ≤ i ≤ k + 1`). -/
theorem card_phiOn_four_tail {S : Finset Dir} (hS : S.card = 4) {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    (PhiOn S k (4 * k + 1 - i)).card = i * (i + 1) * (i + 2) / 6 := by
  rw [card_phiOn_eq_bisnomial, hS, bisnomial_four_tail hi1 hik]

/-- Lower boundary figurate formula for `PhiOn S` (`1 ≤ S.card` and `n ≤ k`):
`|(PhiOn S k n)| = (n + S.card - 1).choose (S.card - 1)`. -/
theorem card_phiOn_eq_choose_of_le {S : Finset Dir} (hS : 1 ≤ S.card) {k n : ℕ} (hnk : n ≤ k) :
    (PhiOn S k n).card = (n + S.card - 1).choose (S.card - 1) := by
  rw [card_phiOn_eq_bisnomial, Combinatorics.bisnomial_eq_choose_of_le hS hnk]

/-- Stabilization of `|(PhiOn S k n)|` for `n ≤ k ≤ k'` (orange values in
`fig:where2start_table`): once `k ≥ n`, increasing `k` no longer changes `(PhiOn S k n).card`. -/
theorem card_phiOn_eq_of_le_k {S : Finset Dir} {k k' n : ℕ} (hnk : n ≤ k) (hkk' : k ≤ k') :
    (PhiOn S k' n).card = (PhiOn S k n).card := by
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · rw [card_phiOn_eq_bisnomial, card_phiOn_eq_bisnomial, hS0,
      Combinatorics.bisnomial_zero_left, Combinatorics.bisnomial_zero_left]
  · rw [card_phiOn_eq_choose_of_le hSpos (hnk.trans hkk'), card_phiOn_eq_choose_of_le hSpos hnk]

/-- Concrete count `|(Phi 2 3)| = 16` (`where2start_table.png`, `k = 2`, `n = 3`). -/
theorem card_phi_two_three : (Phi 2 3).card = 16 := by decide

/-- Refutation of the `main.tex:398` prose typo claiming `|(Phi 2 3)| = 4`. -/
theorem card_phi_two_three_ne_four : (Phi 2 3).card ≠ 4 := by decide

/-- Sharp repaired 4-way case for `k = 2`: `|(Phi 2 7)| = 4` (`main.tex:502`,
`where2start_table.png`). -/
theorem card_phi_two_seven : (Phi 2 7).card = 4 := by
  rw [card_phi_eq_bisnomial, bisnomial_four_tail (k := 2) (i := 2) (by omega) (by omega)]

/-- Sharp repaired 4-way case for `n = 3`: `|(Phi 1 3)| = 4` (`where2start_table.png`). -/
theorem card_phi_one_three : (Phi 1 3).card = 4 := by decide

/-- Concrete count `|(Phi 10 20)| = 891` (`main.tex:398`). -/
theorem card_phi_ten_twenty : (Phi 10 20).card = 891 := by
  rw [card_phi_eq_bisnomial]
  have h := Combinatorics.bisnomial_eq_sum_div (n := 4) (by omega) (k := 20) (s := 10) (by omega)
  norm_num [Finset.sum_range_succ] at h
  have hc23 : Nat.choose 23 3 = 1771 := by decide
  have hc12 : Nat.choose 12 3 = 220 := by decide
  omega

/-- Concrete enumeration of `Phi 2 2` (`main.tex:455`): all 10 connection configurations of
magnitude 2 in a 2-grid. -/
theorem phi_two_two :
    Phi 2 2 =
      {Multiset.ofList [.top, .top], Multiset.ofList [.right, .right],
       Multiset.ofList [.bottom, .bottom], Multiset.ofList [.left, .left],
       Multiset.ofList [.top, .right], Multiset.ofList [.top, .bottom],
       Multiset.ofList [.top, .left], Multiset.ofList [.right, .bottom],
       Multiset.ofList [.right, .left], Multiset.ofList [.bottom, .left]} := by decide

/-- Concrete count `|(Phi 2 2)| = 10` (`main.tex:455`). -/
theorem card_phi_two_two : (Phi 2 2).card = 10 := by
  rw [card_phi_eq_bisnomial, bisnomial_four_sub (k := 2) (i := 3) (by omega) (by omega)]

/-! ### Builder Application `applyBuilder` -/

/-- Domain predicate and computable check for applying configuration `ω` at node `p` in `Γ`. -/
def BuilderValid (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) : Prop :=
  p ∈ Γ.nodes ∧ ω.card ≤ Γ.magn p ∧ ∀ d : Dir, 0 < ω.count d →
    ∃ q, neighbor? Γ.nodes p d = some q ∧ Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q
theorem builderValid_iff (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) :
    BuilderValid Γ p ω ↔ p ∈ Γ.nodes ∧ ω.card ≤ Γ.magn p ∧ ∀ d : Dir, 0 < ω.count d →
      ∃ q, neighbor? Γ.nodes p d = some q ∧
        Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q := Iff.rfl
/-- Boolean single-direction capacity and neighbor-magnitude check at `p`. -/
@[expose] def builderDirBool (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) (d : Dir) : Bool :=
  if 0 < ω.count d then match neighbor? Γ.nodes p d with
    | some q => decide (Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q) | none => false
  else true
theorem builderDirBool_eq_true_iff (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) (d : Dir) :
    builderDirBool Γ p ω d = true ↔ (0 < ω.count d → ∃ q, neighbor? Γ.nodes p d = some q ∧
      Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q) := by
  rw [builderDirBool]
  split_ifs with hpos <;> [cases neighbor? Γ.nodes p d <;> simp [hpos]; simp [hpos]]
/-- Computable `Decidable` instance for `BuilderValid`. -/
instance instDecidableBuilderValid (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) :
    Decidable (BuilderValid Γ p ω) :=
  decidable_of_iff (p ∈ Γ.nodes ∧ ω.card ≤ Γ.magn p ∧ ∀ d : Dir, builderDirBool Γ p ω d = true)
    (by rw [builderValid_iff]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
          forall_congr' fun d ↦ builderDirBool_eq_true_iff Γ p ω d)
/-- Submultisets of a valid builder configuration remain valid. -/
theorem BuilderValid.mono_multiset {Γ : NumberedGrid} {p : ℕ × ℕ} {ω τ : Multiset Dir}
    (h : BuilderValid Γ p ω) (hle : τ ≤ ω) : BuilderValid Γ p τ := by
  rcases h with ⟨hp, hcard, hdir⟩
  refine ⟨hp, (Multiset.card_le_card hle).trans hcard, fun d hpos ↦ ?_⟩
  have hcnt := Multiset.le_iff_count.mp hle d
  obtain ⟨q, hq, hk, hm⟩ := hdir d (lt_of_lt_of_le hpos hcnt)
  exact ⟨q, hq, by omega, hcnt.trans hm⟩
/-- Number of connections in `ω` directed from `p` to `q` in `nodes`. -/
@[expose] def dirCountTo (nodes : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) (ω : Multiset Dir) : ℕ :=
  ∑ d : Dir, if neighbor? nodes p d = some q then ω.count d else 0
theorem dirCountTo_def (nodes : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) (ω : Multiset Dir) :
    dirCountTo nodes p q ω = ∑ d : Dir, if neighbor? nodes p d = some q then ω.count d else 0 := rfl
/-- If `q` is the `d`-neighbor of `p`, `dirCountTo` equals `ω.count d`. -/
theorem dirCountTo_of_neighbor? {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} {d : Dir}
    (h : neighbor? nodes p d = some q) (ω : Multiset Dir) : dirCountTo nodes p q ω = ω.count d := by
  rw [dirCountTo_def, Finset.sum_eq_single d]
  · simp [h]
  · exact fun d' _ hne ↦ ite_eq_right_iff.mpr fun h' ↦ absurd (neighbor?_inj_dir h' h) hne
  · exact fun hd ↦ absurd (Finset.mem_univ d) hd
/-- `dirCountTo` vanishes when `q` is not a neighbor of `p`. -/
theorem dirCountTo_eq_zero_of_not_mem_neighborFinset {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ}
    (hq : q ∉ neighborFinset nodes p) (ω : Multiset Dir) : dirCountTo nodes p q ω = 0 := by
  rw [dirCountTo_def]; refine Finset.sum_eq_zero fun d _ ↦ ite_eq_right_iff.mpr fun hd ↦ ?_
  exact absurd (mem_neighborFinset_iff.mpr ⟨d, hd⟩) hq
@[simp] theorem dirCountTo_zero (nodes : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) :
    dirCountTo nodes p q 0 = 0 := by simp [dirCountTo_def]
/-- Number of connections added by `ω` at `p` along an undirected pair `e : Sym2 (ℕ × ℕ)`. -/
@[expose] def edgeDelta (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (ω : Multiset Dir)
    (e : Sym2 (ℕ × ℕ)) : ℕ :=
  ∑ d : Dir, match neighbor? nodes p d with
    | some q => if e = s(p, q) then ω.count d else 0 | none => 0
theorem edgeDelta_def (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (ω : Multiset Dir) (e : Sym2 (ℕ × ℕ)) :
    edgeDelta nodes p ω e = ∑ d : Dir, match neighbor? nodes p d with
      | some q => if e = s(p, q) then ω.count d else 0 | none => 0 := rfl
@[simp] theorem edgeDelta_mk_left (nodes : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) (ω : Multiset Dir) :
    edgeDelta nodes p ω s(p, q) = dirCountTo nodes p q ω := by
  rw [edgeDelta_def, dirCountTo_def]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  cases h : neighbor? nodes p d with
  | none => simp
  | some r =>
    by_cases hqr : r = q
    · subst hqr; simp
    · have hneq : s(p, q) ≠ s(p, r) := fun hc ↦
        (Sym2.eq_iff.mp hc).elim (fun h1 ↦ hqr h1.2.symm) (fun h2 ↦ neighbor?_ne h h2.1)
      simp [hqr, hneq]
@[simp] theorem edgeDelta_mk_right (nodes : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) (ω : Multiset Dir) :
    edgeDelta nodes p ω s(q, p) = dirCountTo nodes p q ω := by rw [Sym2.eq_swap, edgeDelta_mk_left]
/-- `edgeDelta` vanishes on pairs not incident to `p`. -/
theorem edgeDelta_eq_zero_of_ne {nodes : Finset (ℕ × ℕ)} {p u v : ℕ × ℕ}
    (hu : u ≠ p) (hv : v ≠ p) (ω : Multiset Dir) : edgeDelta nodes p ω s(u, v) = 0 := by
  rw [edgeDelta_def]; refine Finset.sum_eq_zero fun d _ ↦ ?_
  cases neighbor? nodes p d with
  | none => rfl
  | some q => exact ite_eq_right_iff.mpr fun heq ↦
      (Sym2.eq_iff.mp heq).elim (fun h ↦ absurd h.1 hu) (fun h ↦ absurd h.2 hv)
@[simp] theorem edgeDelta_zero (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (e : Sym2 (ℕ × ℕ)) :
    edgeDelta nodes p 0 e = 0 := by
  rw [edgeDelta_def]; refine Finset.sum_eq_zero fun d _ ↦ ?_; cases neighbor? nodes p d <;> simp
private theorem exists_neighbor?_of_edgeDelta_ne_zero {nodes : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    {ω : Multiset Dir} {e : Sym2 (ℕ × ℕ)} (h : edgeDelta nodes p ω e ≠ 0) :
    ∃ d q, neighbor? nodes p d = some q ∧ e = s(p, q) ∧ 0 < ω.count d := by
  rw [edgeDelta_def] at h; obtain ⟨d, _, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  cases hnbr : neighbor? nodes p d with
  | none => simp [hnbr] at hdne
  | some q =>
    simp only [hnbr] at hdne; by_cases heq : e = s(p, q)
    · simp only [heq, ↓reduceIte] at hdne; exact ⟨d, q, hnbr, heq, Nat.pos_of_ne_zero hdne⟩
    · simp [heq] at hdne
/-- Apply the builder update for `ω` at `p` in `Γ` (identity outside `BuilderValid`). -/
@[expose] def applyBuilder (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) : NumberedGrid :=
  if h : BuilderValid Γ p ω then
    { k := Γ.k, k_pos := Γ.k_pos, nodes := Γ.nodes
      magn := fun u ↦ if u = p then Γ.magn p - ω.card else Γ.magn u - dirCountTo Γ.nodes p u ω
      magn_support := fun u hu ↦ by
        have hne : u ≠ p := fun heq ↦ hu (heq ▸ h.1); simp [hne, Γ.magn_support u hu]
      mult := fun e ↦ Γ.mult e + edgeDelta Γ.nodes p ω e
      mult_le_k := fun e ↦ by
        by_cases hdel : edgeDelta Γ.nodes p ω e = 0
        · rw [hdel, add_zero]; exact Γ.mult_le_k e
        · obtain ⟨d, q, hnbr, rfl, hpos⟩ := exists_neighbor?_of_edgeDelta_ne_zero hdel
          rw [edgeDelta_mk_left, dirCountTo_of_neighbor? hnbr]
          obtain ⟨q', hq', hk, _⟩ := h.2.2 d hpos; exact Option.some.inj (hq'.symm.trans hnbr) ▸ hk
      mult_support := fun u v hne ↦ by
        by_cases hm : Γ.mult s(u, v) ≠ 0
        · exact Γ.mult_support u v hm
        · push Not at hm; rw [hm, zero_add] at hne
          obtain ⟨d, q, hnbr, heq, _⟩ := exists_neighbor?_of_edgeDelta_ne_zero hne
          have hpq := neighbor?_mem hnbr; have hadj := areNeighbors_iff.mpr ⟨d, hnbr⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hpq.1, hpq.2, hadj⟩
          · exact ⟨hpq.2, hpq.1, areNeighbors_comm.mp hadj⟩ }
  else Γ
@[simp] theorem applyBuilder_k (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) :
    (applyBuilder Γ p ω).k = Γ.k := by by_cases hv : BuilderValid Γ p ω <;> simp [applyBuilder, hv]
@[simp] theorem applyBuilder_nodes (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) :
    (applyBuilder Γ p ω).nodes = Γ.nodes := by
  by_cases hv : BuilderValid Γ p ω <;> simp [applyBuilder, hv]
@[simp] theorem applyBuilder_of_not_valid {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir}
    (h : ¬ BuilderValid Γ p ω) : applyBuilder Γ p ω = Γ := by simp [applyBuilder, h]
@[simp] theorem applyBuilder_magn {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir}
    (h : BuilderValid Γ p ω) (u : ℕ × ℕ) : (applyBuilder Γ p ω).magn u =
      if u = p then Γ.magn p - ω.card else Γ.magn u - dirCountTo Γ.nodes p u ω := by
  simp [applyBuilder, h]
@[simp] theorem applyBuilder_mult {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir}
    (h : BuilderValid Γ p ω) (e : Sym2 (ℕ × ℕ)) :
    (applyBuilder Γ p ω).mult e = Γ.mult e + edgeDelta Γ.nodes p ω e := by simp [applyBuilder, h]
@[simp] theorem applyBuilder_zero (Γ : NumberedGrid) (p : ℕ × ℕ) : applyBuilder Γ p 0 = Γ := by
  by_cases hv : BuilderValid Γ p 0
  · ext x <;> [simp; simp; (by_cases hxp : x = p <;> simp [hv, hxp]); simp [hv]]
  · exact applyBuilder_of_not_valid hv
/-- Applying a valid builder configuration preserves `incidenceCount u + magn u` at every vertex
`u`. -/
theorem incidenceCount_add_magn_applyBuilder {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir}
    (h : BuilderValid Γ p ω) (u : ℕ × ℕ) :
    (applyBuilder Γ p ω).toGraph.incidenceCount u + (applyBuilder Γ p ω).magn u =
      Γ.toGraph.incidenceCount u + Γ.magn u := by
  rw [NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors,
    NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors,
    applyBuilder_nodes, applyBuilder_magn h]
  have hsum_mult : ∑ v ∈ neighborFinset Γ.nodes u, (applyBuilder Γ p ω).mult s(u, v) =
      (∑ v ∈ neighborFinset Γ.nodes u, Γ.mult s(u, v)) +
        ∑ v ∈ neighborFinset Γ.nodes u, edgeDelta Γ.nodes p ω s(u, v) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ applyBuilder_mult h s(u, v)
  rw [hsum_mult]; by_cases hup : u = p
  · subst hup; simp only [↓reduceIte]
    have hsum_del : ∑ v ∈ neighborFinset Γ.nodes u, edgeDelta Γ.nodes u ω s(u, v) = ω.card := by
      calc ∑ v ∈ neighborFinset Γ.nodes u, edgeDelta Γ.nodes u ω s(u, v)
          = ∑ v ∈ neighborFinset Γ.nodes u, dirCountTo Γ.nodes u v ω :=
            Finset.sum_congr rfl fun v _ ↦ edgeDelta_mk_left Γ.nodes u v ω
        _ = ∑ d : Dir, match neighbor? Γ.nodes u d with
              | some v => dirCountTo Γ.nodes u v ω | none => 0 :=
            sum_neighborFinset Γ.nodes u (fun v ↦ dirCountTo Γ.nodes u v ω)
        _ = ∑ d : Dir, ω.count d := Finset.sum_congr rfl fun d _ ↦ by
            cases hnbr : neighbor? Γ.nodes u d with
            | some v => exact dirCountTo_of_neighbor? hnbr ω
            | none =>
              by_contra hne
              obtain ⟨v, hv, _⟩ := h.2.2 d (Nat.pos_of_ne_zero (Ne.symm hne)); simp [hnbr] at hv
        _ = ω.card := by rw [sum_dir_univ, card_dir_multiset_eq_sum_counts]
    have := h.2.1; omega
  · simp only [hup, ↓reduceIte]; by_cases hnbr : u ∈ neighborFinset Γ.nodes p
    · obtain ⟨d, hd⟩ := mem_neighborFinset_iff.mp hnbr
      have hp_nbr := mem_neighborFinset_iff.mpr ⟨d.opposite, neighbor?_opposite_iff.mp hd⟩
      have hsum_del : ∑ v ∈ neighborFinset Γ.nodes u, edgeDelta Γ.nodes p ω s(u, v) =
          dirCountTo Γ.nodes p u ω := by
        rw [Finset.sum_eq_single p]
        · exact edgeDelta_mk_right Γ.nodes p u ω
        · exact fun v _ hvp ↦ edgeDelta_eq_zero_of_ne hup hvp ω
        · exact fun hp_not ↦ absurd hp_nbr hp_not
      have hcnt_le : dirCountTo Γ.nodes p u ω ≤ Γ.magn u := by
        rw [dirCountTo_of_neighbor? hd]; by_cases hpos : 0 < ω.count d
        · obtain ⟨q, hq, _, hm⟩ := h.2.2 d hpos; exact Option.some.inj (hq.symm.trans hd) ▸ hm
        · omega
      omega
    · have hdir0 := dirCountTo_eq_zero_of_not_mem_neighborFinset hnbr ω
      have hsum_del : ∑ v ∈ neighborFinset Γ.nodes u, edgeDelta Γ.nodes p ω s(u, v) = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hvp : v = p
        · subst hvp; rw [edgeDelta_mk_right, hdir0]
        · exact edgeDelta_eq_zero_of_ne hup hvp ω
      omega

/-! ### Feasible Configurations $\Phi_{\Gamma_k}[p]$ and Guaranteed Connections $\omega^*(p)$ -/

/-- One-step reachability expansion in `Γ` along active (`0 < mult`) neighbor connections. -/
@[expose] def reachStep (Γ : NumberedGrid) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S ∪ S.biUnion fun u ↦ (neighborFinset Γ.nodes u).filter fun v ↦ 0 < Γ.mult s(u, v)
/-- Computable finite reachable vertex set from `u₀` in `Γ` via `Γ.nodes.card` BFS steps. -/
@[expose] def reachFinset (Γ : NumberedGrid) (u₀ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (reachStep Γ)^[Γ.nodes.card] {u₀}
private theorem subset_reachStep (Γ : NumberedGrid) (S : Finset (ℕ × ℕ)) :
    S ⊆ reachStep Γ S := Finset.subset_union_left
private theorem reachStep_subset_nodes (Γ : NumberedGrid) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Γ.nodes) : reachStep Γ S ⊆ Γ.nodes := fun _ hv ↦ by
  rcases Finset.mem_union.mp hv with hvS | hvB
  · exact hS hvS
  · obtain ⟨u, _, huv⟩ := Finset.mem_biUnion.mp hvB
    obtain ⟨⟨d, hd⟩, _⟩ := (Finset.mem_filter.mp huv).imp_left mem_neighborFinset_iff.mp
    exact (neighbor?_mem hd).2
private theorem iterate_reachStep_mem_self (Γ : NumberedGrid) (u₀ : ℕ × ℕ) :
    ∀ m, u₀ ∈ (reachStep Γ)^[m] {u₀}
  | 0 => Finset.mem_singleton_self u₀
  | m + 1 => Function.iterate_succ_apply' (reachStep Γ) m {u₀} ▸
      Finset.subset_union_left (iterate_reachStep_mem_self Γ u₀ m)
private theorem iterate_reachStep_subset_nodes (Γ : NumberedGrid) {u₀ : ℕ × ℕ}
    (hu₀ : u₀ ∈ Γ.nodes) : ∀ m, (reachStep Γ)^[m] {u₀} ⊆ Γ.nodes
  | 0 => Finset.singleton_subset_iff.mpr hu₀
  | m + 1 => Function.iterate_succ_apply' (reachStep Γ) m {u₀} ▸
      reachStep_subset_nodes Γ (iterate_reachStep_subset_nodes Γ hu₀ m)
private theorem iterate_reachStep_reachable (Γ : NumberedGrid) {u₀ : ℕ × ℕ} (hu₀ : u₀ ∈ Γ.nodes) :
    ∀ m, ∀ v ∈ (reachStep Γ)^[m] {u₀}, Γ.toGraph.Reachable u₀ v
  | 0, v, hv => by
    rw [Function.iterate_zero_apply, Finset.mem_singleton] at hv
    subst hv; exact Graph.Reachable.refl (by simpa using hu₀)
  | m + 1, v, hv => by
    rw [Function.iterate_succ_apply', reachStep, Finset.mem_union] at hv
    rcases hv with hvS | hvB
    · exact iterate_reachStep_reachable Γ hu₀ m v hvS
    · obtain ⟨u, huS, huv⟩ := Finset.mem_biUnion.mp hvB
      rw [Finset.mem_filter, mem_neighborFinset_iff] at huv; rcases huv with ⟨⟨d, hd⟩, hpos⟩
      have hlink : Γ.toGraph.IsLink (s(u, v), 0) u v :=
        (NumberedGrid.isLink_toGraph_iff _ _ _ _).mpr
          ⟨(neighbor?_mem hd).1, (neighbor?_mem hd).2, neighbor?_ne hd, rfl, hpos⟩
      exact (iterate_reachStep_reachable Γ hu₀ m u huS).trans hlink.reachable
private theorem iterate_fixed_of_lt_card {Γ : NumberedGrid} {u₀ : ℕ × ℕ} :
    ∀ m, reachStep Γ ((reachStep Γ)^[m] {u₀}) = (reachStep Γ)^[m] {u₀} ∨
      m + 2 ≤ (reachStep Γ ((reachStep Γ)^[m] {u₀})).card
  | 0 => by
    rw [Function.iterate_zero_apply]
    by_cases heq : reachStep Γ {u₀} = {u₀}
    · exact Or.inl heq
    · have hlt := Finset.card_lt_card
        (ssubset_of_subset_of_ne (subset_reachStep Γ {u₀}) (Ne.symm heq))
      simp only [Finset.card_singleton] at hlt; exact Or.inr (by omega)
  | m + 1 => by
    by_cases heq : reachStep Γ ((reachStep Γ)^[m + 1] {u₀}) = (reachStep Γ)^[m + 1] {u₀}
    · exact Or.inl heq
    · rcases iterate_fixed_of_lt_card m with hfix | hcard
      · rw [Function.iterate_succ_apply', hfix] at heq; exact absurd hfix heq
      · have hlt := Finset.card_lt_card
          (ssubset_of_subset_of_ne (subset_reachStep Γ _) (Ne.symm heq))
        rw [Function.iterate_succ_apply'] at hlt ⊢; exact Or.inr (by omega)
private theorem edgeCut_reachFinset_eq_empty {Γ : NumberedGrid} {u₀ : ℕ × ℕ}
    (hu₀ : u₀ ∈ Γ.nodes) : Γ.toGraph.edgeCut (reachFinset Γ u₀ : Set (ℕ × ℕ)) = ∅ := by
  have hfix : reachStep Γ (reachFinset Γ u₀) = reachFinset Γ u₀ := by
    rcases iterate_fixed_of_lt_card (Γ := Γ) (u₀ := u₀) Γ.nodes.card with h | hcard
    · exact h
    · have := Finset.card_le_card
        (reachStep_subset_nodes Γ (iterate_reachStep_subset_nodes Γ hu₀ Γ.nodes.card))
      omega
  ext e; simp only [Graph.mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u v hlink hu hv
  rcases (NumberedGrid.isLink_toGraph_iff Γ e u v).mp hlink with ⟨_, _, _, _, hlt⟩
  have hnbr : AreNeighbors Γ.nodes u v := (Γ.mult_support u v (by omega)).2.2
  have hv_mem : v ∈ reachStep Γ (reachFinset Γ u₀) := Finset.mem_union.mpr (Or.inr
    (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hnbr, by omega⟩⟩))
  rw [hfix] at hv_mem; exact hv hv_mem
/-- Finite-domain characterization of `IsNonCrossing` restricted to active neighbor pairs. -/
theorem isNonCrossing_iff_nodes (Γ : NumberedGrid) :
    Γ.IsNonCrossing ↔
      ∀ u₁ ∈ Γ.nodes, ∀ v₁ ∈ neighborFinset Γ.nodes u₁, 0 < Γ.mult s(u₁, v₁) →
        ∀ u₂ ∈ Γ.nodes, ∀ v₂ ∈ neighborFinset Γ.nodes u₂, 0 < Γ.mult s(u₂, v₂) →
          ¬ EdgesCross u₁ v₁ u₂ v₂ := by
  rw [NumberedGrid.isNonCrossing_def]
  refine ⟨fun h u₁ _ v₁ _ hm₁ u₂ _ v₂ _ hm₂ ↦ h u₁ v₁ u₂ v₂ hm₁ hm₂, fun h u₁ v₁ u₂ v₂ hm₁ hm₂ ↦ ?_⟩
  have hs₁ := Γ.mult_support u₁ v₁ (Nat.ne_of_gt hm₁)
  have hs₂ := Γ.mult_support u₂ v₂ (Nat.ne_of_gt hm₂)
  exact h u₁ hs₁.1 v₁ hs₁.2.2 hm₁ u₂ hs₂.1 v₂ hs₂.2.2 hm₂
/-- Equivalence between existence of an isolated solved proper subset and a BFS component check. -/
theorem exists_isolated_solved_subset_iff (Γ : NumberedGrid) :
    (∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
      (∀ u ∈ U, Γ.magn u = 0) ∧ Γ.toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅) ↔
    ∃ u₀ ∈ Γ.nodes, Γ.magn u₀ = 0 ∧
      (∀ v ∈ reachFinset Γ u₀, Γ.magn v = 0) ∧ reachFinset Γ u₀ ≠ Γ.nodes := by
  constructor
  · rintro ⟨U, ⟨u₀, hu₀U⟩, hUssub, hUzero, hcut⟩; have hu₀ : u₀ ∈ Γ.nodes := hUssub.1 hu₀U
    have hRsub : reachFinset Γ u₀ ⊆ U := fun v hv ↦
      (iterate_reachStep_reachable Γ hu₀ Γ.nodes.card v hv).mem_of_edgeCut_eq_empty hcut hu₀U
    refine ⟨u₀, hu₀, hUzero u₀ hu₀U, fun v hv ↦ hUzero v (hRsub hv), fun heq ↦ ?_⟩
    rw [heq] at hRsub; exact absurd (le_antisymm hUssub.1 hRsub) hUssub.ne
  · rintro ⟨u₀, hu₀, _, hzero, hne⟩
    exact ⟨reachFinset Γ u₀, ⟨u₀, iterate_reachStep_mem_self Γ u₀ Γ.nodes.card⟩,
      ssubset_of_subset_of_ne (iterate_reachStep_subset_nodes Γ hu₀ Γ.nodes.card) hne,
      hzero, edgeCut_reachFinset_eq_empty hu₀⟩
/-- Any disconnected completed grid contains a nonempty proper solved subset with empty edge
cut. -/
theorem exists_isolated_solved_subset_of_not_connected {Γ : NumberedGrid} {p : ℕ × ℕ}
    (hp : p ∈ Γ.nodes) (hzero : ∀ u ∈ Γ.nodes, Γ.magn u = 0) (hdisc : ¬ Γ.toGraph.Connected) :
    ∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
      (∀ u ∈ U, Γ.magn u = 0) ∧ Γ.toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅ := by
  have hne : reachFinset Γ p ≠ Γ.nodes := by
    intro heq
    apply hdisc
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨p, by simpa using hp⟩, fun x y hx hy ↦ ?_⟩
    have hx' : x ∈ reachFinset Γ p := by simpa [heq] using hx
    have hy' : y ∈ reachFinset Γ p := by simpa [heq] using hy
    exact (iterate_reachStep_reachable Γ hp Γ.nodes.card x hx').symm.trans
      (iterate_reachStep_reachable Γ hp Γ.nodes.card y hy')
  exact (exists_isolated_solved_subset_iff Γ).mpr ⟨p, hp, hzero p hp,
    fun v hv ↦ hzero v (iterate_reachStep_subset_nodes Γ hp Γ.nodes.card hv), hne⟩

/-- Feasibility of configuration `ω` at node `p` in `Γ` ($\omega \in \Phi_{\Gamma_k}[p]$). -/
def FeasibleConfig (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) : Prop :=
  p ∈ Γ.nodes ∧ ω ∈ nodePhi Γ p ∧
  (∀ d : Dir, 0 < ω.count d → ∃ q, neighbor? Γ.nodes p d = some q ∧
    Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q) ∧
  (applyBuilder Γ p ω).IsNonCrossing ∧
  (¬ ∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
    (∀ u ∈ U, (applyBuilder Γ p ω).magn u = 0) ∧
    (applyBuilder Γ p ω).toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅) ∧
  (¬ ∃ u ∈ Γ.nodes, 0 < (applyBuilder Γ p ω).magn u ∧
    ∀ v ∈ neighborFinset Γ.nodes u, (applyBuilder Γ p ω).magn v = 0)
theorem feasibleConfig_iff (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) :
    FeasibleConfig Γ p ω ↔ p ∈ Γ.nodes ∧ ω ∈ nodePhi Γ p ∧
      (∀ d : Dir, 0 < ω.count d → ∃ q, neighbor? Γ.nodes p d = some q ∧
        Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q) ∧
      (applyBuilder Γ p ω).IsNonCrossing ∧
      (¬ ∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
        (∀ u ∈ U, (applyBuilder Γ p ω).magn u = 0) ∧
        (applyBuilder Γ p ω).toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅) ∧
      (¬ ∃ u ∈ Γ.nodes, 0 < (applyBuilder Γ p ω).magn u ∧
        ∀ v ∈ neighborFinset Γ.nodes u, (applyBuilder Γ p ω).magn v = 0) := Iff.rfl
/-- Every feasible configuration is builder-valid. -/
theorem FeasibleConfig.builderValid {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir}
    (h : FeasibleConfig Γ p ω) : BuilderValid Γ p ω :=
  ⟨h.1, (mem_nodePhi_iff.mp h.2.1).1.le, h.2.2.1⟩
/-- Fast short-circuiting boolean test for `FeasibleConfig Γ p ω`. -/
@[expose] def feasibleConfigBool (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) : Bool :=
  decide (p ∈ Γ.nodes) && decide (ω.card = Γ.magn p ∧ ∀ d : Dir, ω.count d ≤ Γ.k) &&
  decide (∀ d : Dir, builderDirBool Γ p ω d = true) &&
  let Γ' := applyBuilder Γ p ω
  decide (¬ ∃ u ∈ Γ.nodes, 0 < Γ'.magn u ∧ ∀ v ∈ neighborFinset Γ.nodes u, Γ'.magn v = 0) &&
  decide (∀ u₁ ∈ Γ.nodes, ∀ v₁ ∈ neighborFinset Γ.nodes u₁, 0 < Γ'.mult s(u₁, v₁) →
    ∀ u₂ ∈ Γ.nodes, ∀ v₂ ∈ neighborFinset Γ.nodes u₂, 0 < Γ'.mult s(u₂, v₂) →
      ¬ EdgesCross u₁ v₁ u₂ v₂) &&
  decide (¬ ∃ u₀ ∈ Γ.nodes, Γ'.magn u₀ = 0 ∧
    (∀ v ∈ reachFinset Γ' u₀, Γ'.magn v = 0) ∧ reachFinset Γ' u₀ ≠ Γ.nodes)
/-- Computable `Decidable` instance for `FeasibleConfig`. -/
instance instDecidableFeasibleConfig (Γ : NumberedGrid) (p : ℕ × ℕ) (ω : Multiset Dir) :
    Decidable (FeasibleConfig Γ p ω) :=
  decidable_of_iff (feasibleConfigBool Γ p ω = true) (by
    rw [feasibleConfigBool]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hiso := exists_isolated_solved_subset_iff (applyBuilder Γ p ω)
    have hnc := isNonCrossing_iff_nodes (applyBuilder Γ p ω)
    rw [applyBuilder_nodes] at hiso hnc
    have hdir : (∀ d : Dir, builderDirBool Γ p ω d = true) ↔
        (∀ d : Dir, 0 < ω.count d → ∃ q, neighbor? Γ.nodes p d = some q ∧
          Γ.mult s(p, q) + ω.count d ≤ Γ.k ∧ ω.count d ≤ Γ.magn q) :=
      forall_congr' fun d ↦ builderDirBool_eq_true_iff Γ p ω d
    rw [feasibleConfig_iff, mem_nodePhi_iff, hdir, hnc, hiso]; tauto)
/-- Computable finite set $\Phi_{\Gamma_k}[p]$ of all feasible connection configurations at `p`. -/
@[expose] def phiFeasible (Γ : NumberedGrid) (p : ℕ × ℕ) : Finset (Multiset Dir) :=
  (nodePhi Γ p).filter fun ω ↦ FeasibleConfig Γ p ω
theorem phiFeasible_def (Γ : NumberedGrid) (p : ℕ × ℕ) :
    phiFeasible Γ p = (nodePhi Γ p).filter fun ω ↦ FeasibleConfig Γ p ω := rfl
@[simp] theorem mem_phiFeasible_iff {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir} :
    ω ∈ phiFeasible Γ p ↔ FeasibleConfig Γ p ω := by
  rw [phiFeasible_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩
/-- `phiFeasible Γ p` is a subset of `nodePhi Γ p`. -/
theorem phiFeasible_subset_nodePhi (Γ : NumberedGrid) (p : ℕ × ℕ) :
    phiFeasible Γ p ⊆ nodePhi Γ p := Finset.filter_subset _ _

/-- Connection configurations at node `p` restricted to its available neighbor directions in `Γ`. -/
@[expose] def nodeAvailPhi (Γ : NumberedGrid) (p : ℕ × ℕ) : Finset (Multiset Dir) :=
  PhiOn (availDirs Γ.nodes p) Γ.k (Γ.magn p)

theorem nodeAvailPhi_def (Γ : NumberedGrid) (p : ℕ × ℕ) :
    nodeAvailPhi Γ p = PhiOn (availDirs Γ.nodes p) Γ.k (Γ.magn p) := rfl

@[simp] theorem mem_nodeAvailPhi_iff {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir} :
    ω ∈ nodeAvailPhi Γ p ↔ ω.card = Γ.magn p ∧ (∀ d : Dir, ω.count d ≤ Γ.k) ∧
      ∀ d : Dir, 0 < ω.count d → d ∈ availDirs Γ.nodes p := by
  rw [nodeAvailPhi_def, mem_phiOn_iff]

/-- `phiFeasible Γ p` is a subset of `nodeAvailPhi Γ p`. -/
theorem phiFeasible_subset_nodeAvailPhi (Γ : NumberedGrid) (p : ℕ × ℕ) :
    phiFeasible Γ p ⊆ nodeAvailPhi Γ p := by
  intro ω hω
  rw [mem_phiFeasible_iff, feasibleConfig_iff, mem_nodePhi_iff] at hω
  rw [mem_nodeAvailPhi_iff]
  refine ⟨hω.2.1.1, hω.2.1.2, fun d hpos ↦ ?_⟩
  obtain ⟨q, hq, _⟩ := hω.2.2.1 d hpos
  exact mem_availDirs_iff.mpr (Option.isSome_iff_exists.mpr ⟨q, hq⟩)

/-- Cardinality of `nodeAvailPhi Γ p` equals `Combinatorics.bisnomial (Γ.neighborCount p)
(Γ.magn p) Γ.k`. -/
theorem card_nodeAvailPhi_eq_bisnomial (Γ : NumberedGrid) (p : ℕ × ℕ) :
    (nodeAvailPhi Γ p).card = Combinatorics.bisnomial (Γ.neighborCount p) (Γ.magn p) Γ.k := by
  rw [nodeAvailPhi_def, card_phiOn_eq_bisnomial, card_availDirs_grid]

/-- When `Γ.magn p = Γ.neighborCount p * Γ.k`, `nodeAvailPhi Γ p` has cardinality `1`. -/
theorem card_nodeAvailPhi_mul_eq_one {Γ : NumberedGrid} {p : ℕ × ℕ}
    (hm : Γ.magn p = Γ.neighborCount p * Γ.k) : (nodeAvailPhi Γ p).card = 1 := by
  rw [card_nodeAvailPhi_eq_bisnomial, hm, Combinatorics.bisnomial_self_mul]

/-- Guaranteed connections $\omega^*(p) = \bigcap_{\omega \in \Phi_{\Gamma_k}[p]} \omega$ at `p`. -/
@[expose] def omegaStar (Γ : NumberedGrid) (p : ℕ × ℕ) : Multiset Dir :=
  if h : (phiFeasible Γ p).Nonempty then
    dirMultisetOfCounts ((phiFeasible Γ p).inf' h fun ω ↦ ω.count .top)
      ((phiFeasible Γ p).inf' h fun ω ↦ ω.count .right)
      ((phiFeasible Γ p).inf' h fun ω ↦ ω.count .bottom)
      ((phiFeasible Γ p).inf' h fun ω ↦ ω.count .left)
  else 0
/-- Directional count of `omegaStar Γ p` equals the minimum count across `phiFeasible Γ p`. -/
theorem count_omegaStar_eq_inf' {Γ : NumberedGrid} {p : ℕ × ℕ}
    (h : (phiFeasible Γ p).Nonempty) (d : Dir) :
    (omegaStar Γ p).count d = (phiFeasible Γ p).inf' h (fun ω ↦ ω.count d) := by
  simp only [omegaStar, h, ↓reduceDIte]; cases d <;> simp
@[simp] theorem omegaStar_of_empty {Γ : NumberedGrid} {p : ℕ × ℕ} (h : phiFeasible Γ p = ∅) :
    omegaStar Γ p = 0 := by simp [omegaStar, h]
/-- `omegaStar Γ p` is a submultiset of every feasible configuration `ω ∈ phiFeasible Γ p`. -/
theorem omegaStar_le_of_mem_phiFeasible {Γ : NumberedGrid} {p : ℕ × ℕ} {ω : Multiset Dir}
    (hω : ω ∈ phiFeasible Γ p) : omegaStar Γ p ≤ ω :=
  Multiset.le_iff_count.mpr fun d ↦
    count_omegaStar_eq_inf' ⟨ω, hω⟩ d ▸ Finset.inf'_le (fun τ ↦ τ.count d) hω
/-- Greatest-lower-bound universal property of `omegaStar Γ p` on `phiFeasible Γ p`. -/
theorem le_omegaStar_iff {Γ : NumberedGrid} {p : ℕ × ℕ} (h : (phiFeasible Γ p).Nonempty)
    {τ : Multiset Dir} : τ ≤ omegaStar Γ p ↔ ∀ ω ∈ phiFeasible Γ p, τ ≤ ω := by
  simp only [Multiset.le_iff_count]
  refine ⟨fun hle ω hω d ↦
    (hle d).trans ((count_omegaStar_eq_inf' h d) ▸ Finset.inf'_le (fun σ ↦ σ.count d) hω),
    fun hall d ↦ ?_⟩
  rw [count_omegaStar_eq_inf' h d, Finset.le_inf'_iff]; exact fun ω hω ↦ hall ω hω d
/-- At any completed node (`Γ.magn p = 0`), `omegaStar Γ p = 0`. -/
theorem omegaStar_eq_zero_of_magn_zero {Γ : NumberedGrid} {p : ℕ × ℕ} (hm : Γ.magn p = 0) :
    omegaStar Γ p = 0 := by
  by_cases hne : (phiFeasible Γ p).Nonempty
  · obtain ⟨ω, hω⟩ := hne
    have hle := omegaStar_le_of_mem_phiFeasible hω
    have hcard : ω.card = 0 := ((mem_nodePhi_iff.mp (phiFeasible_subset_nodePhi Γ p hω)).1).trans hm
    rw [Multiset.card_eq_zero.mp hcard] at hle
    exact Multiset.le_zero.mp hle
  · exact omegaStar_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
/-- `omegaStar Γ p` is always builder-valid at any `p ∈ Γ.nodes`. -/
theorem builderValid_omegaStar {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∈ Γ.nodes) :
    BuilderValid Γ p (omegaStar Γ p) := by
  by_cases hne : (phiFeasible Γ p).Nonempty
  · obtain ⟨ω, hω⟩ := hne
    exact (mem_phiFeasible_iff.mp hω).builderValid.mono_multiset
      (omegaStar_le_of_mem_phiFeasible hω)
  · rw [omegaStar_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]
    exact ⟨hp, Nat.zero_le _, fun d hd ↦ by simp at hd⟩

/-! ### Solution Soundness (`solutionConfig`) -/

/-- Directional residual connection count `S.mult s(p, q) - Γ.mult s(p, q)` from `p` along `d`. -/
@[expose] def dirSolutionCount (Γ S : NumberedGrid) (p : ℕ × ℕ) (d : Dir) : ℕ :=
  match neighbor? Γ.nodes p d with | some q => S.mult s(p, q) - Γ.mult s(p, q) | none => 0
/-- Residual connection configuration at `p` induced by a candidate solution `S` of `Γ`. -/
@[expose] def solutionConfig (Γ S : NumberedGrid) (p : ℕ × ℕ) : Multiset Dir :=
  dirMultisetOfCounts (dirSolutionCount Γ S p .top) (dirSolutionCount Γ S p .right)
    (dirSolutionCount Γ S p .bottom) (dirSolutionCount Γ S p .left)
theorem solutionConfig_def (Γ S : NumberedGrid) (p : ℕ × ℕ) :
    solutionConfig Γ S p = dirMultisetOfCounts (dirSolutionCount Γ S p .top)
      (dirSolutionCount Γ S p .right) (dirSolutionCount Γ S p .bottom)
      (dirSolutionCount Γ S p .left) := rfl
@[simp] theorem count_solutionConfig (Γ S : NumberedGrid) (p : ℕ × ℕ) (d : Dir) :
    (solutionConfig Γ S p).count d = dirSolutionCount Γ S p d := by
  cases d <;> simp [solutionConfig_def]
/-- Directional count of `solutionConfig Γ S p` towards an existing `d`-neighbor `q`. -/
theorem count_solutionConfig_of_neighbor? {Γ S : NumberedGrid} {p q : ℕ × ℕ} {d : Dir}
    (h : neighbor? Γ.nodes p d = some q) :
    (solutionConfig Γ S p).count d = S.mult s(p, q) - Γ.mult s(p, q) := by
  rw [count_solutionConfig, dirSolutionCount, h]
/-- At any completed node (`Γ.magn u = 0`), any solution `S` of `Γ` agrees with `Γ.mult` on all
incident pairs `s(u, v)`. -/
theorem mult_eq_of_solves_of_magn_zero {S Γ : NumberedGrid} (hS : S.Solves Γ)
    {u : ℕ × ℕ} (hu : u ∈ Γ.nodes) (hm : Γ.magn u = 0) (v : ℕ × ℕ) :
    S.mult s(u, v) = Γ.mult s(u, v) := by
  rcases (NumberedGrid.solves_iff S Γ).mp hS with ⟨_, hSn, hmult, _, hdeg, _, _⟩
  by_cases hnbr : v ∈ neighborFinset Γ.nodes u
  · have hdeg_u := hdeg u hu
    rw [hm, add_zero, NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors,
      NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors, hSn] at hdeg_u
    have := sum_add_sub_of_le (neighborFinset Γ.nodes u)
      (fun w ↦ Γ.mult s(u, w)) (fun w ↦ S.mult s(u, w)) (fun w _ ↦ hmult s(u, w))
    have hdiff0 : ∑ w ∈ neighborFinset Γ.nodes u, (S.mult s(u, w) - Γ.mult s(u, w)) = 0 := by omega
    have := (Finset.sum_eq_zero_iff.mp hdiff0) v hnbr; have := hmult s(u, v); omega
  · rw [Γ.mult_eq_zero_of_not_areNeighbors hnbr, S.mult_eq_zero_of_not_areNeighbors (hSn ▸ hnbr)]
/-- Any solvable grid `Γ` has non-crossing existing connections. -/
theorem NumberedGrid.Solves.isNonCrossing_right {S Γ : NumberedGrid} (hS : S.Solves Γ) :
    Γ.IsNonCrossing := by
  rcases (NumberedGrid.solves_iff S Γ).mp hS with ⟨_, _, hmult, _, _, hnc, _⟩
  rw [NumberedGrid.isNonCrossing_def] at hnc ⊢
  exact fun u₁ v₁ u₂ v₂ hm₁ hm₂ ↦
    hnc u₁ v₁ u₂ v₂ (lt_of_lt_of_le hm₁ (hmult _)) (lt_of_lt_of_le hm₂ (hmult _))
/-- Any solvable grid `Γ` has no isolated solved proper subset of nodes. -/
theorem NumberedGrid.Solves.no_isolated_solved_subset {S Γ : NumberedGrid} (hS : S.Solves Γ) :
    ¬ ∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
      (∀ u ∈ U, Γ.magn u = 0) ∧ Γ.toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅ := by
  rintro ⟨U, ⟨x, hxU⟩, hUssub, hUzero, hcut⟩
  obtain ⟨y, hyNodes, hyU⟩ := Finset.exists_of_ssubset hUssub
  rcases (NumberedGrid.solves_iff S Γ).mp hS with ⟨_, hSn, _, _, _, _, hconn⟩
  have hreach : S.toGraph.Reachable x y :=
    hconn.reachable (by simpa [hSn] using hUssub.1 hxU) (by simpa [hSn] using hyNodes)
  obtain ⟨e, he⟩ := hreach.edgeCut_nonempty (S := (U : Set (ℕ × ℕ))) hxU hyU
  obtain ⟨u, v, hlink, huU, hvU⟩ := Graph.mem_edgeCut_iff.mp he
  rw [NumberedGrid.isLink_toGraph_iff, hSn] at hlink; rcases hlink with ⟨huN, hvN, hne, he1, hlt⟩
  rw [mult_eq_of_solves_of_magn_zero hS huN (hUzero u huU) v] at hlt
  have heΓ : e ∈ Γ.toGraph.edgeCut (U : Set (ℕ × ℕ)) := Graph.mem_edgeCut_iff.mpr
    ⟨u, v, (NumberedGrid.isLink_toGraph_iff Γ e u v).mpr ⟨huN, hvN, hne, he1, hlt⟩, huU, hvU⟩
  rw [hcut] at heΓ; exact heΓ
/-- Any solvable grid `Γ` has no incomplete node all of whose neighbors are completed. -/
theorem NumberedGrid.Solves.no_incomplete_with_complete_neighbors {S Γ : NumberedGrid}
    (hS : S.Solves Γ) :
    ¬ ∃ u ∈ Γ.nodes, 0 < Γ.magn u ∧ ∀ v ∈ neighborFinset Γ.nodes u, Γ.magn v = 0 := by
  rintro ⟨u, hu, hpos, hvzero⟩
  rcases (NumberedGrid.solves_iff S Γ).mp hS with ⟨_, hSn, _, _, hdeg, _, _⟩
  have hdeg_u := hdeg u hu
  rw [NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors,
    NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors, hSn] at hdeg_u
  have : ∑ v ∈ neighborFinset Γ.nodes u, S.mult s(u, v) =
      ∑ v ∈ neighborFinset Γ.nodes u, Γ.mult s(u, v) := Finset.sum_congr rfl fun v hv ↦ by
    obtain ⟨d, hd⟩ := mem_neighborFinset_iff.mp hv
    simpa only [Sym2.eq_swap] using
      mult_eq_of_solves_of_magn_zero hS (neighbor?_mem hd).2 (hvzero v hv) u
  omega
/-- The residual configuration `solutionConfig Γ S p` of any solution `S` has length `Γ.magn p`
and is builder-valid. -/
theorem builderValid_solutionConfig {S Γ : NumberedGrid} (hS : S.Solves Γ) {p : ℕ × ℕ}
    (hp : p ∈ Γ.nodes) :
    (solutionConfig Γ S p).card = Γ.magn p ∧ BuilderValid Γ p (solutionConfig Γ S p) := by
  rcases (NumberedGrid.solves_iff S Γ).mp hS with ⟨hSk, hSn, hmult, _, hdeg, _, _⟩
  have hmagn_node : ∀ u ∈ Γ.nodes,
      Γ.magn u = ∑ r ∈ neighborFinset Γ.nodes u, (S.mult s(u, r) - Γ.mult s(u, r)) := fun u hu ↦ by
    have hdeg_u := hdeg u hu
    rw [NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors,
      NumberedGrid.incidenceCount_toGraph_eq_sum_neighbors, hSn] at hdeg_u
    have := sum_add_sub_of_le (neighborFinset Γ.nodes u)
      (fun r ↦ Γ.mult s(u, r)) (fun r ↦ S.mult s(u, r)) (fun r _ ↦ hmult s(u, r))
    omega
  have hcard : (solutionConfig Γ S p).card = Γ.magn p := by
    rw [hmagn_node p hp, sum_neighborFinset Γ.nodes p (fun q ↦ S.mult s(p, q) - Γ.mult s(p, q)),
      solutionConfig_def, card_dirMultisetOfCounts, ← sum_dir_univ]; rfl
  refine ⟨hcard, hp, hcard.le, fun d hpos ↦ ?_⟩
  rw [count_solutionConfig, dirSolutionCount] at hpos ⊢
  cases hnbr : neighbor? Γ.nodes p d with
  | none => simp [hnbr] at hpos
  | some q =>
    simp only at hpos ⊢; refine ⟨q, rfl, ?_, ?_⟩
    · have := hmult s(p, q); have : S.mult s(p, q) ≤ Γ.k := hSk ▸ S.mult_le_k s(p, q); omega
    · rw [hmagn_node q (neighbor?_mem hnbr).2]
      have hp_in_q := mem_neighborFinset_iff.mpr ⟨d.opposite, neighbor?_opposite_iff.mp hnbr⟩
      simpa only [Sym2.eq_swap] using Finset.single_le_sum
        (f := fun r ↦ S.mult s(q, r) - Γ.mult s(q, r)) (fun _ _ ↦ Nat.zero_le _) hp_in_q
/-- Applying any submultiset `ω ≤ solutionConfig Γ S p` preserves `S.Solves`. -/
theorem solves_applyBuilder_of_le_solutionConfig {S Γ : NumberedGrid} (hS : S.Solves Γ)
    {p : ℕ × ℕ} (hp : p ∈ Γ.nodes) {ω : Multiset Dir} (hω : ω ≤ solutionConfig Γ S p) :
    S.Solves (applyBuilder Γ p ω) := by
  have hv : BuilderValid Γ p ω := (builderValid_solutionConfig hS hp).2.mono_multiset hω
  rcases (NumberedGrid.solves_iff S Γ).mp hS with ⟨hSk, hSn, hmult, hSm, hdeg, hnc, hconn⟩
  rw [NumberedGrid.solves_iff]
  refine ⟨by simp [hSk], by simp [hSn], fun e ↦ ?_, fun u hu ↦ hSm u (by simpa using hu),
    fun u hu ↦ ?_, hnc, hconn⟩
  · rw [applyBuilder_mult hv]
    by_cases hdel : edgeDelta Γ.nodes p ω e = 0
    · rw [hdel, add_zero]; exact hmult e
    · obtain ⟨d, q, hnbr, rfl, _⟩ := exists_neighbor?_of_edgeDelta_ne_zero hdel
      rw [edgeDelta_mk_left, dirCountTo_of_neighbor? hnbr]
      have : ω.count d ≤ S.mult s(p, q) - Γ.mult s(p, q) :=
        count_solutionConfig_of_neighbor? hnbr ▸ Multiset.le_iff_count.mp hω d
      have := hmult s(p, q); omega
  · have hu' : u ∈ Γ.nodes := by simpa using hu
    rw [incidenceCount_add_magn_applyBuilder hv u]; exact hdeg u hu'
/-- Soundness of $\Phi_{\Gamma_k}[p]$: for any solution `S` of `Γ`, `solutionConfig Γ S p` belongs
to `phiFeasible Γ p`. -/
theorem solutionConfig_mem_phiFeasible {S Γ : NumberedGrid} (hS : S.Solves Γ) {p : ℕ × ℕ}
    (hp : p ∈ Γ.nodes) : solutionConfig Γ S p ∈ phiFeasible Γ p := by
  obtain ⟨hcard, hv⟩ := builderValid_solutionConfig hS hp
  have hS' := solves_applyBuilder_of_le_solutionConfig hS hp le_rfl
  have hSk : S.k = Γ.k := ((NumberedGrid.solves_iff S Γ).mp hS).1
  rw [mem_phiFeasible_iff, feasibleConfig_iff]
  refine ⟨hp, mem_nodePhi_iff.mpr ⟨hcard, fun d ↦ ?_⟩, hv.2.2, hS'.isNonCrossing_right,
    by simpa only [applyBuilder_nodes] using hS'.no_isolated_solved_subset,
    by simpa only [applyBuilder_nodes] using hS'.no_incomplete_with_complete_neighbors⟩
  rw [count_solutionConfig, dirSolutionCount]
  cases neighbor? Γ.nodes p d with
  | none => exact Nat.zero_le _
  | some q => dsimp only; have : S.mult s(p, q) ≤ Γ.k := hSk ▸ S.mult_le_k s(p, q); omega
/-- If `phiFeasible Γ p = ∅` for some `p ∈ Γ.nodes`, then `Γ` is unsolvable. -/
theorem unsolvable_of_phiFeasible_eq_empty {Γ : NumberedGrid} {p : ℕ × ℕ} (hp : p ∈ Γ.nodes)
    (hempty : phiFeasible Γ p = ∅) : ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  have hmem := solutionConfig_mem_phiFeasible hS hp
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem
/-- Soundness of guaranteed connections $\omega^*(p)$: `omegaStar Γ p ≤ solutionConfig Γ S p` for
every solution `S` of `Γ`. -/
theorem omegaStar_le_solutionConfig {S Γ : NumberedGrid} (hS : S.Solves Γ) {p : ℕ × ℕ}
    (hp : p ∈ Γ.nodes) : omegaStar Γ p ≤ solutionConfig Γ S p :=
  omegaStar_le_of_mem_phiFeasible (solutionConfig_mem_phiFeasible hS hp)
/-- Applying guaranteed connections `omegaStar Γ p` preserves every solution `S` of `Γ`. -/
theorem solves_applyBuilder_omegaStar {S Γ : NumberedGrid} (hS : S.Solves Γ) {p : ℕ × ℕ}
    (hp : p ∈ Γ.nodes) : S.Solves (applyBuilder Γ p (omegaStar Γ p)) :=
  solves_applyBuilder_of_le_solutionConfig hS hp (omegaStar_le_solutionConfig hS hp)

/-! ### Worked Example: Computing $\Phi_{\Gamma_2}[p]$, $\Gamma'_2$, and $\omega^*$ -/

/-- Node set of the worked 2-grid $\Gamma_2$. -/
@[expose] def defofphiNodes : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (3, 1), (2, 2), (3, 2)}
/-- Initial magnitudes of the worked 2-grid $\Gamma_2$. -/
@[expose] def defofphiMagn : ℕ × ℕ → ℕ
  | (0, 0) | (1, 0) | (0, 1) | (1, 1) | (3, 2) => 2 | (2, 0) => 1
  | (3, 1) | (2, 2) => 3 | (2, 1) => 5 | _ => 0
/-- Initial 2-grid $\Gamma_2$ from the worked example. -/
@[expose] def defofphiGrid : NumberedGrid :=
  { k := 2, k_pos := Nat.zero_lt_two, nodes := defofphiNodes, magn := defofphiMagn
    magn_support := by
      rintro ⟨_ | _ | _ | _ | x, _ | _ | _ | y⟩ h <;> first | rfl | exact absurd (by decide) h
    mult := fun _ ↦ 0, mult_le_k := fun _ ↦ Nat.zero_le 2
    mult_support := fun _ _ h ↦ absurd rfl h }
/-- Updated 2-grid $\Gamma'_2 = u(p, 12)$ obtained by applying `{.top, .right}` at `(0, 0)`. -/
@[expose] def defofphiGrid' : NumberedGrid :=
  applyBuilder defofphiGrid (0, 0) (Multiset.ofList [.top, .right])
/-- Feasible configurations $\Phi_{\Gamma_2}[p] = \{12\}$ at the bottom-left node `(0, 0)`. -/
theorem phiFeasible_defofphiGrid :
    phiFeasible defofphiGrid (0, 0) = {Multiset.ofList [.top, .right]} := by decide
/-- Guaranteed connections $\omega^*(p) = 12$ at the bottom-left node `(0, 0)` of $\Gamma_2$. -/
theorem omegaStar_defofphiGrid :
    omegaStar defofphiGrid (0, 0) = Multiset.ofList [.top, .right] := by decide
/-- Feasible configurations $\Phi_{\Gamma'_2}[q] = \{11223, 11224, 11234, 12234\}$ at `(2, 1)`. -/
theorem phiFeasible_defofphiGrid' :
    phiFeasible defofphiGrid' (2, 1) =
      {Multiset.ofList [.top, .top, .right, .right, .bottom],
       Multiset.ofList [.top, .top, .right, .right, .left],
       Multiset.ofList [.top, .top, .right, .bottom, .left],
       Multiset.ofList [.top, .right, .right, .bottom, .left]} := by decide
/-- Guaranteed connections $\omega^*(q) = 12$ at the center node `(2, 1)` of $\Gamma'_2$. -/
theorem omegaStar_defofphiGrid' :
    omegaStar defofphiGrid' (2, 1) = Multiset.ofList [.top, .right] := by decide

private theorem defofphiGrid'_nodes : defofphiGrid'.nodes = defofphiNodes := by
  rw [defofphiGrid', applyBuilder_nodes]; rfl

private theorem le_solutionConfig_of_omegaStar_eq {S Γ : NumberedGrid} {p : ℕ × ℕ}
    {ω : Multiset Dir} (hS : S.Solves Γ) (hp : p ∈ Γ.nodes) (hω : omegaStar Γ p = ω) :
    ω ≤ solutionConfig Γ S p :=
  hω ▸ omegaStar_le_solutionConfig hS hp

/-- Any solution `S` to $\Gamma'_2$ (`defofphiGrid'`) must include the connections `12`
(`{.top, .right}`) at the center node `(2, 1)` (`main.tex:469`). -/
theorem defofphiGrid'_sol_contains {S : NumberedGrid} (hS : S.Solves defofphiGrid') :
    Multiset.ofList [.top, .right] ≤ solutionConfig defofphiGrid' S (2, 1) :=
  le_solutionConfig_of_omegaStar_eq hS (by rw [defofphiGrid'_nodes]; decide)
    omegaStar_defofphiGrid'

private def defofphiRawMult : ℕ × ℕ → ℕ × ℕ → ℕ
  | (0, 0), (0, 1) | (0, 0), (1, 0) | (0, 1), (1, 1) | (1, 0), (2, 0)
  | (1, 1), (2, 1) | (2, 2), (3, 2) | (3, 1), (3, 2) => 1
  | (2, 1), (2, 2) | (2, 1), (3, 1) => 2
  | _, _ => 0

private theorem defofphiRawMult_spec {u v : ℕ × ℕ} (h : defofphiRawMult u v ≠ 0) :
    defofphiRawMult u v ≤ 2 ∧ defofphiRawMult v u = 0 ∧ u ∈ defofphiNodes ∧
      v ∈ defofphiNodes ∧ AreNeighbors defofphiNodes u v ∧
      max u.1 v.1 ≤ min u.1 v.1 + 1 := by
  unfold defofphiRawMult at h; split at h <;> first | exact absurd rfl h | decide

/-- Explicit completed $2$-grid solving the worked example `defofphiGrid` and `defofphiGrid'`. -/
def defofphiSolution : NumberedGrid where
  k := 2
  k_pos := Nat.zero_lt_two
  nodes := defofphiNodes
  magn := fun _ ↦ 0
  magn_support := fun _ _ ↦ rfl
  mult := Sym2.lift ⟨fun u v ↦ defofphiRawMult u v + defofphiRawMult v u,
    fun _ _ ↦ add_comm _ _⟩
  mult_le_k := Sym2.ind fun u v ↦ by
    change defofphiRawMult u v + defofphiRawMult v u ≤ 2
    by_cases h1 : defofphiRawMult u v = 0
    · by_cases h2 : defofphiRawMult v u = 0 <;> [omega; (have := defofphiRawMult_spec h2; omega)]
    · have := defofphiRawMult_spec h1; omega
  mult_support := fun u v hne ↦ by
    change defofphiRawMult u v + defofphiRawMult v u ≠ 0 at hne
    by_cases h1 : defofphiRawMult u v ≠ 0
    · obtain ⟨_, _, hu, hv, hadj, _⟩ := defofphiRawMult_spec h1; exact ⟨hu, hv, hadj⟩
    · have h2 : defofphiRawMult v u ≠ 0 := by omega
      obtain ⟨_, _, hv, hu, hadj, _⟩ := defofphiRawMult_spec h2
      exact ⟨hu, hv, areNeighbors_comm.mp hadj⟩

private theorem defofphiSolution_x_step {u v : ℕ × ℕ}
    (h : 0 < defofphiSolution.mult s(u, v)) : max u.1 v.1 ≤ min u.1 v.1 + 1 := by
  change 0 < defofphiRawMult u v + defofphiRawMult v u at h
  by_cases h1 : defofphiRawMult u v = 0
  · have h2 : defofphiRawMult v u ≠ 0 := by omega
    obtain ⟨_, _, _, _, _, hstep⟩ := defofphiRawMult_spec h2
    simpa only [min_comm, max_comm] using hstep
  · exact (defofphiRawMult_spec h1).2.2.2.2.2

private theorem defofphiSolution_reachable_of_pos {u v : ℕ × ℕ}
    (hm : 0 < defofphiSolution.mult s(u, v)) : defofphiSolution.toGraph.Reachable u v := by
  obtain ⟨hu, hv, hnbr⟩ := defofphiSolution.mult_support u v (Nat.ne_of_gt hm)
  have hne : u ≠ v := fun h ↦ by subst h; exact areNeighbors_irrefl defofphiNodes u hnbr
  exact (show defofphiSolution.toGraph.IsLink (s(u, v), 0) u v from
    ⟨hu, hv, hne, rfl, hm⟩).reachable

private theorem solves_of_solves_applyBuilder {S Γ : NumberedGrid} {p : ℕ × ℕ}
    {ω : Multiset Dir} (hS : S.Solves (applyBuilder Γ p ω)) : S.Solves Γ := by
  by_cases hv : BuilderValid Γ p ω
  · rcases (NumberedGrid.solves_iff S (applyBuilder Γ p ω)).mp hS with
      ⟨hSk, hSn, hmult, hSm, hdeg, hnc, hconn⟩
    rw [applyBuilder_k] at hSk
    rw [applyBuilder_nodes] at hSn
    refine (NumberedGrid.solves_iff S Γ).mpr ⟨hSk, hSn, fun e ↦ ?_, fun q hq ↦ ?_,
      fun q hq ↦ ?_, hnc, hconn⟩
    · exact Nat.le_trans (Nat.le_add_right _ _) (by simpa [applyBuilder_mult hv] using hmult e)
    · exact hSm q (by simpa [applyBuilder_nodes] using hq)
    · have hq' : q ∈ (applyBuilder Γ p ω).nodes := by simpa [applyBuilder_nodes] using hq
      have hdeg_q := hdeg q hq'
      rwa [incidenceCount_add_magn_applyBuilder hv q] at hdeg_q
  · simpa [hv] using hS

/-- Non-vacuity witness: `defofphiSolution` solves the updated 2-grid `defofphiGrid'`. -/
theorem defofphiSolution_solves_defofphiGrid' : defofphiSolution.Solves defofphiGrid' := by
  have hv : BuilderValid defofphiGrid (0, 0) (Multiset.ofList [.top, .right]) := by decide
  rw [NumberedGrid.solves_iff]
  refine ⟨by rw [defofphiGrid', applyBuilder_k]; rfl, defofphiGrid'_nodes.symm, ?_,
    fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · refine Sym2.ind fun u v ↦ ?_
    rw [defofphiGrid', applyBuilder_mult hv]
    change 0 + edgeDelta defofphiNodes (0, 0) (Multiset.ofList [.top, .right]) s(u, v) ≤
      defofphiSolution.mult s(u, v)
    rw [zero_add]
    by_cases h0 : edgeDelta defofphiNodes (0, 0) (Multiset.ofList [.top, .right]) s(u, v) = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨d, q, hnbr, heq, hpos⟩ := exists_neighbor?_of_edgeDelta_ne_zero h0
      rw [heq, edgeDelta_mk_left, dirCountTo_of_neighbor? hnbr]
      cases d
      · have hq : q = (0, 1) := Option.some.inj (hnbr.symm.trans (by decide))
        subst hq; decide
      · have hq : q = (1, 0) := Option.some.inj (hnbr.symm.trans (by decide))
        subst hq; decide
      · simp at hpos
      · simp at hpos
  · intro p hp
    rw [defofphiGrid'_nodes] at hp
    have hinv := incidenceCount_add_magn_applyBuilder hv p
    change defofphiGrid'.toGraph.incidenceCount p + defofphiGrid'.magn p =
      defofphiGrid.toGraph.incidenceCount p + defofphiGrid.magn p at hinv
    rw [hinv, defofphiSolution.incidenceCount_toGraph_eq_sum_neighbors p,
      defofphiGrid.incidenceCount_toGraph_eq_sum_neighbors p]
    have hzero : ∑ q ∈ neighborFinset defofphiGrid.nodes p, defofphiGrid.mult s(p, q) = 0 := by
      simp [defofphiGrid]
    rw [hzero, zero_add]
    change ∑ q ∈ neighborFinset defofphiNodes p, defofphiSolution.mult s(p, q) = defofphiMagn p
    clear hinv hzero; revert p hp; decide
  · rw [NumberedGrid.isNonCrossing_def]
    intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
    rcases hcross with ⟨_, _, hlo, hhi, _, _⟩ | ⟨_, _, hlo, hhi, _, _⟩
    · have := defofphiSolution_x_step hm₁; omega
    · have := defofphiSolution_x_step hm₂; omega
  · rw [Graph.connected_iff_forall_reachable]
    have h20 : (2, 0) ∈ V(defofphiSolution.toGraph) := by
      simp [defofphiSolution, defofphiNodes]
    have r20 := Graph.Reachable.refl h20
    have r10 := r20.trans (defofphiSolution_reachable_of_pos (v := (1, 0)) (by decide))
    have r00 := r10.trans (defofphiSolution_reachable_of_pos (v := (0, 0)) (by decide))
    have r01 := r00.trans (defofphiSolution_reachable_of_pos (v := (0, 1)) (by decide))
    have r11 := r01.trans (defofphiSolution_reachable_of_pos (v := (1, 1)) (by decide))
    have r21 := r11.trans (defofphiSolution_reachable_of_pos (v := (2, 1)) (by decide))
    have r22 := r21.trans (defofphiSolution_reachable_of_pos (v := (2, 2)) (by decide))
    have r32 := r22.trans (defofphiSolution_reachable_of_pos (v := (3, 2)) (by decide))
    have r31 := r32.trans (defofphiSolution_reachable_of_pos (v := (3, 1)) (by decide))
    have hreach : ∀ y ∈ defofphiSolution.nodes, defofphiSolution.toGraph.Reachable (2, 0) y := by
      intro y hy
      simp only [defofphiSolution, defofphiNodes, Finset.mem_insert,
        Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [r00, r10, r20, r01, r11, r21, r31, r22, r32]
    exact ⟨⟨(2, 0), h20⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩

/-- Non-vacuity witness: `defofphiSolution` solves the initial 2-grid `defofphiGrid`. -/
theorem defofphiSolution_solves_defofphiGrid : defofphiSolution.Solves defofphiGrid :=
  solves_of_solves_applyBuilder defofphiSolution_solves_defofphiGrid'

end Papers.arxiv_2210_02888
