module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.Incidence
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Data.ZMod.Basic

/-!
# Walk Counts, Cycle Classifications `Φ₁`–`Φ₄` and `Ψ₁`–`Ψ₄`, Substructures `SI`/`SII`, and `SP`

Defines the combinatorial structures used throughout Sections 2 and 3 of `arXiv:2207.07214` on
canonical `MixedGraph` and `SimpleGraph` carriers:

1. **Mixed walk direction counts**: `walkForwardCount`, `walkBackwardCount`, `walkDigonCount`,
   behavior under `append`, `reverse`, and `rotate`, and exact formulas for `X.walkWeight omega2`
   and the signed quasi-Laplacian walk product `walkProd (fun u v ↦ -hermitianAdjSecond X u v)`.
2. **Cycle classifications**: `PhiClass` (`Φ₁`–`Φ₄`), `PsiClass` (`Ψ₁`–`Ψ₄`), reversal and
   rotation invariance, and the exact complex-modulus tables used in Lemmas 2.3 and 2.4.
3. **Edge-induced substructures and components**: `edgeSubgraph`, `compGraph`, `compWalkMap`,
   `IsRootlessTreeComp`, `IsUnicyclicComp`, `IsSubstructureI` (`SI`), `IsSubstructureII` (`SII`),
   and unicyclic component counters `countPhiComps`, `countPsiComps`.
4. **The `SP` six-partition class**: `IsSP` and its equivalence with an explicit six-part
   vertex partition.

## Main declarations

- `walkForwardCount`, `walkBackwardCount`, `walkDigonCount`,
  `walkWeight_omega2_eq`, `walkProd_neg_hermitianAdjSecond_eq`
- `PhiClass`, `PsiClass`, `phiClassOfDiff`, `psiClassOfDiff`, `walkPhiClass`, `walkPsiClass`,
  `phiWeight`, `psiWeight`, `norm_omega2_zpow_sub_one`, `norm_star_omega2_zpow_sub_one`,
  `norm_star_omega2_zpow_sub_neg_one_pow`
- `edgeSubgraph`, `compGraph`, `compWalkMap`, `IsRootlessTreeComp`, `IsUnicyclicComp`,
  `IsSubstructureI`, `IsSubstructureII`, `countPhiComps`, `countPsiComps`
- `IsSP`, `isSP_iff_exists_six_partition`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Section 2 (lines 208, 239, 300, 347, 393, 400): substructures, `Φ₁`–`Φ₄`, `Ψ₁`–`Ψ₄`,
    `SI`, `SII`, `SP`, forward/backward walk counts.

## Formalization Notes

None for the definitions in this module.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Mixed Walk Edge-Type Counts and Walk Products -/

section WalkCounts

variable {V : Type*} (X : MixedGraph V)

/-- Number of forward arcs (`X.arc x y`) traversed along a walk `p` in `X.underlyingGraph`. -/
def walkForwardCount [DecidableRel X.arc] : ∀ {u v : V}, X.underlyingGraph.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, @Walk.cons _ _ x y _ _ q => (if X.arc x y then 1 else 0) + walkForwardCount q

/-- Number of backward arcs (`X.arc y x`) traversed along a walk `p` in `X.underlyingGraph`. -/
def walkBackwardCount [DecidableRel X.arc] : ∀ {u v : V}, X.underlyingGraph.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, @Walk.cons _ _ x y _ _ q => (if X.arc y x then 1 else 0) + walkBackwardCount q

/-- Number of undirected (digon) edges (`X.digon.Adj x y`) traversed along a walk `p`. -/
def walkDigonCount [DecidableRel X.digon.Adj] : ∀ {u v : V}, X.underlyingGraph.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, @Walk.cons _ _ x y _ _ q => (if X.digon.Adj x y then 1 else 0) + walkDigonCount q

@[simp] theorem walkForwardCount_nil [DecidableRel X.arc] (u : V) :
    walkForwardCount X (.nil : X.underlyingGraph.Walk u u) = 0 := by rfl

@[simp] theorem walkForwardCount_cons [DecidableRel X.arc] {u v w : V}
    (h : X.underlyingGraph.Adj u v) (p : X.underlyingGraph.Walk v w) :
    walkForwardCount X (.cons h p) = (if X.arc u v then 1 else 0) + walkForwardCount X p := by rfl

@[simp] theorem walkBackwardCount_nil [DecidableRel X.arc] (u : V) :
    walkBackwardCount X (.nil : X.underlyingGraph.Walk u u) = 0 := by rfl

@[simp] theorem walkBackwardCount_cons [DecidableRel X.arc] {u v w : V}
    (h : X.underlyingGraph.Adj u v) (p : X.underlyingGraph.Walk v w) :
    walkBackwardCount X (.cons h p) = (if X.arc v u then 1 else 0) + walkBackwardCount X p := by
  rfl

@[simp] theorem walkDigonCount_nil [DecidableRel X.digon.Adj] (u : V) :
    walkDigonCount X (.nil : X.underlyingGraph.Walk u u) = 0 := by rfl

@[simp] theorem walkDigonCount_cons [DecidableRel X.digon.Adj] {u v w : V}
    (h : X.underlyingGraph.Adj u v) (p : X.underlyingGraph.Walk v w) :
    walkDigonCount X (.cons h p) = (if X.digon.Adj u v then 1 else 0) + walkDigonCount X p := by
  rfl

@[simp] theorem walkForwardCount_copy [DecidableRel X.arc] {u v u' v' : V}
    (p : X.underlyingGraph.Walk u v) (hu : u = u') (hv : v = v') :
    walkForwardCount X (p.copy hu hv) = walkForwardCount X p := by subst hu hv; rfl

@[simp] theorem walkBackwardCount_copy [DecidableRel X.arc] {u v u' v' : V}
    (p : X.underlyingGraph.Walk u v) (hu : u = u') (hv : v = v') :
    walkBackwardCount X (p.copy hu hv) = walkBackwardCount X p := by subst hu hv; rfl

@[simp] theorem walkDigonCount_copy [DecidableRel X.digon.Adj] {u v u' v' : V}
    (p : X.underlyingGraph.Walk u v) (hu : u = u') (hv : v = v') :
    walkDigonCount X (p.copy hu hv) = walkDigonCount X p := by subst hu hv; rfl

@[simp] theorem walkForwardCount_append [DecidableRel X.arc] {u v w : V}
    (p : X.underlyingGraph.Walk u v) (q : X.underlyingGraph.Walk v w) :
    walkForwardCount X (p.append q) = walkForwardCount X p + walkForwardCount X q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]

@[simp] theorem walkBackwardCount_append [DecidableRel X.arc] {u v w : V}
    (p : X.underlyingGraph.Walk u v) (q : X.underlyingGraph.Walk v w) :
    walkBackwardCount X (p.append q) = walkBackwardCount X p + walkBackwardCount X q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]

@[simp] theorem walkDigonCount_append [DecidableRel X.digon.Adj] {u v w : V}
    (p : X.underlyingGraph.Walk u v) (q : X.underlyingGraph.Walk v w) :
    walkDigonCount X (p.append q) = walkDigonCount X p + walkDigonCount X q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]

@[simp] theorem walkForwardCount_reverse [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u v) :
    walkForwardCount X p.reverse = walkBackwardCount X p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [Walk.reverse_cons, ih, Nat.add_comm]

@[simp] theorem walkBackwardCount_reverse [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u v) :
    walkBackwardCount X p.reverse = walkForwardCount X p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [Walk.reverse_cons, ih, Nat.add_comm]

@[simp] theorem walkDigonCount_reverse [DecidableRel X.digon.Adj] {u v : V}
    (p : X.underlyingGraph.Walk u v) :
    walkDigonCount X p.reverse = walkDigonCount X p := by
  induction p with
  | nil => simp
  | @cons a b _ _ _ ih =>
    simp [Walk.reverse_cons, ih, X.digon.adj_comm a b, Nat.add_comm]

@[simp] theorem walkForwardCount_rotate [DecidableEq V] [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u u) (hv : v ∈ p.support) :
    walkForwardCount X (p.rotate v hv) = walkForwardCount X p := by
  have hspec := p.take_spec hv
  calc walkForwardCount X (p.rotate v hv)
      = walkForwardCount X (p.dropUntil v hv) + walkForwardCount X (p.takeUntil v hv) := by
          unfold Walk.rotate; exact walkForwardCount_append X _ _
    _ = walkForwardCount X ((p.takeUntil v hv).append (p.dropUntil v hv)) := by
          rw [walkForwardCount_append, Nat.add_comm]
    _ = walkForwardCount X p := by rw [hspec]

@[simp] theorem walkBackwardCount_rotate [DecidableEq V] [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u u) (hv : v ∈ p.support) :
    walkBackwardCount X (p.rotate v hv) = walkBackwardCount X p := by
  have hspec := p.take_spec hv
  calc walkBackwardCount X (p.rotate v hv)
      = walkBackwardCount X (p.dropUntil v hv) + walkBackwardCount X (p.takeUntil v hv) := by
          unfold Walk.rotate; exact walkBackwardCount_append X _ _
    _ = walkBackwardCount X ((p.takeUntil v hv).append (p.dropUntil v hv)) := by
          rw [walkBackwardCount_append, Nat.add_comm]
    _ = walkBackwardCount X p := by rw [hspec]

@[simp] theorem walkDigonCount_rotate [DecidableEq V] [DecidableRel X.digon.Adj] {u v : V}
    (p : X.underlyingGraph.Walk u u) (hv : v ∈ p.support) :
    walkDigonCount X (p.rotate v hv) = walkDigonCount X p := by
  have hspec := p.take_spec hv
  calc walkDigonCount X (p.rotate v hv)
      = walkDigonCount X (p.dropUntil v hv) + walkDigonCount X (p.takeUntil v hv) := by
          unfold Walk.rotate; exact walkDigonCount_append X _ _
    _ = walkDigonCount X ((p.takeUntil v hv).append (p.dropUntil v hv)) := by
          rw [walkDigonCount_append, Nat.add_comm]
    _ = walkDigonCount X p := by rw [hspec]

/-- The forward, backward, and digon edge counts along any walk sum to its length. -/
theorem walkForwardCount_add_walkBackwardCount_add_walkDigonCount
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V} (p : X.underlyingGraph.Walk u v) :
    walkForwardCount X p + walkBackwardCount X p + walkDigonCount X p = p.length := by
  induction p with
  | nil => simp
  | @cons x y _ hadj q ih =>
    simp only [walkForwardCount_cons, walkBackwardCount_cons, walkDigonCount_cons,
      Walk.length_cons]
    rcases hadj with hdig | harc | harc'
    · simp only [hdig, X.disjoint_digon_arc hdig, X.disjoint_digon_arc_symm hdig, ↓reduceIte]
      omega
    · have hnd : ¬ X.digon.Adj x y := fun hd ↦ X.disjoint_digon_arc hd harc
      simp only [harc, X.arc_asymm harc, hnd, ↓reduceIte]
      omega
    · have hnd : ¬ X.digon.Adj x y := fun hd ↦ X.disjoint_digon_arc_symm hd harc'
      simp only [harc', X.arc_asymm harc', hnd, ↓reduceIte]
      omega

/-- Adjacent entries of `hermitianAdjSecond X` are reciprocal: `N(u, v) * N(v, u) = 1`. -/
theorem hermitianAdjSecond_mul_swap [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (h : X.underlyingGraph.Adj u v) :
    hermitianAdjSecond X u v * hermitianAdjSecond X v u = 1 := by
  rcases h with hdig | harc | harc'
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_digon omega2 hdig,
      X.hermitianAdjMatrix_of_digon omega2 hdig.symm, mul_one]
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc omega2 harc,
      X.hermitianAdjMatrix_of_arc_symm omega2 harc, omega2_mul_star]
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc_symm omega2 harc',
      X.hermitianAdjMatrix_of_arc omega2 harc', star_mul_omega2]

/-- Adjacent entries of `-hermitianAdjSecond X` are reciprocal. -/
theorem neg_hermitianAdjSecond_mul_swap [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (h : X.underlyingGraph.Adj u v) :
    (-hermitianAdjSecond X u v) * (-hermitianAdjSecond X v u) = 1 := by
  rw [neg_mul_neg, hermitianAdjSecond_mul_swap X h]

/-- The `omega2`-walk weight `X.walkWeight omega2 p` equals `omega2 ^ (a - b)`. -/
theorem walkWeight_omega2_eq [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u v) :
    X.walkWeight omega2 p =
      omega2 ^ ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) := by
  induction p with
  | nil => simp [MixedGraph.walkWeight_nil]
  | @cons x y _ hadj q ih =>
    rw [MixedGraph.walkWeight_cons, ih]
    simp only [walkForwardCount_cons, walkBackwardCount_cons]
    rcases hadj with hdig | harc | harc'
    · rw [X.hermitianAdjMatrix_of_digon omega2 hdig]
      simp [X.disjoint_digon_arc hdig, X.disjoint_digon_arc_symm hdig]
    · rw [X.hermitianAdjMatrix_of_arc omega2 harc]
      simp only [harc, X.arc_asymm harc, ↓reduceIte, Nat.cast_add, Nat.cast_one, zero_add]
      have hexp : (1 : ℤ) + (walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ) =
          1 + ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by ring
      rw [hexp, zpow_add₀ omega2_ne_zero, zpow_one]
    · rw [X.hermitianAdjMatrix_of_arc_symm omega2 harc']
      simp only [harc', X.arc_asymm harc', ↓reduceIte, Nat.cast_add, Nat.cast_one, zero_add]
      have hexp : (walkForwardCount X q : ℤ) - (1 + (walkBackwardCount X q : ℤ)) =
          (-1 : ℤ) + ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by ring
      rw [hexp, zpow_add₀ omega2_ne_zero, zpow_neg_one, inv_omega2]

/-- The signed quasi-Laplacian walk product along `p` equals `(-1) ^ c * (-omega2) ^ (a - b)`. -/
theorem walkProd_neg_hermitianAdjSecond_eq [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (p : X.underlyingGraph.Walk u v) :
    X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) p =
      (-1 : ℂ) ^ walkDigonCount X p *
        (-omega2) ^ ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) := by
  have hne : -omega2 ≠ 0 := neg_ne_zero.mpr omega2_ne_zero
  induction p with
  | nil => simp
  | @cons x y _ hadj q ih =>
    rw [SimpleGraph.walkProd_cons, ih]
    simp only [walkForwardCount_cons, walkBackwardCount_cons, walkDigonCount_cons]
    rcases hadj with hdig | harc | harc'
    · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_digon omega2 hdig]
      simp only [hdig, X.disjoint_digon_arc hdig, X.disjoint_digon_arc_symm hdig, ↓reduceIte,
        zero_add, pow_add, pow_one]
      ring
    · have hnd : ¬ X.digon.Adj x y := fun hd ↦ X.disjoint_digon_arc hd harc
      rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc omega2 harc]
      simp only [harc, X.arc_asymm harc, hnd, ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one]
      have hexp : (1 : ℤ) + (walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ) =
          1 + ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by ring
      rw [hexp, zpow_add₀ hne, zpow_one]
      ring
    · have hnd : ¬ X.digon.Adj x y := fun hd ↦ X.disjoint_digon_arc_symm hd harc'
      rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc_symm omega2 harc']
      simp only [harc', X.arc_asymm harc', hnd, ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one]
      have hexp : (walkForwardCount X q : ℤ) - (1 + (walkBackwardCount X q : ℤ)) =
          (-1 : ℤ) + ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by ring
      rw [hexp, zpow_add₀ hne, zpow_neg_one, inv_neg, inv_omega2]
      ring

end WalkCounts

/-! ### 2. Cycle Classifications `Φ₁`–`Φ₄` and `Ψ₁`–`Ψ₄` and Modulus Identities -/

section CycleClasses

/-- The four Laplacian cycle classes `Φ₁`, `Φ₂`, `Φ₃`, `Φ₄` (Section 2, line 239). -/
inductive PhiClass : Type
  | phi1
  | phi2
  | phi3
  | phi4
  deriving DecidableEq, Repr

/-- The four quasi-Laplacian cycle classes `Ψ₁`, `Ψ₂`, `Ψ₃`, `Ψ₄` (Section 2, line 300). -/
inductive PsiClass : Type
  | psi1
  | psi2
  | psi3
  | psi4
  deriving DecidableEq, Repr

/-- Classify an arc-count difference `d = a - b` into `Φ₁`–`Φ₄` according to `d mod 6`. -/
def phiClassOfDiff (d : ℤ) : PhiClass :=
  match (d % 6).toNat with
  | 1 => .phi1
  | 5 => .phi1
  | 2 => .phi2
  | 4 => .phi2
  | 3 => .phi3
  | _ => .phi4

/-- Classify `(d, c) = (a - b, c)` into `Ψ₁`–`Ψ₄` according to `d mod 3` and the parity of `c`. -/
def psiClassOfDiff (d : ℤ) (c : ℕ) : PsiClass :=
  if d % 3 = 0 then
    if c % 2 = 0 then .psi4 else .psi3
  else
    if c % 2 = 0 then .psi2 else .psi1

/-- Negating the arc-count difference preserves `phiClassOfDiff`. -/
@[simp] theorem phiClassOfDiff_neg (d : ℤ) : phiClassOfDiff (-d) = phiClassOfDiff d := by
  unfold phiClassOfDiff
  have h1 : 0 ≤ d % 6 ∧ d % 6 < 6 := ⟨Int.emod_nonneg d (by norm_num),
    Int.emod_lt_of_pos d (by norm_num)⟩
  have hval : (d % 6).toNat < 6 := by omega
  have hnd : ((-d) % 6).toNat = (6 - (d % 6).toNat) % 6 := by omega
  rw [hnd]
  interval_cases (d % 6).toNat <;> rfl

/-- Negating the arc-count difference preserves `psiClassOfDiff`. -/
@[simp] theorem psiClassOfDiff_neg (d : ℤ) (c : ℕ) :
    psiClassOfDiff (-d) c = psiClassOfDiff d c := by
  unfold psiClassOfDiff
  have hiff : (-d) % 3 = 0 ↔ d % 3 = 0 := by omega
  simp [hiff]

/-- Characterization of `phiClassOfDiff d = .phi4`. -/
theorem phiClassOfDiff_eq_phi4_iff (d : ℤ) : phiClassOfDiff d = .phi4 ↔ d % 6 = 0 := by
  unfold phiClassOfDiff
  have h1 : 0 ≤ d % 6 ∧ d % 6 < 6 := ⟨Int.emod_nonneg d (by norm_num),
    Int.emod_lt_of_pos d (by norm_num)⟩
  have hval : (d % 6).toNat < 6 := by omega
  interval_cases h : (d % 6).toNat <;> simp <;> omega

/-- Characterization of `psiClassOfDiff d c = .psi4`. -/
theorem psiClassOfDiff_eq_psi4_iff (d : ℤ) (c : ℕ) :
    psiClassOfDiff d c = .psi4 ↔ d % 3 = 0 ∧ Even c := by
  unfold psiClassOfDiff
  rw [Nat.even_iff]
  by_cases h1 : d % 3 = 0 <;> by_cases h2 : c % 2 = 0 <;> simp [h1, h2]

/-- The `Φ`-class of a mixed walk `p` in `X`. -/
def walkPhiClass {V : Type*} (X : MixedGraph V) [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u v) : PhiClass :=
  phiClassOfDiff ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ))

/-- Definitional expansion of `walkPhiClass`. -/
theorem walkPhiClass_def {V : Type*} (X : MixedGraph V) [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u v) :
    walkPhiClass X p = phiClassOfDiff ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) :=
  by rfl

/-- The `Ψ`-class of a mixed walk `p` in `X`. -/
def walkPsiClass {V : Type*} (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (p : X.underlyingGraph.Walk u v) : PsiClass :=
  psiClassOfDiff ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ)) (walkDigonCount X p)

/-- Definitional expansion of `walkPsiClass`. -/
theorem walkPsiClass_def {V : Type*} (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {u v : V} (p : X.underlyingGraph.Walk u v) :
    walkPsiClass X p =
      psiClassOfDiff ((walkForwardCount X p : ℤ) - (walkBackwardCount X p : ℤ))
        (walkDigonCount X p) := by rfl

@[simp] theorem walkPhiClass_reverse {V : Type*} (X : MixedGraph V) [DecidableRel X.arc]
    {u v : V} (p : X.underlyingGraph.Walk u v) :
    walkPhiClass X p.reverse = walkPhiClass X p := by
  unfold walkPhiClass
  rw [walkForwardCount_reverse, walkBackwardCount_reverse, ← neg_sub, phiClassOfDiff_neg]

@[simp] theorem walkPsiClass_reverse {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V} (p : X.underlyingGraph.Walk u v) :
    walkPsiClass X p.reverse = walkPsiClass X p := by
  unfold walkPsiClass
  rw [walkForwardCount_reverse, walkBackwardCount_reverse, walkDigonCount_reverse, ← neg_sub,
    psiClassOfDiff_neg]

@[simp] theorem walkPhiClass_rotate {V : Type*} [DecidableEq V] (X : MixedGraph V)
    [DecidableRel X.arc] {u v : V} (p : X.underlyingGraph.Walk u u) (hv : v ∈ p.support) :
    walkPhiClass X (p.rotate v hv) = walkPhiClass X p := by
  unfold walkPhiClass
  rw [walkForwardCount_rotate, walkBackwardCount_rotate]

@[simp] theorem walkPsiClass_rotate {V : Type*} [DecidableEq V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V}
    (p : X.underlyingGraph.Walk u u) (hv : v ∈ p.support) :
    walkPsiClass X (p.rotate v hv) = walkPsiClass X p := by
  unfold walkPsiClass
  rw [walkForwardCount_rotate, walkBackwardCount_rotate, walkDigonCount_rotate]

/-- `walkPhiClass X p = .phi4` iff `X.walkWeight omega2 p = 1`. -/
theorem walkPhiClass_eq_phi4_iff_walkWeight {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V} (p : X.underlyingGraph.Walk u v) :
    walkPhiClass X p = .phi4 ↔ X.walkWeight omega2 p = 1 := by
  rw [walkPhiClass, phiClassOfDiff_eq_phi4_iff, walkWeight_omega2_eq, omega2_zpow_eq_one_iff]

/-- `walkPsiClass X p = .psi4` iff the signed quasi-Laplacian walk product along `p` equals `1`. -/
theorem walkPsiClass_eq_psi4_iff_walkProd {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V} (p : X.underlyingGraph.Walk u v) :
    walkPsiClass X p = .psi4 ↔
      X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) p = 1 := by
  rw [walkPsiClass, psiClassOfDiff_eq_psi4_iff, walkProd_neg_hermitianAdjSecond_eq,
    neg_one_pow_mul_neg_omega2_zpow_eq_one_iff]

/-- Cycle determinant modulus table for `S(M_C)` (Lemma 2.3): `1, √3, 2, 0`. -/
noncomputable def phiWeight : PhiClass → ℝ
  | .phi1 => 1
  | .phi2 => Real.sqrt 3
  | .phi3 => 2
  | .phi4 => 0

@[simp] theorem phiWeight_phi1 : phiWeight .phi1 = 1 := by rfl
@[simp] theorem phiWeight_phi2 : phiWeight .phi2 = Real.sqrt 3 := by rfl
@[simp] theorem phiWeight_phi3 : phiWeight .phi3 = 2 := by rfl
@[simp] theorem phiWeight_phi4 : phiWeight .phi4 = 0 := by rfl

/-- Cycle determinant modulus table for `T(M_C)` (Lemma 2.4): `1, √3, 2, 0`. -/
noncomputable def psiWeight : PsiClass → ℝ
  | .psi1 => 1
  | .psi2 => Real.sqrt 3
  | .psi3 => 2
  | .psi4 => 0

@[simp] theorem psiWeight_psi1 : psiWeight .psi1 = 1 := by rfl
@[simp] theorem psiWeight_psi2 : psiWeight .psi2 = Real.sqrt 3 := by rfl
@[simp] theorem psiWeight_psi3 : psiWeight .psi3 = 2 := by rfl
@[simp] theorem psiWeight_psi4 : psiWeight .psi4 = 0 := by rfl

private lemma norm_eq_of_re_im {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : z.re ^ 2 + z.im ^ 2 = r ^ 2) : ‖z‖ = r := by
  have h1 : ‖z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; linarith
  nlinarith [norm_nonneg z]

/-- Exact modulus `‖omega2 ^ d - 1‖ = phiWeight (phiClassOfDiff d)` (Lemma 2.3 calculation). -/
theorem norm_omega2_zpow_sub_one (d : ℤ) :
    ‖omega2 ^ d - 1‖ = phiWeight (phiClassOfDiff d) := by
  rw [omega2_zpow_eq_mod_six, phiClassOfDiff]
  have h1 : 0 ≤ d % 6 ∧ d % 6 < 6 := ⟨Int.emod_nonneg d (by norm_num),
    Int.emod_lt_of_pos d (by norm_num)⟩
  have hlt : (d % 6).toNat < 6 := by omega
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  interval_cases h : (d % 6).toNat
  · simp [phiWeight]
  · simp only [pow_one, phiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp only [Complex.sub_re, Complex.sub_im, omega2_re, omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [omega2_sq]; simp only [phiWeight]
    refine norm_eq_of_re_im (Real.sqrt_nonneg 3) ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      star_omega2_re, star_omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [omega2_pow_three]; simp only [phiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp; norm_num
  · rw [omega2_pow_four]; simp only [phiWeight]
    refine norm_eq_of_re_im (Real.sqrt_nonneg 3) ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      omega2_re, omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [omega2_pow_five]; simp only [phiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp only [Complex.sub_re, Complex.sub_im, star_omega2_re, star_omega2_im,
      Complex.one_re, Complex.one_im]
    nlinarith

/-- Exact modulus `‖(star omega2) ^ (b - a) - 1‖ = phiWeight (phiClassOfDiff (a - b))`. -/
theorem norm_star_omega2_zpow_sub_one (a b : ℕ) :
    ‖(star omega2) ^ ((b : ℤ) - (a : ℤ)) - 1‖ =
      phiWeight (phiClassOfDiff ((a : ℤ) - (b : ℤ))) := by
  rw [star_omega2_zpow, neg_sub]
  exact norm_omega2_zpow_sub_one ((a : ℤ) - (b : ℤ))

/-- Exact modulus `‖(star omega2) ^ (b - a) - (-1) ^ (a + b + c)‖` for Lemma 2.4. -/
theorem norm_star_omega2_zpow_sub_neg_one_pow (a b c : ℕ) :
    ‖(star omega2) ^ ((b : ℤ) - (a : ℤ)) - (-1 : ℂ) ^ (a + b + c)‖ =
      psiWeight (psiClassOfDiff ((a : ℤ) - (b : ℤ)) c) := by
  rw [star_omega2_zpow, neg_sub, omega2_zpow_eq_mod_six]
  set d : ℤ := (a : ℤ) - (b : ℤ)
  have h1 : 0 ≤ d % 6 ∧ d % 6 < 6 := ⟨Int.emod_nonneg d (by norm_num),
    Int.emod_lt_of_pos d (by norm_num)⟩
  have hlt : (d % 6).toNat < 6 := by omega
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcpar : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
  have hpow_even : ∀ n : ℕ, n % 2 = 0 → (-1 : ℂ) ^ n = 1 := fun n hn ↦
    (Nat.even_iff.mpr hn).neg_one_pow
  have hpow_odd : ∀ n : ℕ, n % 2 = 1 → (-1 : ℂ) ^ n = -1 := fun n hn ↦
    (Nat.odd_iff.mpr hn).neg_one_pow
  have hab_par : (a + b) % 2 = (d % 6).toNat % 2 := by omega
  interval_cases h : (d % 6).toNat <;> rcases hcpar with hc | hc
  · have hmod3 : d % 3 = 0 := by omega
    have hpar : (a + b + c) % 2 = 0 := by omega
    simp [psiClassOfDiff, hmod3, hc, psiWeight, hpow_even _ hpar]
  · have hmod3 : d % 3 = 0 := by omega
    have hpar : (a + b + c) % 2 = 1 := by omega
    simp only [pow_zero, hpow_odd _ hpar, sub_neg_eq_add, psiClassOfDiff, hmod3, hc,
      ↓reduceIte, one_ne_zero, psiWeight]
    norm_num
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 1 := by omega
    simp only [pow_one, hpow_odd _ hpar, sub_neg_eq_add, psiClassOfDiff, hmod3, hc,
      ↓reduceIte, psiWeight]
    refine norm_eq_of_re_im (Real.sqrt_nonneg 3) ?_
    simp only [Complex.add_re, Complex.add_im, omega2_re, omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 0 := by omega
    simp only [pow_one, hpow_even _ hpar, psiClassOfDiff, hmod3, hc, ↓reduceIte,
      one_ne_zero, psiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp only [Complex.sub_re, Complex.sub_im, omega2_re, omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 0 := by omega
    rw [omega2_sq]
    simp only [hpow_even _ hpar, psiClassOfDiff, hmod3, hc, ↓reduceIte, psiWeight]
    refine norm_eq_of_re_im (Real.sqrt_nonneg 3) ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      star_omega2_re, star_omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 1 := by omega
    rw [omega2_sq]
    simp only [hpow_odd _ hpar, sub_neg_eq_add, psiClassOfDiff, hmod3, hc, ↓reduceIte,
      one_ne_zero, psiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      star_omega2_re, star_omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · have hmod3 : d % 3 = 0 := by omega
    have hpar : (a + b + c) % 2 = 1 := by omega
    rw [omega2_pow_three]
    simp [psiClassOfDiff, hmod3, hc, psiWeight, hpow_odd _ hpar]
  · have hmod3 : d % 3 = 0 := by omega
    have hpar : (a + b + c) % 2 = 0 := by omega
    rw [omega2_pow_three]
    simp only [hpow_even _ hpar, psiClassOfDiff, hmod3, hc, ↓reduceIte, one_ne_zero, psiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp; norm_num
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 0 := by omega
    rw [omega2_pow_four]
    simp only [hpow_even _ hpar, psiClassOfDiff, hmod3, hc, ↓reduceIte, psiWeight]
    refine norm_eq_of_re_im (Real.sqrt_nonneg 3) ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      omega2_re, omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 1 := by omega
    rw [omega2_pow_four]
    simp only [hpow_odd _ hpar, sub_neg_eq_add, psiClassOfDiff, hmod3, hc, ↓reduceIte,
      one_ne_zero, psiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      omega2_re, omega2_im, Complex.one_re, Complex.one_im]
    nlinarith
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 1 := by omega
    rw [omega2_pow_five]
    simp only [hpow_odd _ hpar, sub_neg_eq_add, psiClassOfDiff, hmod3, hc, ↓reduceIte, psiWeight]
    refine norm_eq_of_re_im (Real.sqrt_nonneg 3) ?_
    simp only [Complex.add_re, Complex.add_im, star_omega2_re, star_omega2_im,
      Complex.one_re, Complex.one_im]
    nlinarith
  · have hmod3 : d % 3 ≠ 0 := by omega
    have hpar : (a + b + c) % 2 = 0 := by omega
    rw [omega2_pow_five]
    simp only [hpow_even _ hpar, psiClassOfDiff, hmod3, hc, ↓reduceIte, one_ne_zero, psiWeight]
    refine norm_eq_of_re_im (by norm_num) ?_
    simp only [Complex.sub_re, Complex.sub_im, star_omega2_re, star_omega2_im,
      Complex.one_re, Complex.one_im]
    nlinarith

end CycleClasses

/-! ### 3. Edge-Induced Substructures, Components, `SI`, and `SII` -/

section Substructures

variable {V : Type*}

/-- Spanning subgraph of `X.underlyingGraph` containing exactly the edges in `E₁`. -/
def edgeSubgraph (X : MixedGraph V) (E₁ : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := X.underlyingGraph.Adj u v ∧ s(u, v) ∈ E₁
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun v h ↦ X.underlyingGraph.loopless.irrefl v h.1⟩

/-- Adjacency characterization of `edgeSubgraph`. -/
@[simp] theorem edgeSubgraph_adj (X : MixedGraph V) (E₁ : Finset (Sym2 V)) (u v : V) :
    (edgeSubgraph X E₁).Adj u v ↔ X.underlyingGraph.Adj u v ∧ s(u, v) ∈ E₁ := by rfl

/-- `edgeSubgraph X E₁` is a subgraph of `X.underlyingGraph`. -/
theorem edgeSubgraph_le (X : MixedGraph V) (E₁ : Finset (Sym2 V)) :
    edgeSubgraph X E₁ ≤ X.underlyingGraph :=
  fun _ _ h ↦ h.1

/-- The edge finset of `edgeSubgraph X E₁` equals `E₁` whenever
`E₁ ⊆ X.underlyingGraph.edgeFinset`. -/
theorem edgeFinset_edgeSubgraph [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {E₁ : Finset (Sym2 V)}
    (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset) [DecidableRel (edgeSubgraph X E₁).Adj] :
    (edgeSubgraph X E₁).edgeFinset = E₁ := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v =>
    change (X.underlyingGraph.Adj u v ∧ s(u, v) ∈ E₁) ↔ s(u, v) ∈ E₁
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨SimpleGraph.mem_edgeFinset.mp (hE₁ h), h⟩⟩

/-- Induced simple graph on a connected component `c` of `edgeSubgraph X E₁`. -/
def compGraph (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : SimpleGraph c.supp :=
  (edgeSubgraph X E₁).induce c.supp

/-- Adjacency characterization of `compGraph`. -/
@[simp] theorem compGraph_adj (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) (u v : c.supp) :
    (compGraph X E₁ c).Adj u v ↔ (edgeSubgraph X E₁).Adj u.1 v.1 := by rfl

/-- Graph homomorphism embedding `compGraph X E₁ c` into `X.underlyingGraph`. -/
@[expose] def compHom (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    compGraph X E₁ c →g X.underlyingGraph where
  toFun := Subtype.val
  map_rel' h := ((edgeSubgraph_adj X E₁ _ _).mp ((compGraph_adj X E₁ c _ _).mp h)).1

/-- Evaluation of `compHom` on a vertex. -/
@[simp] theorem compHom_apply (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) (v : c.supp) :
    compHom X E₁ c v = v.1 := by rfl

/-- `compHom` is injective on vertices. -/
theorem compHom_injective (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    Function.Injective (compHom X E₁ c) :=
  Subtype.val_injective

/-- Lift a walk in `compGraph X E₁ c` into `X.underlyingGraph`. -/
def compWalkMap (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) {u v : c.supp}
    (p : (compGraph X E₁ c).Walk u v) : X.underlyingGraph.Walk u.1 v.1 :=
  p.map (compHom X E₁ c)

/-- Definitional expansion of `compWalkMap`. -/
theorem compWalkMap_def (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) {u v : c.supp}
    (p : (compGraph X E₁ c).Walk u v) :
    compWalkMap X E₁ c p = p.map (compHom X E₁ c) := by rfl

/-- Every connected component graph `compGraph X E₁ c` is connected. -/
theorem compGraph_connected (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : (compGraph X E₁ c).Connected := by
  classical
  have hne : Nonempty c.supp := by
    obtain ⟨v, hv⟩ := c.exists_rep
    exact ⟨⟨v, hv⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : (edgeSubgraph X E₁).Reachable u.1 v.1 :=
    SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
  obtain ⟨w⟩ := hreach
  have hmem : ∀ x ∈ w.support, x ∈ c.supp := fun x hx ↦ by
    have hux : (edgeSubgraph X E₁).Reachable u.1 x := (w.takeUntil x hx).reachable
    exact (SimpleGraph.ConnectedComponent.sound hux).symm.trans u.2
  exact ⟨w.induce c.supp hmem⟩

/-- Component `c` of `edgeSubgraph X E₁` is a rootless tree relative to `V₁` (including an unused
isolated vertex outside `V₁`, which contributes an empty `0 × 0` block): its induced graph is a
tree and it has a unique vertex outside `V₁`. -/
def IsRootlessTreeComp (X : MixedGraph V) (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : Prop :=
  (compGraph X E₁ c).IsTree ∧ ∃! r : c.supp, r.1 ∉ V₁

/-- Characterization of `IsRootlessTreeComp`. -/
theorem isRootlessTreeComp_iff (X : MixedGraph V) (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    IsRootlessTreeComp X V₁ E₁ c ↔ (compGraph X E₁ c).IsTree ∧ ∃! r : c.supp, r.1 ∉ V₁ := by rfl

/-- Component `c` of `edgeSubgraph X E₁` is a unicyclic subgraph contained in `V₁`. -/
def IsUnicyclicComp [Fintype V] (X : MixedGraph V) (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : Prop := by
  classical
  exact (compGraph X E₁ c).IsUnicyclic ∧ ∀ v : c.supp, v.1 ∈ V₁

/-- Characterization of `IsUnicyclicComp` for any `Fintype` and `DecidableRel` instances on
`c.supp`. -/
theorem isUnicyclicComp_iff [Fintype V] (X : MixedGraph V) (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent)
    [Fintype c.supp] [DecidableRel (compGraph X E₁ c).Adj] :
    IsUnicyclicComp X V₁ E₁ c ↔ (compGraph X E₁ c).IsUnicyclic ∧ ∀ v : c.supp, v.1 ∈ V₁ := by
  unfold IsUnicyclicComp
  constructor <;> rintro ⟨⟨hconn, hcard⟩, hv⟩ <;> refine ⟨⟨hconn, ?_⟩, hv⟩
  · convert hcard
  · convert hcard

/-- Substructure I (`SI`, Section 2, line 347): `E₁ ⊆ E(X)` and every component of
`edgeSubgraph X E₁` is either a rootless tree relative to `V₁` (or unused isolated vertex outside
`V₁`) or a unicyclic component inside `V₁` whose cycles avoid `Φ₄`. -/
def IsSubstructureI [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) : Prop :=
  E₁ ⊆ X.underlyingGraph.edgeFinset ∧
  ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
    IsRootlessTreeComp X V₁ E₁ c ∨
    (IsUnicyclicComp X V₁ E₁ c ∧
      ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
        walkPhiClass X (compWalkMap X E₁ c p) ≠ .phi4)

/-- Characterization of `IsSubstructureI`. -/
theorem isSubstructureI_iff [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) :
    IsSubstructureI X V₁ E₁ ↔
      E₁ ⊆ X.underlyingGraph.edgeFinset ∧
      ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        IsRootlessTreeComp X V₁ E₁ c ∨
        (IsUnicyclicComp X V₁ E₁ c ∧
          ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
            walkPhiClass X (compWalkMap X E₁ c p) ≠ .phi4) := by rfl

/-- Substructure II (`SII`, Section 2, line 347): `E₁ ⊆ E(X)` and every component of
`edgeSubgraph X E₁` is either a rootless tree relative to `V₁` (or unused isolated vertex outside
`V₁`) or a unicyclic component inside `V₁` whose cycles avoid `Ψ₄`. -/
def IsSubstructureII [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) : Prop :=
  E₁ ⊆ X.underlyingGraph.edgeFinset ∧
  ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
    IsRootlessTreeComp X V₁ E₁ c ∨
    (IsUnicyclicComp X V₁ E₁ c ∧
      ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
        walkPsiClass X (compWalkMap X E₁ c p) ≠ .psi4)

/-- Characterization of `IsSubstructureII`. -/
theorem isSubstructureII_iff [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) :
    IsSubstructureII X V₁ E₁ ↔
      E₁ ⊆ X.underlyingGraph.edgeFinset ∧
      ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        IsRootlessTreeComp X V₁ E₁ c ∨
        (IsUnicyclicComp X V₁ E₁ c ∧
          ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
            walkPsiClass X (compWalkMap X E₁ c p) ≠ .psi4) := by rfl

/-- Number of unicyclic components inside `V₁` of `edgeSubgraph X E₁` containing a cycle of class
`k : PhiClass` (giving `γ₁` for `k = .phi2` and `γ₂` for `k = .phi3`). -/
noncomputable def countPhiComps [Fintype V] (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (k : PhiClass) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : (edgeSubgraph X E₁).ConnectedComponent ↦
    IsUnicyclicComp X V₁ E₁ c ∧
    ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
      p.IsCycle ∧ walkPhiClass X (compWalkMap X E₁ c p) = k).card

/-- Number of unicyclic components inside `V₁` of `edgeSubgraph X E₁` containing a cycle of class
`k : PsiClass` (giving `τ₁` for `k = .psi2` and `τ₂` for `k = .psi3`). -/
noncomputable def countPsiComps [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (k : PsiClass) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : (edgeSubgraph X E₁).ConnectedComponent ↦
    IsUnicyclicComp X V₁ E₁ c ∧
    ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
      p.IsCycle ∧ walkPsiClass X (compWalkMap X E₁ c p) = k).card

/-- Card characterization of `countPhiComps` with respect to any equivalent decidable predicate. -/
theorem countPhiComps_eq_card [Fintype V] (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (k : PhiClass)
    (P : (edgeSubgraph X E₁).ConnectedComponent → Prop) [DecidablePred P]
    (hP : ∀ c, P c ↔ IsUnicyclicComp X V₁ E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPhiClass X (compWalkMap X E₁ c p) = k) :
    countPhiComps X V₁ E₁ k = (Finset.univ.filter P).card := by
  classical
  unfold countPhiComps
  congr 1
  ext c
  simp [hP c]

/-- Card characterization of `countPsiComps` with respect to any equivalent decidable predicate. -/
theorem countPsiComps_eq_card [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (k : PsiClass)
    (P : (edgeSubgraph X E₁).ConnectedComponent → Prop) [DecidablePred P]
    (hP : ∀ c, P c ↔ IsUnicyclicComp X V₁ E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPsiClass X (compWalkMap X E₁ c p) = k) :
    countPsiComps X V₁ E₁ k = (Finset.univ.filter P).card := by
  classical
  unfold countPsiComps
  congr 1
  ext c
  simp [hP c]

end Substructures

/-! ### 4. The `SP` Six-Partition Property -/

section SPClass

variable {V : Type*}

/-- A mixed graph `X` has property `SP` (Section 2, line 393) if its vertex set admits a
6-coloring `f : V → ZMod 6` such that all undirected edges lie inside a single color class
(`f u = f v`) and all directed arcs go from class `i` to class `i + 1` (`f v = f u + 1`). -/
def IsSP (X : MixedGraph V) : Prop :=
  ∃ f : V → ZMod 6,
    (∀ ⦃u v : V⦄, X.digon.Adj u v → f u = f v) ∧
    (∀ ⦃u v : V⦄, X.arc u v → f v = f u + 1)

/-- Definitional characterization of `IsSP`. -/
theorem isSP_iff (X : MixedGraph V) :
    IsSP X ↔
      ∃ f : V → ZMod 6,
        (∀ ⦃u v : V⦄, X.digon.Adj u v → f u = f v) ∧
        (∀ ⦃u v : V⦄, X.arc u v → f v = f u + 1) := by rfl

/-- Equivalence of `IsSP X` with an explicit six-subset partition `P : ZMod 6 → Set V`
(Section 2, line 393). -/
theorem isSP_iff_exists_six_partition (X : MixedGraph V) :
    IsSP X ↔
      ∃ P : ZMod 6 → Set V,
        (∀ v : V, ∃! i : ZMod 6, v ∈ P i) ∧
        (∀ ⦃u v : V⦄, X.digon.Adj u v → ∃ i : ZMod 6, u ∈ P i ∧ v ∈ P i) ∧
        (∀ ⦃u v : V⦄, X.arc u v → ∃ i : ZMod 6, u ∈ P i ∧ v ∈ P (i + 1)) := by
  constructor
  · rintro ⟨f, hdig, harc⟩
    refine ⟨fun i ↦ {v | f v = i}, fun v ↦ ⟨f v, rfl, fun _ hj ↦ hj.symm⟩,
      fun u v h ↦ ⟨f u, rfl, (hdig h).symm⟩, fun u v h ↦ ⟨f u, rfl, harc h⟩⟩
  · rintro ⟨P, hpart, hdig, harc⟩
    choose f hf huniq using hpart
    refine ⟨f, fun u v h ↦ ?_, fun u v h ↦ ?_⟩
    · obtain ⟨i, hu, hv⟩ := hdig h
      rw [← huniq u i hu, ← huniq v i hv]
    · obtain ⟨i, hu, hv⟩ := harc h
      rw [← huniq u i hu, ← huniq v (i + 1) hv]

end SPClass

end Papers.arxiv_2207_07214
