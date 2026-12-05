module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.NaturallyOrientedPaths

/-!
# Base-Case Monomial Interpolation and Bridge Symmetry for `commonSinkPathTwo`

Bridge-reversal symmetry and the base-case equality of symbolic and ordinary powers of edge ideals
for the two-vertex common-sink path family `commonSinkPathTwo m n` (`2 ≤ m`, `2 ≤ n`) when the
middle bridge vertices `z₁`, `z₂` carry weight `1` and all non-source arm vertices carry weight
at least `2`.

## Main declarations

- **Bridge-reversal symmetry**: `commonSinkPathTwoFlipEdge`, `commonSinkPathTwoFlipEdge_def`,
  `commonSinkPathTwoFlipEdge_adj`, `commonSinkPathTwoFlipEdgeIso`,
  `assocSymbolicPow_commonSinkPathTwo_swap_iff`.
- **Base-case symbolic-ordinary equality**: `assocSymbolicPow_commonSinkPathTwo_base_eq_pow`.

## Source correspondence

Formalizes the base case of Theorem 5.8 and bridge-orientation symmetry on
`commonSinkPathTwo m n` (`Notation 5.7`) from Mousumi Mandal and Dipak Kumar Pradhan, *Properties of
symbolic powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_03765

/-! ### 1. Bridge-reversal symmetry for `commonSinkPathTwo` -/

section BridgeSymmetry

/-- The digraph `commonSinkPathTwo m n` with its middle bridge arc `(z₁, z₂)` reversed to
`(z₂, z₁)`, so `y_1 → ⋯ → y_m → z_1 ← z_2 ← x_n ← ⋯ ← x_1`. -/
def commonSinkPathTwoFlipEdge (m n : ℕ) : Digraph (Fin (m + 2 + n)) where
  Adj u v := (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val)

lemma commonSinkPathTwoFlipEdge_def (m n : ℕ) :
    commonSinkPathTwoFlipEdge m n =
      ⟨fun u v ↦ (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val)⟩ :=
  Eq.refl _

@[simp, grind =] theorem commonSinkPathTwoFlipEdge_adj (m n : ℕ) (u v : Fin (m + 2 + n)) :
    (commonSinkPathTwoFlipEdge m n).Adj u v ↔
      (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val) := .rfl

/-- Reversal isomorphism identifying `commonSinkPathTwoFlipEdge m n` with
`commonSinkPathTwo n m` via `u ↦ m + 1 + n - u`. -/
def commonSinkPathTwoFlipEdgeIso (m n : ℕ) :
    (commonSinkPathTwoFlipEdge m n).Iso (commonSinkPathTwo n m) where
  toFun u := ⟨m + 1 + n - u.val, by omega⟩
  invFun v := ⟨m + 1 + n - v.val, by omega⟩
  left_inv u := Fin.ext (by dsimp; omega)
  right_inv v := Fin.ext (by dsimp; omega)
  map_rel_iff' := by
    intro u v; simp only [commonSinkPathTwoFlipEdge_adj, commonSinkPathTwo_adj]; dsimp; omega

/-- When both bridge endpoints `z₁` and `z₂` of `commonSinkPathTwo m n` carry weight `1`,
equality of symbolic and ordinary powers is invariant under reversing the path and swapping the
arm lengths `(m, n) ↔ (n, m)`. -/
theorem assocSymbolicPow_commonSinkPathTwo_swap_iff (R : Type*) [CommRing R] [IsDomain R]
    {m n : ℕ} {w : Fin (m + 2 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathTwo m n) w)
    (hwz₁ : w (zOneVertexTwo m n) = 1) (hwz₂ : w (sinkVertexTwo m n) = 1) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w) s =
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w ^ s ↔
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo n m)
          (fun u ↦ w ⟨m + 1 + n - u.val, by omega⟩)) s =
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo n m)
          (fun u ↦ w ⟨m + 1 + n - u.val, by omega⟩) ^ s := by
  have hflip := assocSymbolicPow_eq_pow_iff_of_edge_flip_trivial R
    (D₁ := commonSinkPathTwo m n) (D₂ := commonSinkPathTwoFlipEdge m n) (w := w)
    (fun u v huv ↦ by
      rw [commonSinkPathTwo_adj] at huv
      by_cases hum : u.val = m
      · right
        have hu : u = zOneVertexTwo m n := Fin.ext (by rw [val_zOneVertexTwo]; exact hum)
        have hv : v = sinkVertexTwo m n := Fin.ext (by rw [val_sinkVertexTwo]; omega)
        exact ⟨by rw [commonSinkPathTwoFlipEdge_adj]; omega, hu ▸ hwz₁, hv ▸ hwz₂⟩
      · left; rw [commonSinkPathTwoFlipEdge_adj]; omega)
    (fun u v huv ↦ by
      rw [commonSinkPathTwoFlipEdge_adj] at huv
      by_cases hvm : v.val = m ∧ u.val = m + 1
      · right
        have hu : u = sinkVertexTwo m n := Fin.ext (by rw [val_sinkVertexTwo]; exact hvm.2)
        have hv : v = zOneVertexTwo m n := Fin.ext (by rw [val_zOneVertexTwo]; exact hvm.1)
        exact ⟨by rw [commonSinkPathTwo_adj]; omega, hu ▸ hwz₂, hv ▸ hwz₁⟩
      · left; rw [commonSinkPathTwo_adj]; omega) s
  rw [hflip]
  have hD_flip : IsWeightedOrientedGraph (commonSinkPathTwoFlipEdge m n) w := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨fun u v huv hvu ↦ by rw [commonSinkPathTwoFlipEdge_adj] at huv hvu; omega,
      hD.one_le_weight, fun v hv ↦ ?_⟩
    by_cases hv2 : v = sinkVertexTwo m n
    · exact hv2 ▸ hwz₂
    · refine hD.weight_eq_one_of_isSource (Digraph.isSource_iff.mpr fun u huv ↦ ?_)
      have hv_ne : v.val ≠ m + 1 := fun h ↦ hv2 (Fin.ext (by rw [val_sinkVertexTwo]; exact h))
      rw [commonSinkPathTwo_adj] at huv
      exact hv.not_adj u (by rw [commonSinkPathTwoFlipEdge_adj]; omega)
  let φ := commonSinkPathTwoFlipEdgeIso m n
  let w' : Fin (n + 2 + m) → ℕ := fun u ↦ w ⟨m + 1 + n - u.val, by omega⟩
  have hwφ : ∀ u : Fin (m + 2 + n), w u = w' (φ u) := fun u ↦ by
    dsimp [w', φ, commonSinkPathTwoFlipEdgeIso]; congr 1; exact Fin.ext (by dsimp; omega)
  have hD' : IsWeightedOrientedGraph (commonSinkPathTwo n m) w' := by
    rw [isWeightedOrientedGraph_iff]
    exact ⟨isOriented_commonSinkPathTwo n m, fun _ ↦ hD.one_le_weight _, fun u hu ↦
      hD_flip.weight_eq_one_of_isSource ((Digraph.Iso.isSource_iff φ.symm).mpr hu)⟩
  exact assocSymbolicPow_eq_pow_iff_of_iso R φ hD_flip hD' hwφ s

end BridgeSymmetry

/-! ### 2. Abstract monomial ideal interpolation engine -/

section MonomialInterpolation

private lemma ideal_pow_anti {R : Type*} [CommSemiring R] (I : Ideal R) {a b : ℕ}
    (hab : a ≤ b) : I ^ b ≤ I ^ a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [pow_add]; exact Ideal.mul_le_left

private lemma ideal_mul_pow_le_sup_pow {R : Type*} [CommSemiring R] (A B : Ideal R) (a b : ℕ) :
    A ^ a * B ^ b ≤ (A ⊔ B) ^ (a + b) := by
  rw [pow_add]
  exact Ideal.mul_mono (Ideal.pow_right_mono le_sup_left a) (Ideal.pow_right_mono le_sup_right b)

private lemma monomial_add_one {V R : Type*} [CommSemiring R] (α γ : V →₀ ℕ) :
    MvPolynomial.monomial (α + γ) (1 : R) =
      MvPolynomial.monomial α 1 * MvPolynomial.monomial γ 1 := by
  rw [MvPolynomial.monomial_mul_monomial, mul_one]

private lemma monomial_mem_sup_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {A B : Ideal (MvPolynomial V R)} (hA : MvPolynomial.IsMonomialIdeal A)
    (hB : MvPolynomial.IsMonomialIdeal B) (k : ℕ) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈ (A ⊔ B) ^ k ↔
      ∃ a f : ℕ, a + f = k ∧ MvPolynomial.monomial β (1 : R) ∈ A ^ a * B ^ f := by
  induction k generalizing β with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
    exact ⟨0, 0, rfl, by simp [Ideal.one_eq_top]⟩
  | succ k ih =>
    refine ⟨fun hmem ↦ ?_, fun ⟨a, f, haf, hmem⟩ ↦ haf ▸ ideal_mul_pow_le_sup_pow A B a f hmem⟩
    rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
      ((hA.sup hB).pow k).mem_monomialUpperSet_mul_iff (hA.sup hB)] at hmem
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
    obtain ⟨a, f, rfl, hγ₁_af⟩ := (ih γ₁).mp (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
    rcases (hA.monomial_mem_sup_iff hB).mp (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂) with
      hγ₂A | hγ₂B
    · refine ⟨a + 1, f, by omega, MvPolynomial.monomial_one_mem_of_le hle ?_⟩
      have hcomm : (A ^ a * B ^ f) * A = A ^ (a + 1) * B ^ f := by
        rw [mul_assoc, mul_comm (B ^ f) A, ← mul_assoc, ← pow_succ]
      rw [monomial_add_one, ← hcomm]; exact Ideal.mul_mem_mul hγ₁_af hγ₂A
    · refine ⟨a, f + 1, by omega, MvPolynomial.monomial_one_mem_of_le hle ?_⟩
      rw [monomial_add_one, pow_succ, ← mul_assoc]; exact Ideal.mul_mem_mul hγ₁_af hγ₂B

private lemma monomial_one_mem_span_monomial_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    (G : Set (V →₀ ℕ)) (s : ℕ) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G) ^ s ↔
      ∃ l : List (V →₀ ℕ), l.length = s ∧ (∀ α ∈ l, α ∈ G) ∧ l.sum ≤ β := by
  classical
  let M : Ideal (MvPolynomial V R) :=
    Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G)
  have hM : MvPolynomial.IsMonomialIdeal M := MvPolynomial.isMonomialIdeal_span_monomial_image G
  constructor
  · induction s generalizing β with
    | zero => intro _; exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
    | succ s ih =>
      intro hmem
      rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
        (hM.pow s).mem_monomialUpperSet_mul_iff hM] at hmem
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
      obtain ⟨l, hl_len, hl_mem, hl_sum⟩ := ih γ₁ (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
      have hγ₂' := MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂
      rw [MvPolynomial.mem_ideal_span_monomial_image] at hγ₂'
      obtain ⟨α, hαG, hαγ⟩ := hγ₂' γ₂ (by
        rw [MvPolynomial.support_monomial,
          ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _)
      refine ⟨α :: l, by simp [hl_len], fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hαG) (hl_mem x),
        ?_⟩
      simp only [List.sum_cons]
      exact (add_le_add hαγ hl_sum).trans ((add_comm γ₂ γ₁) ▸ hle)
  · rintro ⟨l, rfl, hlG, hsum⟩
    refine MvPolynomial.monomial_one_mem_of_le hsum ?_
    clear hsum
    induction l with
    | nil => simp [Ideal.one_eq_top]
    | cons α t ih =>
      simp only [List.length_cons, List.sum_cons, pow_succ]
      have hmul := Ideal.mul_mem_mul (ih fun x hx ↦ hlG x (by simp [hx]))
        (Ideal.subset_span ⟨α, hlG α (by simp), rfl⟩ : MvPolynomial.monomial α (1 : R) ∈ M)
      rwa [MvPolynomial.monomial_mul_monomial, one_mul, add_comm] at hmul

private noncomputable def filtNe {V : Type*} (x₀ : V) (β : V →₀ ℕ) : V →₀ ℕ :=
  @Finsupp.filter V ℕ _ (· ≠ x₀) (Classical.decPred _) β

private lemma filtNe_pos {V : Type*} {x₀ z : V} (β : V →₀ ℕ) (hz : z ≠ x₀) :
    filtNe x₀ β z = β z :=
  @Finsupp.filter_apply_pos V ℕ _ (· ≠ x₀) (Classical.decPred _) β z hz

private lemma filtNe_self {V : Type*} (x₀ : V) (β : V →₀ ℕ) : filtNe x₀ β x₀ = 0 :=
  @Finsupp.filter_apply_neg V ℕ _ (· ≠ x₀) (Classical.decPred _) β x₀ (not_not.mpr rfl)

private lemma span_singleton_monomial_pow {V R : Type*} [CommSemiring R] (α : V →₀ ℕ) (k : ℕ) :
    (Ideal.span {MvPolynomial.monomial α (1 : R)}) ^ k =
      Ideal.span {MvPolynomial.monomial (k • α) (1 : R)} := by
  induction k with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
    rw [pow_succ, ih, Ideal.span_singleton_mul_span_singleton, MvPolynomial.monomial_mul_monomial,
      mul_one, succ_nsmul]

private lemma mem_span_singleton_monomial_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    (α β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈ Ideal.span {MvPolynomial.monomial α (1 : R)} ↔ α ≤ β := by
  classical
  have hspan : Ideal.span {MvPolynomial.monomial α (1 : R)} =
      Ideal.span ((fun γ : V →₀ ℕ ↦ MvPolynomial.monomial γ (1 : R)) '' {α}) := by simp
  rw [hspan, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton,
    forall_eq, Set.mem_singleton_iff, exists_eq_left]

private lemma isMonomialIdeal_span_singleton_monomial {V R : Type*} [CommSemiring R]
    (α : V →₀ ℕ) : MvPolynomial.IsMonomialIdeal (Ideal.span {MvPolynomial.monomial α (1 : R)}) := by
  have h : Ideal.span {MvPolynomial.monomial α (1 : R)} =
      Ideal.span ((fun γ : V →₀ ℕ ↦ MvPolynomial.monomial γ (1 : R)) '' {α}) := by simp
  rw [h]; exact MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma X_mul_X_pow_eq_monomial {V R : Type*} [CommSemiring R] (x y : V) (e : ℕ) :
    (MvPolynomial.X x : MvPolynomial V R) * MvPolynomial.X y ^ e =
      MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y e) 1 := by
  rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma isMonomialIdeal_varPow {V R : Type*} [CommSemiring R] (x : V) (e : ℕ) :
    MvPolynomial.IsMonomialIdeal (Ideal.span {(MvPolynomial.X x : MvPolynomial V R) ^ e}) := by
  rw [MvPolynomial.X_pow_eq_monomial]; exact isMonomialIdeal_span_singleton_monomial _

private lemma isMonomialIdeal_edgeMon {V R : Type*} [CommSemiring R] (x y : V) (e : ℕ) :
    MvPolynomial.IsMonomialIdeal
      (Ideal.span {(MvPolynomial.X x : MvPolynomial V R) * MvPolynomial.X y ^ e}) := by
  rw [X_mul_X_pow_eq_monomial]; exact isMonomialIdeal_span_singleton_monomial _

private def VanishesAt {V R : Type*} [CommSemiring R] (v : V)
    (I : Ideal (MvPolynomial V R)) : Prop :=
  ∃ G : Set (V →₀ ℕ), (∀ α ∈ G, α v = 0) ∧
    I = Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G)

private lemma VanishesAt.isMonomialIdeal {V R : Type*} [CommSemiring R] {v : V}
    {I : Ideal (MvPolynomial V R)} (h : VanishesAt v I) : MvPolynomial.IsMonomialIdeal I := by
  obtain ⟨G, _, rfl⟩ := h; exact MvPolynomial.isMonomialIdeal_span_monomial_image G

private lemma VanishesAt.sup {V R : Type*} [CommSemiring R] {v : V}
    {A B : Ideal (MvPolynomial V R)} (hA : VanishesAt v A) (hB : VanishesAt v B) :
    VanishesAt v (A ⊔ B) := by
  obtain ⟨GA, hGA, rfl⟩ := hA; obtain ⟨GB, hGB, rfl⟩ := hB
  exact ⟨GA ∪ GB, fun α hα ↦ hα.elim (hGA α) (hGB α), by rw [Set.image_union, Ideal.span_union]⟩

private lemma VanishesAt.varPow {V R : Type*} [CommSemiring R] {v x : V} (hne : x ≠ v) (e : ℕ) :
    VanishesAt v (Ideal.span {(MvPolynomial.X x : MvPolynomial V R) ^ e}) :=
  ⟨{Finsupp.single x e}, by rintro _ rfl; exact Finsupp.single_eq_of_ne' hne,
    by simp [MvPolynomial.X_pow_eq_monomial]⟩

private lemma VanishesAt.edgeMon {V R : Type*} [CommSemiring R] {v x y : V}
    (hx : x ≠ v) (hy : y ≠ v) (e : ℕ) :
    VanishesAt v (Ideal.span {(MvPolynomial.X x : MvPolynomial V R) * MvPolynomial.X y ^ e}) :=
  ⟨{Finsupp.single x 1 + Finsupp.single y e},
    by rintro _ rfl; simp [Finsupp.single_eq_of_ne' hx, Finsupp.single_eq_of_ne' hy],
    by simp [X_mul_X_pow_eq_monomial]⟩

private lemma list_sum_apply_zero_of_forall {V : Type*} (l : List (V →₀ ℕ)) (x : V)
    (hx : ∀ α ∈ l, α x = 0) : l.sum x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, Finsupp.add_apply, hx a (by simp), zero_add]
    exact ih fun α h ↦ hx α (by simp [h])

private lemma VanishesAt.mem_pow_of_le_ne {V R : Type*} [CommSemiring R] [Nontrivial R] {v : V}
    {I : Ideal (MvPolynomial V R)} (hI : VanishesAt v I) {β₁ β₂ : V →₀ ℕ} {k : ℕ}
    (hle : ∀ z : V, z ≠ v → β₁ z ≤ β₂ z) (hmem : MvPolynomial.monomial β₁ (1 : R) ∈ I ^ k) :
    MvPolynomial.monomial β₂ (1 : R) ∈ I ^ k := by
  obtain ⟨G, hG, rfl⟩ := hI
  rw [monomial_one_mem_span_monomial_pow_iff] at hmem ⊢
  obtain ⟨l, hl_len, hlG, hl_sum⟩ := hmem
  refine ⟨l, hl_len, hlG, fun z ↦ ?_⟩
  by_cases hzv : z = v
  · subst hzv
    rw [list_sum_apply_zero_of_forall l z fun α hα ↦ hG α (hlG α hα)]; exact Nat.zero_le _
  · exact (hl_sum z).trans (hle z hzv)

private lemma VanishesAt.mem_pow_iff_of_eq_ne {V R : Type*} [CommSemiring R] [Nontrivial R]
    {v : V} {I : Ideal (MvPolynomial V R)} (hI : VanishesAt v I) {β₁ β₂ : V →₀ ℕ} {k : ℕ}
    (heq : ∀ z : V, z ≠ v → β₁ z = β₂ z) :
    MvPolynomial.monomial β₁ (1 : R) ∈ I ^ k ↔ MvPolynomial.monomial β₂ (1 : R) ∈ I ^ k :=
  ⟨hI.mem_pow_of_le_ne fun z hz ↦ (heq z hz).le, hI.mem_pow_of_le_ne fun z hz ↦ (heq z hz).symm.le⟩

private lemma mem_varPow_mul_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R] {u : V}
    {wu p q : ℕ} {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I)
    (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈
        (Ideal.span {(MvPolynomial.X u : MvPolynomial V R) ^ wu}) ^ p * I ^ q ↔
      wu * p ≤ β u ∧ MvPolynomial.monomial (β - Finsupp.single u (wu * p)) (1 : R) ∈ I ^ q := by
  have hP : (Ideal.span {(MvPolynomial.X u : MvPolynomial V R) ^ wu}) ^ p =
      Ideal.span {MvPolynomial.monomial (Finsupp.single u (wu * p)) (1 : R)} := by
    rw [MvPolynomial.X_pow_eq_monomial, span_singleton_monomial_pow, Finsupp.smul_single,
      smul_eq_mul, mul_comm]
  rw [hP]
  constructor
  · intro hmem
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      (isMonomialIdeal_span_singleton_monomial _).mem_monomialUpperSet_mul_iff (hI.pow q)] at hmem
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
    have hγ₁' := (mem_span_singleton_monomial_iff _ _).mp
      (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
    have hγ₂' := MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂
    have hu : wu * p ≤ β u := by
      have h1 := hγ₁' u; have h2 := hle u
      simp only [Finsupp.single_eq_same, Finsupp.add_apply] at h1 h2; omega
    refine ⟨hu, MvPolynomial.monomial_one_mem_of_le (fun z ↦ ?_) hγ₂'⟩
    by_cases hzu : z = u
    · subst hzu; have h1 := hγ₁' z; have h2 := hle z
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at h1 h2 ⊢; omega
    · have h2 := hle z; rw [Finsupp.add_apply] at h2
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hzu, Nat.sub_zero]; omega
  · rintro ⟨hu, hmem⟩
    have hsum : Finsupp.single u (wu * p) + (β - Finsupp.single u (wu * p)) = β := by
      ext z; by_cases hzu : z = u
      · subst hzu; simp [hu]
      · simp [Finsupp.single_eq_of_ne hzu]
    rw [← hsum, monomial_add_one]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hmem

private lemma mem_varPow_mul_pow_iff_of_vanishes {V R : Type*} [CommSemiring R] [Nontrivial R]
    {v : V} {wv a f : ℕ} {I : Ideal (MvPolynomial V R)} (hI : VanishesAt v I) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈
        (Ideal.span {(MvPolynomial.X v : MvPolynomial V R) ^ wv}) ^ a * I ^ f ↔
      wv * a ≤ β v ∧ MvPolynomial.monomial β (1 : R) ∈ I ^ f := by
  rw [mem_varPow_mul_pow_iff hI.isMonomialIdeal]
  exact and_congr_right fun _ ↦ hI.mem_pow_iff_of_eq_ne fun z hz ↦ by
    simp [Finsupp.single_eq_of_ne hz]

private lemma mem_varPow_mul_edge_sup_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {v u : V} (hne : v ≠ u) {wv wu a f : ℕ} {I : Ideal (MvPolynomial V R)} (hI : VanishesAt v I)
    (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈
        (Ideal.span {(MvPolynomial.X v : MvPolynomial V R) ^ wv}) ^ a *
          (Ideal.span {(MvPolynomial.X v : MvPolynomial V R) * MvPolynomial.X u ^ wu} ⊔ I) ^ f ↔
      ∃ p q : ℕ, p + q = f ∧ wv * a + p ≤ β v ∧ wu * p ≤ β u ∧
        MvPolynomial.monomial (β - Finsupp.single u (wu * p)) (1 : R) ∈ I ^ q := by
  let P : Ideal (MvPolynomial V R) := Ideal.span {MvPolynomial.X v ^ wv}
  let E : Ideal (MvPolynomial V R) := Ideal.span {MvPolynomial.X v * MvPolynomial.X u ^ wu}
  have hP_mon : MvPolynomial.IsMonomialIdeal P := isMonomialIdeal_varPow v wv
  have hE_mon : MvPolynomial.IsMonomialIdeal E := isMonomialIdeal_edgeMon v u wu
  have hI_mon : MvPolynomial.IsMonomialIdeal I := hI.isMonomialIdeal
  have hPE : ∀ p : ℕ, P ^ a * E ^ p =
      Ideal.span {(MvPolynomial.monomial
        (Finsupp.single v (wv * a + p) + Finsupp.single u (wu * p)) (1 : R))} := fun p ↦ by
    dsimp [P, E]
    rw [MvPolynomial.X_pow_eq_monomial, X_mul_X_pow_eq_monomial, span_singleton_monomial_pow,
      span_singleton_monomial_pow, Ideal.span_singleton_mul_span_singleton,
      MvPolynomial.monomial_mul_monomial, mul_one]
    have hexp : a • Finsupp.single v wv + p • (Finsupp.single v 1 + Finsupp.single u wu) =
        Finsupp.single v (wv * a + p) + Finsupp.single u (wu * p) := by
      ext z; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hzv : z = v
      · subst hzv; simp [Finsupp.single_eq_of_ne' hne.symm]; ring
      · by_cases hzu : z = u
        · subst hzu; simp [Finsupp.single_eq_of_ne' hne]; ring
        · simp [Finsupp.single_eq_of_ne hzv, Finsupp.single_eq_of_ne hzu]
    rw [hexp]
  constructor
  · intro hmem
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      (hP_mon.pow a).mem_monomialUpperSet_mul_iff ((hE_mon.sup hI_mon).pow f)] at hmem
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
    obtain ⟨p, q, hpq, hγ₂_pq⟩ :=
      (monomial_mem_sup_pow_iff hE_mon hI_mon f γ₂).mp
        (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂)
    have hβ_pe : MvPolynomial.monomial β (1 : R) ∈ (P ^ a * E ^ p) * I ^ q := by
      refine MvPolynomial.monomial_one_mem_of_le hle ?_
      rw [monomial_add_one, mul_assoc]
      exact Ideal.mul_mem_mul (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁) hγ₂_pq
    rw [hPE p, ← MvPolynomial.mem_monomialUpperSet_iff,
      (isMonomialIdeal_span_singleton_monomial _).mem_monomialUpperSet_mul_iff (hI_mon.pow q)]
      at hβ_pe
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hδle⟩ := hβ_pe
    have hδ₁' := (mem_span_singleton_monomial_iff _ _).mp
      (MvPolynomial.mem_monomialUpperSet_iff.mp hδ₁)
    have hδ₂' := MvPolynomial.mem_monomialUpperSet_iff.mp hδ₂
    have hv : wv * a + p ≤ β v := by
      have h1 := hδ₁' v; have h2 := hδle v
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero] at h1
      rw [Finsupp.add_apply] at h2; omega
    have hu : wu * p ≤ β u := by
      have h1 := hδ₁' u; have h2 := hδle u
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]
        at h1
      rw [Finsupp.add_apply] at h2; omega
    refine ⟨p, q, hpq, hv, hu, MvPolynomial.monomial_one_mem_of_le (fun z ↦ ?_) hδ₂'⟩
    by_cases hzu : z = u
    · subst hzu; have h1 := hδ₁' z; have h2 := hδle z
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]
        at h1
      rw [Finsupp.add_apply] at h2; rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · have h2 := hδle z; rw [Finsupp.add_apply] at h2
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hzu, Nat.sub_zero]; omega
  · rintro ⟨p, q, rfl, hv, hu, hmem⟩
    have hγ₂ : MvPolynomial.monomial (filtNe v (β - Finsupp.single u (wu * p))) (1 : R) ∈ I ^ q :=
      (hI.mem_pow_iff_of_eq_ne fun z hz ↦ (filtNe_pos _ hz).symm).mp hmem
    have hle : (Finsupp.single v (wv * a + p) + Finsupp.single u (wu * p)) +
        filtNe v (β - Finsupp.single u (wu * p)) ≤ β := fun z ↦ by
      rw [Finsupp.add_apply, Finsupp.add_apply]
      by_cases hzv : z = v
      · subst hzv; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, filtNe_self]; omega
      · rw [filtNe_pos _ hzv, Finsupp.single_eq_of_ne hzv, zero_add, Finsupp.tsub_apply]
        by_cases hzu : z = u
        · subst hzu; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hzu]; omega
    have hprod : MvPolynomial.monomial β (1 : R) ∈ (P ^ a * E ^ p) * I ^ q := by
      refine MvPolynomial.monomial_one_mem_of_le hle ?_
      rw [monomial_add_one]
      exact Ideal.mul_mem_mul (hPE p ▸ Ideal.subset_span rfl) hγ₂
    rw [mul_assoc] at hprod
    exact Ideal.mul_mono_right (ideal_mul_pow_le_sup_pow E I p q) hprod

private def HasStepTwoJump {V : Type*} (R : Type*) [CommSemiring R] (z₂ : V)
    (Mx : Ideal (MvPolynomial V R)) : Prop :=
  ∀ (γ : V →₀ ℕ), γ z₂ = 0 → ∀ (c₁ c₂ k : ℕ), c₁ < c₂ →
    MvPolynomial.monomial (γ + Finsupp.single z₂ c₁) (1 : R) ∈ Mx ^ k →
    MvPolynomial.monomial (γ + Finsupp.single z₂ c₁) (1 : R) ∉ Mx ^ (k + 1) →
    MvPolynomial.monomial (γ + Finsupp.single z₂ c₂) (1 : R) ∈ Mx ^ (k + 1) →
    MvPolynomial.monomial (γ + Finsupp.single z₂ (c₁ + 2)) (1 : R) ∈ Mx ^ (k + 1)

private lemma hasStepTwoJump_of_X_mem {V R : Type*} [CommSemiring R] {z₂ : V}
    {Mx : Ideal (MvPolynomial V R)} (hX : MvPolynomial.X z₂ ∈ Mx) : HasStepTwoJump R z₂ Mx := by
  intro γ _ c₁ _ k _ h1 _ _
  have hmul : MvPolynomial.monomial (γ + Finsupp.single z₂ c₁) (1 : R) * MvPolynomial.X z₂ ∈
      Mx ^ (k + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul h1 hX
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc,
    ← Finsupp.single_add] at hmul
  refine MvPolynomial.monomial_one_mem_of_le (fun z ↦ ?_) hmul
  by_cases hzz : z = z₂
  · subst hzz; simp
  · simp [Finsupp.single_eq_of_ne hzz]

private lemma list_sum_filter_le {V : Type*} (l : List (V →₀ ℕ)) (p : (V →₀ ℕ) → Bool) (x : V) :
    (l.filter p).sum x ≤ l.sum x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp]; simp only [List.sum_cons, Finsupp.add_apply]; omega
    · rw [List.filter_cons_of_neg hp]; simp only [List.sum_cons, Finsupp.add_apply]; omega

private lemma hasStepTwoJump_of_genSet {V R : Type*} [CommSemiring R] [Nontrivial R]
    {xn z₂ : V} (hne : xn ≠ z₂) {G : Set (V →₀ ℕ)}
    (he : Finsupp.single xn 1 + Finsupp.single z₂ 1 ∈ G)
    (hG : ∀ α ∈ G, α = Finsupp.single xn 1 + Finsupp.single z₂ 1 ∨
      (α z₂ = 0 ∧ (α xn = 0 ∨ 2 ≤ α xn))) :
    HasStepTwoJump R z₂
      (Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G)) := by
  classical
  let e : V →₀ ℕ := Finsupp.single xn 1 + Finsupp.single z₂ 1
  have he_xn : e xn = 1 := by simp [e, Finsupp.single_eq_of_ne hne]
  have he_z₂ : e z₂ = 1 := by simp [e, Finsupp.single_eq_of_ne hne.symm]
  have he_ne : ∀ z : V, z ≠ xn → z ≠ z₂ → e z = 0 := fun z h1 h2 ↦ by
    simp [e, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
  intro γ hγz₂ c₁ c₂ k _ h1 hnot h2
  rw [monomial_one_mem_span_monomial_pow_iff] at h1 hnot h2 ⊢
  obtain ⟨l₁, hl₁_len, hl₁G, hl₁_sum⟩ := h1
  obtain ⟨l₂, hl₂_len, hl₂G, hl₂_sum⟩ := h2
  have hγc₁_xn : (γ + Finsupp.single z₂ c₁) xn = γ xn := by simp [Finsupp.single_eq_of_ne hne]
  have hγc₂_xn : (γ + Finsupp.single z₂ c₂) xn = γ xn := by simp [Finsupp.single_eq_of_ne hne]
  have hγc₁_z₂ : (γ + Finsupp.single z₂ c₁) z₂ = c₁ := by simp [hγz₂]
  by_cases hlt : l₁.sum xn < γ xn
  · refine ⟨e :: l₁, by simp [hl₁_len],
      fun α hα ↦ (List.mem_cons.mp hα).elim (· ▸ he) (hl₁G α), fun z ↦ ?_⟩
    simp only [List.sum_cons, Finsupp.add_apply]
    by_cases hzz : z = z₂
    · subst z; have h1z := hl₁_sum z₂; rw [hγc₁_z₂] at h1z
      simp only [he_z₂, hγz₂, Finsupp.single_eq_same, zero_add]; omega
    · by_cases hzx : z = xn
      · subst z; simp only [he_xn, Finsupp.single_eq_of_ne hne, add_zero]; omega
      · have h1z := hl₁_sum z; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzz, add_zero] at h1z
        rw [he_ne z hzx hzz, zero_add, Finsupp.single_eq_of_ne hzz, add_zero]; exact h1z
  · have hsum_eq : l₁.sum xn = γ xn := by have := hl₁_sum xn; rw [hγc₁_xn] at this; omega
    by_cases hex : ∃ α ∈ l₁, 2 ≤ α xn
    · obtain ⟨α, hαl₁, hα2⟩ := hex
      obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hαl₁
      refine ⟨e :: e :: (a ++ b), by simp only [List.length_cons,
        List.length_append] at hl₁_len ⊢; omega,
        fun δ hδ ↦ ?_, fun z ↦ ?_⟩
      · rcases List.mem_cons.mp hδ with rfl | hδ₁
        · exact he
        · rcases List.mem_cons.mp hδ₁ with rfl | hδ₂
          · exact he
          · refine hl₁G δ (List.mem_append.mpr ?_)
            exact (List.mem_append.mp hδ₂).imp id (List.mem_cons_of_mem α)
      · have hsplit : (a ++ b).sum z + α z = (a ++ α :: b).sum z := by
          simp only [List.sum_append, List.sum_cons, Finsupp.add_apply]; omega
        have hsum_z := hl₁_sum z; simp only [List.sum_cons, Finsupp.add_apply]
        by_cases hzz : z = z₂
        · subst z; rw [hγc₁_z₂] at hsum_z
          simp only [he_z₂, hγz₂, Finsupp.single_eq_same, zero_add]; omega
        · by_cases hzx : z = xn
          · subst z; rw [hγc₁_xn] at hsum_z
            simp only [he_xn, Finsupp.single_eq_of_ne hne, add_zero]; omega
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzz, add_zero] at hsum_z
            rw [he_ne z hzx hzz, zero_add, zero_add, Finsupp.single_eq_of_ne hzz, add_zero]; omega
    · exfalso; push Not at hex
      have hl₁_eq : ∀ α ∈ l₁, α xn = α z₂ ∧ α xn ≤ 1 := fun α hα ↦ by
        rcases hG α (hl₁G α hα) with rfl | ⟨hz, hx0 | hx2⟩
        · exact ⟨by rw [he_xn, he_z₂], he_xn.le⟩
        · exact ⟨by rw [hx0, hz], by omega⟩
        · exact absurd hx2 (not_le.mpr (hex α hα))
      have hsum_eq_z₂ : l₁.sum xn = l₁.sum z₂ := by
        clear hlt hsum_eq hex hγc₁_xn hγc₁_z₂ hl₁_len hl₁_sum hl₁G
        induction l₁ with
        | nil => simp
        | cons a t ih =>
          simp only [List.sum_cons, Finsupp.add_apply, (hl₁_eq a (by simp)).1,
            ih fun b hb ↦ hl₁_eq b (by simp [hb])]
      have hsum_le_len : l₁.sum xn ≤ l₁.length := by
        clear hlt hsum_eq hex hγc₁_xn hγc₁_z₂ hl₁_len hl₁_sum hl₁G hsum_eq_z₂
        induction l₁ with
        | nil => simp
        | cons a t ih =>
          simp only [List.sum_cons, List.length_cons, Finsupp.add_apply]
          have := (hl₁_eq a (by simp)).2; have := ih fun b hb ↦ hl₁_eq b (by simp [hb]); omega
      have hp_le_c₁ : γ xn ≤ c₁ := by have := hl₁_sum z₂; rw [hγc₁_z₂] at this; omega
      have hp_le_k : γ xn ≤ k := by omega
      let p : (V →₀ ℕ) → Bool := fun α ↦ decide (α xn = 0)
      let l₂_0 := l₂.filter p; let l₂_pos := l₂.filter (fun α ↦ !p α)
      have hlen_split : l₂_0.length + l₂_pos.length = k + 1 := by
        rw [← hl₂_len]; dsimp [l₂_0, l₂_pos]
        clear hnot hγc₂_xn hl₂_len hl₂G hl₂_sum
        induction l₂ with
        | nil => simp
        | cons a t ih => cases h : p a <;> simp [h] <;> omega
      have hpos_le : l₂_pos.length ≤ γ xn := by
        have hlen_le_sum : ∀ l : List (V →₀ ℕ), (∀ α ∈ l, 1 ≤ α xn) → l.length ≤ l.sum xn := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a t ih =>
            intro hall; simp only [List.length_cons, List.sum_cons, Finsupp.add_apply]
            have := hall a (by simp); have := ih fun b hb ↦ hall b (by simp [hb]); omega
        have h1 : l₂_pos.length ≤ l₂_pos.sum xn := hlen_le_sum l₂_pos fun α hα ↦ by
          have hp := (List.mem_filter.mp hα).2
          dsimp [p] at hp; rw [Bool.not_eq_true', decide_eq_false_iff_not] at hp; omega
        have h2 : l₂_pos.sum xn ≤ l₂.sum xn := list_sum_filter_le l₂ (fun α ↦ !p α) xn
        have h3 := hl₂_sum xn; rw [hγc₂_xn] at h3; omega
      have hl₂0_z₂ : ∀ α ∈ l₂_0, α z₂ = 0 ∧ α xn = 0 := fun α hα ↦ by
        have hα0 : α xn = 0 := of_decide_eq_true (List.mem_filter.mp hα).2
        rcases hG α (hl₂G α (List.mem_of_mem_filter hα)) with rfl | ⟨hz, _⟩
        · rw [he_xn] at hα0; omega
        · exact ⟨hz, hα0⟩
      refine hnot ⟨(List.replicate (γ xn) e ++ l₂_0).take (k + 1), ?_, fun α hα ↦ ?_, fun z ↦ ?_⟩
      · rw [List.length_take, List.length_append, List.length_replicate, Nat.min_eq_left]; omega
      · rcases List.mem_append.mp (List.mem_of_mem_take hα) with hrep | h0
        · rw [List.eq_of_mem_replicate hrep]; exact he
        · exact hl₂G α (List.mem_of_mem_filter h0)
      · have htake : ((List.replicate (γ xn) e ++ l₂_0).take (k + 1)).sum z ≤
            (List.replicate (γ xn) e ++ l₂_0).sum z := by
          conv_rhs => rw [← List.take_append_drop (k + 1) (List.replicate (γ xn) e ++ l₂_0)]
          rw [List.sum_append, Finsupp.add_apply]; exact Nat.le_add_right _ _
        refine htake.trans ?_
        rw [List.sum_append, Finsupp.add_apply, List.sum_replicate, Finsupp.smul_apply, smul_eq_mul]
        by_cases hzz : z = z₂
        · subst z
          rw [he_z₂, list_sum_apply_zero_of_forall l₂_0 z₂ fun α hα ↦ (hl₂0_z₂ α hα).1, hγc₁_z₂]
          omega
        · by_cases hzx : z = xn
          · subst z
            rw [he_xn, list_sum_apply_zero_of_forall l₂_0 xn fun α hα ↦ (hl₂0_z₂ α hα).2, hγc₁_xn]
            omega
          · rw [he_ne z hzx hzz, mul_zero, zero_add, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hzz, add_zero]
            have h1 := list_sum_filter_le l₂ p z
            have h2 := hl₂_sum z; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzz,
              add_zero] at h2
            exact h1.trans h2

private def HasTwoInterp {V : Type*} (R : Type*) [CommSemiring R]
    (P M : Ideal (MvPolynomial V R)) : Prop :=
  ∀ (β : V →₀ ℕ) (a f k : ℕ), a + f ≤ k →
    MvPolynomial.monomial β (1 : R) ∈ P ^ a * M ^ f →
    MvPolynomial.monomial β (1 : R) ∈ (P ⊔ M) ^ k →
    ∃ c d : ℕ, c + d = k ∧ c ≤ a + 2 * (k - a - f) ∧
      MvPolynomial.monomial β (1 : R) ∈ P ^ c * M ^ d

private lemma le_finset_sup_range_iff (N : ℕ) (h : ℕ → ℕ) (d : ℕ) :
    d ≤ (Finset.range (N + 1)).sup h ↔ ∃ p ≤ N, d ≤ h p := by
  constructor
  · intro hd
    obtain ⟨p, hp, hdp⟩ :=
      Finset.exists_mem_eq_sup (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩ h
    exact ⟨p, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp), hdp ▸ hd⟩
  · rintro ⟨p, hp, hdp⟩
    exact hdp.trans (Finset.le_sup (f := h) (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))

private lemma z1_z2_interp {V R : Type*} [CommSemiring R] [Nontrivial R] {z₁ z₂ : V}
    (hne : z₁ ≠ z₂) {Mx : Ideal (MvPolynomial V R)} (hMx_van : VanishesAt z₁ Mx)
    (hjump : HasStepTwoJump R z₂ Mx) :
    HasTwoInterp R (Ideal.span {MvPolynomial.X z₁})
      (Ideal.span {MvPolynomial.X z₁ * MvPolynomial.X z₂} ⊔ Mx) := by
  classical
  let P : Ideal (MvPolynomial V R) := Ideal.span {MvPolynomial.X z₁}
  let E : Ideal (MvPolynomial V R) := Ideal.span {MvPolynomial.X z₁ * MvPolynomial.X z₂}
  let M : Ideal (MvPolynomial V R) := E ⊔ Mx
  have hP_mon : MvPolynomial.IsMonomialIdeal P := by
    have := isMonomialIdeal_varPow (R := R) z₁ 1; rwa [pow_one] at this
  have hE_mon : MvPolynomial.IsMonomialIdeal E := by
    have := isMonomialIdeal_edgeMon (R := R) z₁ z₂ 1; rwa [pow_one] at this
  have hM_mon : MvPolynomial.IsMonomialIdeal M := hE_mon.sup hMx_van.isMonomialIdeal
  intro β a₀ f₀ k
  let Z₁ : ℕ := β z₁; let Z₂ : ℕ := β z₂
  let γ : V →₀ ℕ := filtNe z₂ (filtNe z₁ β)
  have hγz₂ : γ z₂ = 0 := filtNe_self z₂ _
  let F : ℕ → ℕ := fun c ↦ Nat.findGreatest (fun r ↦
    MvPolynomial.monomial (γ + Finsupp.single z₂ c) (1 : R) ∈ Mx ^ r) k
  have hF_le : ∀ c : ℕ, F c ≤ k := fun _ ↦ Nat.findGreatest_le k
  have hF_mem : ∀ c : ℕ, MvPolynomial.monomial (γ + Finsupp.single z₂ c) (1 : R) ∈ Mx ^ (F c) :=
    fun c ↦ Nat.findGreatest_spec (P := fun r ↦
      MvPolynomial.monomial (γ + Finsupp.single z₂ c) (1 : R) ∈ Mx ^ r) (Nat.zero_le k)
      (by simp [Ideal.one_eq_top])
  have hF_iff : ∀ (c r : ℕ), r ≤ k →
      (MvPolynomial.monomial (γ + Finsupp.single z₂ c) (1 : R) ∈ Mx ^ r ↔ r ≤ F c) :=
    fun c r hr ↦ ⟨fun h ↦ Nat.le_findGreatest hr h, fun h ↦ ideal_pow_anti Mx h (hF_mem c)⟩
  have hF_jump : ∀ c₁ c₂ : ℕ, c₁ ≤ c₂ → F (c₁ + 2) ≤ F c₁ → F c₂ ≤ F c₁ := fun c₁ c₂ hle h2 ↦ by
    by_contra hlt; push Not at hlt
    have hc_lt : c₁ < c₂ := lt_of_le_of_ne hle fun heq ↦ by subst heq; omega
    have h1_le_k : F c₁ + 1 ≤ k := by have := hF_le c₂; omega
    have hnot : MvPolynomial.monomial (γ + Finsupp.single z₂ c₁) (1 : R) ∉ Mx ^ (F c₁ + 1) := by
      rw [hF_iff c₁ (F c₁ + 1) h1_le_k]; omega
    have hstep := hjump γ hγz₂ c₁ c₂ (F c₁) hc_lt (hF_mem c₁) hnot
      ((hF_iff c₂ (F c₁ + 1) h1_le_k).mpr (by omega))
    have := (hF_iff (c₁ + 2) (F c₁ + 1) h1_le_k).mp hstep; omega
  let h : ℕ → ℕ := fun p ↦ p + F (Z₂ - p)
  let Mmax : ℕ → ℕ := fun L ↦ (Finset.range (min L Z₂ + 1)).sup h
  have hPM_iff : ∀ c d : ℕ, d ≤ k →
      (MvPolynomial.monomial β (1 : R) ∈ P ^ c * M ^ d ↔ c ≤ Z₁ ∧ d ≤ Mmax (Z₁ - c)) := by
    intro c d hdk
    have h1 := mem_varPow_mul_edge_sup_pow_iff (R := R) hne (wv := 1) (wu := 1) (a := c) (f := d)
      hMx_van β
    simp only [pow_one, one_mul] at h1
    have hchar : MvPolynomial.monomial β (1 : R) ∈ P ^ c * M ^ d ↔
        ∃ p q : ℕ, p + q = d ∧ c + p ≤ Z₁ ∧ p ≤ Z₂ ∧
          MvPolynomial.monomial (γ + Finsupp.single z₂ (Z₂ - p)) (1 : R) ∈ Mx ^ q := by
      rw [h1]
      refine exists₂_congr fun p q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ hMx_van.mem_pow_iff_of_eq_ne fun z hz ↦ ?_
      by_cases hzz : z = z₂
      · subst z; simp [γ, hγz₂, Z₂]
      · simp [γ, filtNe_pos _ hzz, filtNe_pos _ hz, Finsupp.single_eq_of_ne hzz]
    rw [hchar, le_finset_sup_range_iff]
    refine ⟨fun ⟨p, q, hpq, hcp, hpZ₂, hq⟩ ↦ ⟨by omega, p, le_min (by omega) hpZ₂, by
        have := (hF_iff (Z₂ - p) q (by omega)).mp hq; dsimp [h]; omega⟩,
      fun ⟨hc, p, hp, hd⟩ ↦ ?_⟩
    have hp1 := (le_min_iff.mp hp).1; have hp2 := (le_min_iff.mp hp).2; dsimp [h] at hd
    by_cases hdp : d ≤ p
    · exact ⟨d, 0, by omega, by omega, by omega, by simp [Ideal.one_eq_top]⟩
    · exact ⟨p, d - p, by omega, by omega, hp2, (hF_iff (Z₂ - p) (d - p) (by omega)).mpr (by omega)⟩
  intro haf₀ h1₀ h2
  obtain ⟨b, g, hbg, h2bg⟩ := (monomial_mem_sup_pow_iff hP_mon hM_mon k β).mp h2
  obtain ⟨hbZ₁, hgb⟩ := (hPM_iff b g (by omega)).mp h2bg
  suffices ∀ δ a f : ℕ, a + f + δ = k → MvPolynomial.monomial β (1 : R) ∈ P ^ a * M ^ f →
      ∃ c d : ℕ, c + d = k ∧ c ≤ a + 2 * δ ∧ MvPolynomial.monomial β (1 : R) ∈ P ^ c * M ^ d from
    this (k - a₀ - f₀) a₀ f₀ (by omega) h1₀
  intro δ
  induction δ with
  | zero => intro a f haf h1; exact ⟨a, f, by omega, by omega, h1⟩
  | succ δ ih =>
    intro a f haf h1
    by_cases hb_le : b ≤ a + 2 * (δ + 1)
    · exact ⟨b, g, hbg, hb_le, h2bg⟩
    · obtain ⟨haZ₁, hfa⟩ := (hPM_iff a f (by omega)).mp h1
      by_cases hf1 : f + 1 ≤ Mmax (Z₁ - a)
      · obtain ⟨c, d, hcd, hc, hmem⟩ :=
          ih a (f + 1) (by omega) ((hPM_iff a (f + 1) (by omega)).mpr ⟨haZ₁, hf1⟩)
        exact ⟨c, d, hcd, by omega, hmem⟩
      · by_cases hstep1 : f ≤ Mmax (Z₁ - (a + 1))
        · obtain ⟨c, d, hcd, hc, hmem⟩ :=
            ih (a + 1) f (by omega) ((hPM_iff (a + 1) f (by omega)).mpr ⟨by omega, hstep1⟩)
          exact ⟨c, d, hcd, by omega, hmem⟩
        · by_cases hstep2 : f - 1 ≤ Mmax (Z₁ - (a + 2))
          · obtain ⟨c, d, hcd, hc, hmem⟩ :=
              ih (a + 2) (f - 1) (by omega)
                ((hPM_iff (a + 2) (f - 1) (by omega)).mpr ⟨by omega, hstep2⟩)
            exact ⟨c, d, hcd, by omega, hmem⟩
          · exfalso
            let L : ℕ := Z₁ - a
            have hML_f : Mmax L = f := by dsimp [L]; omega
            have hM_sub1 : Mmax (L - 1) < Mmax L := by
              have : Z₁ - (a + 1) = L - 1 := by omega
              rw [← this, hML_f]; omega
            have hM_sub2 : Mmax (L - 2) + 1 < Mmax L := by
              have : Z₁ - (a + 2) = L - 2 := by omega
              rw [← this, hML_f]; omega
            have hLZ₂ : L ≤ Z₂ := by
              by_contra hgt; push Not at hgt
              have : Mmax (L - 1) = Mmax L := by dsimp [Mmax]; congr 2; omega
              omega
            have hML_eq : Mmax L = h L := by
              obtain ⟨p, hp, hMLp⟩ := (le_finset_sup_range_iff (min L Z₂) h (Mmax L)).mp le_rfl
              have hML_ge : h L ≤ Mmax L :=
                (le_finset_sup_range_iff (min L Z₂) h (h L)).mpr ⟨L, by omega, le_rfl⟩
              by_cases hpL : p = L
              · subst hpL; omega
              · have : Mmax L ≤ Mmax (L - 1) :=
                  (le_finset_sup_range_iff (min (L - 1) Z₂) h (Mmax L)).mpr ⟨p, by omega, hMLp⟩
                omega
            have hML2_ge : h (L - 2) ≤ Mmax (L - 2) :=
              (le_finset_sup_range_iff (min (L - 2) Z₂) h (h (L - 2))).mpr ⟨L - 2, by omega, le_rfl⟩
            have hF_flat : F ((Z₂ - L) + 2) ≤ F (Z₂ - L) := by
              have hsub : Z₂ - (L - 2) = (Z₂ - L) + 2 := by omega
              dsimp [h] at hML_eq hML2_ge; rw [hsub] at hML2_ge; omega
            obtain ⟨p, hp, hgb_p⟩ := (le_finset_sup_range_iff (min (Z₁ - b) Z₂) h g).mp hgb
            have hp_le := (le_min_iff.mp hp).1
            have hFp : F (Z₂ - p) ≤ F (Z₂ - L) := hF_jump (Z₂ - L) (Z₂ - p) (by omega) hF_flat
            dsimp [h] at hML_eq hgb_p; omega

private lemma arm_step_interp {V R : Type*} [CommSemiring R] [Nontrivial R] {v u : V}
    (hne : v ≠ u) {wv wu : ℕ} (hwv : 2 ≤ wv) {Iu : Ideal (MvPolynomial V R)}
    (hIu_van : VanishesAt v Iu)
    (hinterp : HasTwoInterp R (Ideal.span {MvPolynomial.X u ^ wu}) Iu) :
    HasTwoInterp R (Ideal.span {MvPolynomial.X v ^ wv})
      (Ideal.span {MvPolynomial.X v * MvPolynomial.X u ^ wu} ⊔ Iu) := by
  intro β a f k haf h1 h2
  obtain ⟨b, g, hbg, h2bg⟩ := (monomial_mem_sup_pow_iff (isMonomialIdeal_varPow v wv)
    ((isMonomialIdeal_edgeMon v u wu).sup hIu_van.isMonomialIdeal) k β).mp h2
  let δ : ℕ := k - a - f
  by_cases hble : b ≤ a + 2 * δ
  · exact ⟨b, g, hbg, hble, h2bg⟩
  · let c : ℕ := a + 2 * δ; let d : ℕ := k - c
    obtain ⟨p₁, q₁, hpq₁, _, hu₁, hIu₁⟩ := (mem_varPow_mul_edge_sup_pow_iff hne hIu_van β).mp h1
    obtain ⟨p₂, q₂, hpq₂, hv₂, hu₂, hIu₂⟩ := (mem_varPow_mul_edge_sup_pow_iff hne hIu_van β).mp h2bg
    have hβ_Pu₁ : MvPolynomial.monomial β (1 : R) ∈
        (Ideal.span {MvPolynomial.X u ^ wu} ⊔ Iu) ^ d :=
      ideal_pow_anti _ (by omega) (hpq₁ ▸ ideal_mul_pow_le_sup_pow _ Iu p₁ q₁
        ((mem_varPow_mul_pow_iff hIu_van.isMonomialIdeal β).mpr ⟨hu₁, hIu₁⟩))
    have hβ_Pu₂ := (mem_varPow_mul_pow_iff (R := R) hIu_van.isMonomialIdeal β).mpr ⟨hu₂, hIu₂⟩
    obtain ⟨p', q', hpq', hp'_le, hβ_Pu'⟩ := hinterp β p₂ q₂ d (by omega) hβ_Pu₂ hβ_Pu₁
    obtain ⟨hu', hIu'⟩ := (mem_varPow_mul_pow_iff hIu_van.isMonomialIdeal β).mp hβ_Pu'
    have hmul_le : 2 * (b - c) ≤ wv * (b - c) := Nat.mul_le_mul_right (b - c) hwv
    have h1' : wv * c + wv * (b - c) = wv * b := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    exact ⟨c, d, by omega, le_rfl,
      (mem_varPow_mul_edge_sup_pow_iff hne hIu_van β).mpr ⟨p', q', hpq', by omega, hu', hIu'⟩⟩

private lemma source_elim_of_interp {V R : Type*} [CommSemiring R] [Nontrivial R] {y₁ y₂ u : V}
    (h12 : y₁ ≠ y₂) (h1u : y₁ ≠ u) (h2u : y₂ ≠ u) {w₂ wu : ℕ} (hw₂ : 2 ≤ w₂)
    {Iu : Ideal (MvPolynomial V R)} (hIu₁ : VanishesAt y₁ Iu) (hIu₂ : VanishesAt y₂ Iu)
    (hinterp : HasTwoInterp R (Ideal.span {MvPolynomial.X u ^ wu}) Iu) (s : ℕ) :
    (Ideal.span {MvPolynomial.X y₂ ^ w₂} ⊔
        Ideal.span {MvPolynomial.X y₂ * MvPolynomial.X u ^ wu} ⊔ Iu) ^ s ⊓
      (Ideal.span {MvPolynomial.X y₁} ⊔
        Ideal.span {MvPolynomial.X u ^ wu} ⊔ Iu) ^ s ≤
      (Ideal.span {MvPolynomial.X y₁ * MvPolynomial.X y₂ ^ w₂} ⊔
        Ideal.span {MvPolynomial.X y₂ * MvPolynomial.X u ^ wu} ⊔ Iu) ^ s := by
  have hP₁_mon : MvPolynomial.IsMonomialIdeal (Ideal.span {(MvPolynomial.X y₁ : MvPolynomial V R)})
    := by
    have := isMonomialIdeal_varPow (R := R) y₁ 1; rwa [pow_one] at this
  have hP₂_mon := isMonomialIdeal_varPow (R := R) y₂ w₂
  have hPu_mon := isMonomialIdeal_varPow (R := R) u wu
  have hE₂_mon := isMonomialIdeal_edgeMon (R := R) y₂ u wu
  have hIu_mon := hIu₁.isMonomialIdeal
  have hLHS_mon : MvPolynomial.IsMonomialIdeal
      ((Ideal.span {(MvPolynomial.X y₂ : MvPolynomial V R) ^ w₂} ⊔
          Ideal.span {MvPolynomial.X y₂ * MvPolynomial.X u ^ wu} ⊔ Iu) ^ s ⊓
        (Ideal.span {MvPolynomial.X y₁} ⊔ Ideal.span {MvPolynomial.X u ^ wu} ⊔ Iu) ^ s) :=
    (((hP₂_mon.sup hE₂_mon).sup hIu_mon).pow s).inf (((hP₁_mon.sup hPu_mon).sup hIu_mon).pow s)
  rw [← hLHS_mon.monomialUpperSet_subset_iff]
  intro β hβ
  rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff, Ideal.mem_inf] at hβ
  have hβ₁ : MvPolynomial.monomial β (1 : R) ∈
      (Ideal.span {MvPolynomial.X y₂ ^ w₂} ⊔
        (Ideal.span {MvPolynomial.X y₂ * MvPolynomial.X u ^ wu} ⊔ Iu)) ^ s := by
    rw [← sup_assoc]; exact hβ.1
  have hβ₂ : MvPolynomial.monomial β (1 : R) ∈
      (Ideal.span {MvPolynomial.X y₁} ⊔ (Ideal.span {MvPolynomial.X u ^ wu} ⊔ Iu)) ^ s := by
    rw [← sup_assoc]; exact hβ.2
  obtain ⟨b, g, hbg, hmem₁⟩ :=
    (monomial_mem_sup_pow_iff hP₂_mon (hE₂_mon.sup hIu_mon) s β).mp hβ₁
  obtain ⟨p₂, q₂, hpq₂, hv₂, hu₂, hIu₂_mem⟩ :=
    (mem_varPow_mul_edge_sup_pow_iff h2u hIu₂ β).mp hmem₁
  obtain ⟨a, f, haf, hmem₂⟩ :=
    (monomial_mem_sup_pow_iff hP₁_mon (hPu_mon.sup hIu_mon) s β).mp hβ₂
  have hPuIu_van : VanishesAt y₁ (Ideal.span {(MvPolynomial.X u : MvPolynomial V R) ^ wu} ⊔ Iu) :=
    (VanishesAt.varPow h1u.symm wu).sup hIu₁
  have hmem₂' : a ≤ β y₁ ∧
      MvPolynomial.monomial β (1 : R) ∈ (Ideal.span {MvPolynomial.X u ^ wu} ⊔ Iu) ^ f := by
    rw [← pow_one (MvPolynomial.X y₁)] at hmem₂
    have h := (mem_varPow_mul_pow_iff_of_vanishes (v := y₁) (wv := 1) hPuIu_van β).mp hmem₂
    simpa only [one_mul] using h
  have hbuild : ∀ c p q : ℕ, c + (p + q) = s → c ≤ β y₁ → w₂ * c + p ≤ β y₂ → wu * p ≤ β u →
      MvPolynomial.monomial (β - Finsupp.single u (wu * p)) (1 : R) ∈ Iu ^ q →
      MvPolynomial.monomial β (1 : R) ∈
        (Ideal.span {MvPolynomial.X y₁ * MvPolynomial.X y₂ ^ w₂} ⊔
          Ideal.span {MvPolynomial.X y₂ * MvPolynomial.X u ^ wu} ⊔ Iu) ^ s := by
    intro c p q hcpq hc1 hc2 hcu hIq
    have hγ_mem : MvPolynomial.monomial
        (filtNe y₂ (filtNe y₁ (β - Finsupp.single u (wu * p)))) (1 : R) ∈ Iu ^ q :=
      (hIu₂.mem_pow_iff_of_eq_ne fun z hz ↦ (filtNe_pos _ hz).symm).mp
        ((hIu₁.mem_pow_iff_of_eq_ne fun z hz ↦ (filtNe_pos _ hz).symm).mp hIq)
    have hα₁ : MvPolynomial.monomial (Finsupp.single y₁ c + Finsupp.single y₂ (w₂ * c)) (1 : R) ∈
        (Ideal.span {MvPolynomial.X y₁ * MvPolynomial.X y₂ ^ w₂}) ^ c := by
      rw [X_mul_X_pow_eq_monomial, span_singleton_monomial_pow]
      have heq : c • (Finsupp.single y₁ 1 + Finsupp.single y₂ w₂) =
          Finsupp.single y₁ c + Finsupp.single y₂ (w₂ * c) := by
        ext z; simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
        by_cases h1 : z = y₁
        · subst z; simp [Finsupp.single_eq_of_ne h12]
        · by_cases h2 : z = y₂
          · subst z; simp [Finsupp.single_eq_of_ne h12.symm]; ring
          · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
      rw [heq]; exact Ideal.subset_span rfl
    have hα₂ : MvPolynomial.monomial (Finsupp.single y₂ p + Finsupp.single u (wu * p)) (1 : R) ∈
        (Ideal.span {MvPolynomial.X y₂ * MvPolynomial.X u ^ wu}) ^ p := by
      rw [X_mul_X_pow_eq_monomial, span_singleton_monomial_pow]
      have heq : p • (Finsupp.single y₂ 1 + Finsupp.single u wu) =
          Finsupp.single y₂ p + Finsupp.single u (wu * p) := by
        ext z; simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
        by_cases h1 : z = y₂
        · subst z; simp [Finsupp.single_eq_of_ne h2u]
        · by_cases h2 : z = u
          · subst z; simp [Finsupp.single_eq_of_ne h2u.symm]; ring
          · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
      rw [heq]; exact Ideal.subset_span rfl
    have hle : (Finsupp.single y₁ c + Finsupp.single y₂ (w₂ * c)) +
        ((Finsupp.single y₂ p + Finsupp.single u (wu * p)) +
          filtNe y₂ (filtNe y₁ (β - Finsupp.single u (wu * p)))) ≤ β := fun z ↦ by
      simp only [Finsupp.add_apply]
      by_cases h1 : z = y₁
      · subst z
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12,
          Finsupp.single_eq_of_ne h1u, filtNe_pos _ h12, filtNe_self]; omega
      · by_cases h2 : z = y₂
        · subst z
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12.symm,
            Finsupp.single_eq_of_ne h2u, filtNe_self]; omega
        · simp only [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
            filtNe_pos _ h2, filtNe_pos _ h1, Finsupp.tsub_apply]
          by_cases h3 : z = u
          · subst z; simp only [Finsupp.single_eq_same]; omega
          · simp only [Finsupp.single_eq_of_ne h3]; omega
    have hprod : MvPolynomial.monomial β (1 : R) ∈
        (Ideal.span {MvPolynomial.X y₁ * MvPolynomial.X y₂ ^ w₂}) ^ c *
          ((Ideal.span {MvPolynomial.X y₂ * MvPolynomial.X u ^ wu}) ^ p * Iu ^ q) := by
      refine MvPolynomial.monomial_one_mem_of_le hle ?_
      rw [monomial_add_one (Finsupp.single y₁ c + Finsupp.single y₂ (w₂ * c)),
        monomial_add_one (Finsupp.single y₂ p + Finsupp.single u (wu * p))]
      exact Ideal.mul_mem_mul hα₁ (Ideal.mul_mem_mul hα₂ hγ_mem)
    rw [sup_assoc, ← hcpq]
    exact ideal_mul_pow_le_sup_pow _ _ c (p + q)
      (Ideal.mul_mono_right (ideal_mul_pow_le_sup_pow _ Iu p q) hprod)
  rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff]
  by_cases hba : b ≤ a
  · exact hbuild b p₂ q₂ (by omega) (hba.trans hmem₂'.1) hv₂ hu₂ hIu₂_mem
  · have hβ_Pu₂ := (mem_varPow_mul_pow_iff (R := R) hIu_mon β).mpr ⟨hu₂, hIu₂_mem⟩
    obtain ⟨p', q', hpq', hp'_le, hβ_Pu'⟩ := hinterp β p₂ q₂ f (by omega) hβ_Pu₂ hmem₂'.2
    obtain ⟨hu', hIu'⟩ := (mem_varPow_mul_pow_iff hIu_mon β).mp hβ_Pu'
    have hmul_le : 2 * (b - a) ≤ w₂ * (b - a) := Nat.mul_le_mul_right (b - a) hw₂
    have h1' : w₂ * a + w₂ * (b - a) = w₂ * b := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    exact hbuild a p' q' (by omega) hmem₂'.1 (by omega) hu' hIu'

end MonomialInterpolation

/-! ### 3. Generic arm elimination and `commonSinkPathTwo` base-case theorem -/

section ArmElimination

private noncomputable def armTail {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} (v : Fin (L + 1) → V) (r : ℕ) : Ideal (MvPolynomial V R) :=
  ⨆ (i : Fin L) (_ : r ≤ i.val),
    Ideal.span {MvPolynomial.X (v ⟨i.val, by omega⟩) *
      MvPolynomial.X (v ⟨i.val + 1, by omega⟩) ^ w (v ⟨i.val + 1, by omega⟩)}

private noncomputable def armJ {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} (hL : 2 ≤ L) (v : Fin (L + 1) → V) : Ideal (MvPolynomial V R) :=
  Ideal.span {MvPolynomial.X (v ⟨1, by omega⟩) ^ w (v ⟨1, by omega⟩)} ⊔ armTail R w v 1

private noncomputable def armK {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} (hL : 2 ≤ L) (v : Fin (L + 1) → V) : Ideal (MvPolynomial V R) :=
  Ideal.span {MvPolynomial.X (v ⟨0, by omega⟩)} ⊔
    Ideal.span {MvPolynomial.X (v ⟨2, by omega⟩) ^ w (v ⟨2, by omega⟩)} ⊔ armTail R w v 2

private lemma le_armTail {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} (v : Fin (L + 1) → V) {r : ℕ} (i : Fin L) (hi : r ≤ i.val) :
    Ideal.span {(MvPolynomial.X (v ⟨i.val, by omega⟩) : MvPolynomial V R) *
      MvPolynomial.X (v ⟨i.val + 1, by omega⟩) ^ w (v ⟨i.val + 1, by omega⟩)} ≤
      armTail R w v r :=
  le_iSup₂ (f := fun (j : Fin L) (_ : r ≤ j.val) ↦
    Ideal.span {(MvPolynomial.X (v ⟨j.val, by omega⟩) : MvPolynomial V R) *
      MvPolynomial.X (v ⟨j.val + 1, by omega⟩) ^ w (v ⟨j.val + 1, by omega⟩)}) i hi

private lemma armTail_eq_bot {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} (v : Fin (L + 1) → V) : armTail R w v L = ⊥ :=
  iSup₂_eq_bot.mpr fun i hi ↦ (not_le.mpr i.isLt hi).elim

private lemma armTail_eq_sup {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} (v : Fin (L + 1) → V) {r : ℕ} (hr : r < L) :
    armTail R w v r =
      Ideal.span {MvPolynomial.X (v ⟨r, by omega⟩) *
        MvPolynomial.X (v ⟨r + 1, by omega⟩) ^ w (v ⟨r + 1, by omega⟩)} ⊔
      armTail R w v (r + 1) := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
    (sup_le (le_armTail R w v ⟨r, hr⟩ le_rfl) (iSup₂_le fun i hi ↦ le_armTail R w v i (by omega)))
  rcases eq_or_lt_of_le hi with hri | hri
  · have hi_eq : i = ⟨r, hr⟩ := Fin.ext hri.symm; subst hi_eq; exact le_sup_left
  · exact (le_armTail R w v i (by omega)).trans le_sup_right

private lemma armTail_eq_span_monomial {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} (v : Fin (L + 1) → V) (r : ℕ) :
    armTail R w v r =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {α : V →₀ ℕ | ∃ i : Fin L, r ≤ i.val ∧
          α = Finsupp.single (v ⟨i.val, by omega⟩) 1 +
            Finsupp.single (v ⟨i.val + 1, by omega⟩) (w (v ⟨i.val + 1, by omega⟩))}) := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, X_mul_X_pow_eq_monomial]
    exact Ideal.subset_span ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    change MvPolynomial.monomial _ (1 : R) ∈ armTail R w v r
    rw [← X_mul_X_pow_eq_monomial]
    exact (le_armTail R w v i hi) (Ideal.subset_span rfl)

private lemma vanishesAt_armTail {V : Type*} (R : Type*) [CommSemiring R] (w : V → ℕ)
    {L : ℕ} {v : Fin (L + 1) → V} {r : ℕ} {x : V}
    (hx : ∀ j : Fin (L + 1), r ≤ j.val → v j ≠ x) : VanishesAt x (armTail R w v r) := by
  refine ⟨_, ?_, armTail_eq_span_monomial R w v r⟩
  rintro _ ⟨i, hi, rfl⟩
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' (hx ⟨i.val, by omega⟩ hi),
    Finsupp.single_eq_of_ne' (hx ⟨i.val + 1, by omega⟩ (by dsimp; omega)), add_zero]

private lemma arm_elim_of_stepTwoJump {V R : Type*} [CommSemiring R] [Nontrivial R]
    {L : ℕ} (hL : 2 ≤ L) {v : Fin (L + 1) → V} (hv_inj : Function.Injective v)
    {z_other : V} (hz_ne : ∀ i : Fin (L + 1), v i ≠ z_other) {w : V → ℕ}
    (hwL : w (v ⟨L, by omega⟩) = 1)
    (hw_int : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ w (v i))
    {Mx : Ideal (MvPolynomial V R)} (hMx_van : ∀ i : Fin (L + 1), VanishesAt (v i) Mx)
    (hjump : HasStepTwoJump R z_other Mx) (s : ℕ) :
    (armJ R w hL v ⊔ Ideal.span {MvPolynomial.X (v ⟨L, by omega⟩) * MvPolynomial.X z_other} ⊔
        Mx) ^ s ⊓
      (armK R w hL v ⊔ Ideal.span {MvPolynomial.X (v ⟨L, by omega⟩) * MvPolynomial.X z_other} ⊔
        Mx) ^ s ≤
      (armTail R w v 0 ⊔ Ideal.span {MvPolynomial.X (v ⟨L, by omega⟩) * MvPolynomial.X z_other} ⊔
        Mx) ^ s := by
  let B : Ideal (MvPolynomial V R) :=
    Ideal.span {MvPolynomial.X (v ⟨L, by omega⟩) * MvPolynomial.X z_other}
  have hv_ne : ∀ {a b : Fin (L + 1)}, a.val ≠ b.val → v a ≠ v b :=
    fun hab h ↦ hab (congrArg Fin.val (hv_inj h))
  have hB_van : ∀ u : V, u ≠ v ⟨L, by omega⟩ → u ≠ z_other → VanishesAt u B := fun u h1 h2 ↦ by
    dsimp only [B]; rw [← pow_one (MvPolynomial.X z_other)]
    exact VanishesAt.edgeMon h1.symm h2.symm 1
  have hinterp_all : ∀ (d : ℕ) (_ : d ≤ L - 2) (k : ℕ) (hk : k = L - d),
      HasTwoInterp R
        (Ideal.span {MvPolynomial.X (v ⟨k, by omega⟩) ^ w (v ⟨k, by omega⟩)})
        (armTail R w v k ⊔ B ⊔ Mx) := by
    intro d
    induction d with
    | zero =>
      intro _ k hk
      have hkL : k = L := by omega
      have htail : armTail R w v k = ⊥ := by rw [hkL, armTail_eq_bot]
      have hv_eq : v ⟨k, by omega⟩ = v ⟨L, by omega⟩ := congrArg v (Fin.ext (by dsimp; omega))
      rw [htail, bot_sup_eq, hv_eq, hwL, pow_one]
      exact z1_z2_interp (hz_ne ⟨L, by omega⟩) (hMx_van ⟨L, by omega⟩) hjump
    | succ d ih =>
      intro hd k hk
      have htail_eq := armTail_eq_sup R w v (r := k) (by omega)
      have hvan_Iu : VanishesAt (v ⟨k, by omega⟩) (armTail R w v (k + 1) ⊔ B ⊔ Mx) := by
        have h1 : VanishesAt (v ⟨k, by omega⟩) (armTail R w v (k + 1)) :=
          vanishesAt_armTail R w fun j hj ↦ hv_ne (by dsimp; omega)
        have h2 : VanishesAt (v ⟨k, by omega⟩) B :=
          hB_van (v ⟨k, by omega⟩) (hv_ne (a := ⟨k, by omega⟩) (b := ⟨L, by omega⟩)
            (by dsimp; omega)) (hz_ne ⟨k, by omega⟩)
        exact (h1.sup h2).sup (hMx_van ⟨k, by omega⟩)
      have hih' := ih (by omega) (k + 1) (by omega)
      have hstep := arm_step_interp
        (hv_ne (a := ⟨k, by omega⟩) (b := ⟨k + 1, by omega⟩) (by dsimp; omega))
        (hw_int ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)) hvan_Iu hih'
      rw [htail_eq, sup_assoc _ (armTail R w v (k + 1)) B, sup_assoc]
      exact hstep
  have hinterp2 := hinterp_all (L - 2) le_rfl 2 (by omega)
  have hvan_Iu : ∀ (r : ℕ) (hr : r < 2),
      VanishesAt (v ⟨r, by omega⟩) (armTail R w v 2 ⊔ B ⊔ Mx) := fun r hr ↦ by
    have h1 : VanishesAt (v ⟨r, by omega⟩) (armTail R w v 2) :=
      vanishesAt_armTail R w fun j hj ↦ hv_ne (by dsimp; omega)
    have h2 : VanishesAt (v ⟨r, by omega⟩) B :=
      hB_van (v ⟨r, by omega⟩) (hv_ne (a := ⟨r, by omega⟩) (b := ⟨L, by omega⟩)
        (by dsimp; omega)) (hz_ne ⟨r, by omega⟩)
    exact (h1.sup h2).sup (hMx_van ⟨r, by omega⟩)
  have helim := source_elim_of_interp (y₁ := v ⟨0, by omega⟩) (y₂ := v ⟨1, by omega⟩)
    (u := v ⟨2, by omega⟩)
    (hv_ne (by dsimp; omega)) (hv_ne (by dsimp; omega)) (hv_ne (by dsimp; omega))
    (hw_int ⟨1, by omega⟩ (by simp) (by simp; omega))
    (hvan_Iu 0 (by omega)) (hvan_Iu 1 (by omega)) hinterp2 s
  have h0 := armTail_eq_sup R w v (r := 0) (by omega)
  have h1 := armTail_eq_sup R w v (r := 1) (by omega)
  dsimp only [armJ, armK]
  rw [h0, h1]
  simpa only [sup_assoc] using helim

private lemma hasStepTwoJump_arm_sup {V R : Type*} [CommSemiring R] [Nontrivial R]
    {L : ℕ} (hL : 2 ≤ L) {v : Fin (L + 1) → V} (hv_inj : Function.Injective v) {w : V → ℕ}
    (hwL : w (v ⟨L, by omega⟩) = 1)
    (hw_int : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ w (v i))
    {r : ℕ} (hr : r < L) {G₀ : Set (V →₀ ℕ)}
    (hG₀ : ∀ α ∈ G₀, α (v ⟨L, by omega⟩) = 0 ∧
      (α (v ⟨L - 1, by omega⟩) = 0 ∨ 2 ≤ α (v ⟨L - 1, by omega⟩))) :
    HasStepTwoJump R (v ⟨L, by omega⟩)
      (Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G₀) ⊔ armTail R w v r)
        := by
  have hv_ne : ∀ {a b : Fin (L + 1)}, a.val ≠ b.val → v a ≠ v b :=
    fun hab h ↦ hab (congrArg Fin.val (hv_inj h))
  rw [armTail_eq_span_monomial, ← Ideal.span_union, ← Set.image_union]
  refine hasStepTwoJump_of_genSet
    (hv_ne (a := ⟨L - 1, by omega⟩) (b := ⟨L, by omega⟩) (by dsimp; omega)) ?_ ?_
  · right; refine ⟨⟨L - 1, by omega⟩, by dsimp; omega, ?_⟩
    have h1 : (⟨L - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, hwL]
  · rintro α (hα | ⟨i, _, rfl⟩)
    · exact .inr (hG₀ α hα)
    · by_cases hi : i.val = L - 1
      · left
        have h0 : (⟨i.val, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext hi
        have h1 : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h0, h1, hwL]
      · right
        refine ⟨by rw [Finsupp.add_apply,
            Finsupp.single_eq_of_ne'
              (hv_ne (a := ⟨i.val, by omega⟩) (b := ⟨L, by omega⟩) (by dsimp; omega)),
            Finsupp.single_eq_of_ne'
              (hv_ne (a := ⟨i.val + 1, by omega⟩) (b := ⟨L, by omega⟩) (by dsimp; omega)),
            add_zero], ?_⟩
        by_cases hi2 : i.val + 1 = L - 1
        · right
          have h1 : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext hi2
          rw [Finsupp.add_apply,
            Finsupp.single_eq_of_ne'
              (hv_ne (a := ⟨i.val, by omega⟩) (b := ⟨L - 1, by omega⟩) (by dsimp; omega)),
            zero_add, h1, Finsupp.single_eq_same]
          exact hw_int ⟨L - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · left
          rw [Finsupp.add_apply,
            Finsupp.single_eq_of_ne'
              (hv_ne (a := ⟨i.val, by omega⟩) (b := ⟨L - 1, by omega⟩) (by dsimp; omega)),
            Finsupp.single_eq_of_ne'
              (hv_ne (a := ⟨i.val + 1, by omega⟩) (b := ⟨L - 1, by omega⟩) (by dsimp; omega)),
            add_zero]

private lemma hasStepTwoJump_armJ {V R : Type*} [CommSemiring R] [Nontrivial R]
    {L : ℕ} (hL : 2 ≤ L) {v : Fin (L + 1) → V} (hv_inj : Function.Injective v) {w : V → ℕ}
    (hwL : w (v ⟨L, by omega⟩) = 1)
    (hw_int : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ w (v i)) :
    HasStepTwoJump R (v ⟨L, by omega⟩) (armJ R w hL v) := by
  have hv_ne : ∀ {a b : Fin (L + 1)}, a.val ≠ b.val → v a ≠ v b :=
    fun hab h ↦ hab (congrArg Fin.val (hv_inj h))
  have heq : armJ R w hL v =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {Finsupp.single (v ⟨1, by omega⟩) (w (v ⟨1, by omega⟩))}) ⊔ armTail R w v 1 := by
    dsimp [armJ]; simp [MvPolynomial.X_pow_eq_monomial]
  rw [heq]
  refine hasStepTwoJump_arm_sup hL hv_inj hwL hw_int (by omega) ?_
  rintro _ rfl
  refine ⟨Finsupp.single_eq_of_ne' (hv_ne (by dsimp; omega)), ?_⟩
  by_cases hL2 : L = 2
  · right
    have h1 : (⟨1, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, Finsupp.single_eq_same]; exact hw_int ⟨L -
      1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · left; exact Finsupp.single_eq_of_ne' (hv_ne (by dsimp; omega))

private lemma hasStepTwoJump_armK {V R : Type*} [CommSemiring R] [Nontrivial R]
    {L : ℕ} (hL : 2 ≤ L) {v : Fin (L + 1) → V} (hv_inj : Function.Injective v) {w : V → ℕ}
    (hwL : w (v ⟨L, by omega⟩) = 1)
    (hw_int : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ w (v i)) :
    HasStepTwoJump R (v ⟨L, by omega⟩) (armK R w hL v) := by
  have hv_ne : ∀ {a b : Fin (L + 1)}, a.val ≠ b.val → v a ≠ v b :=
    fun hab h ↦ hab (congrArg Fin.val (hv_inj h))
  by_cases hL2 : L = 2
  · refine hasStepTwoJump_of_X_mem ?_
    have h1 : (⟨2, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
    have hX : MvPolynomial.X (v ⟨L, by omega⟩) ∈
        Ideal.span (Set.singleton ((MvPolynomial.X (v ⟨2, by omega⟩) : MvPolynomial V R) ^
          w (v ⟨2, by omega⟩))) := by rw [h1, hwL, pow_one]; exact Ideal.subset_span rfl
    exact Ideal.mem_sup_left (Ideal.mem_sup_right hX)
  · have heq : armK R w hL v =
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
          ({Finsupp.single (v ⟨0, by omega⟩) 1} ∪
            {Finsupp.single (v ⟨2, by omega⟩) (w (v ⟨2, by omega⟩))})) ⊔ armTail R w v 2 := by
      dsimp only [armK]
      rw [Set.image_union, Ideal.span_union, Set.image_singleton, Set.image_singleton,
        ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, pow_one]
    rw [heq]
    refine hasStepTwoJump_arm_sup hL hv_inj hwL hw_int (by omega) ?_
    rintro _ (rfl | rfl)
    · exact ⟨Finsupp.single_eq_of_ne' (hv_ne (by dsimp; omega)),
        .inl (Finsupp.single_eq_of_ne' (hv_ne (by dsimp; omega)))⟩
    · refine ⟨Finsupp.single_eq_of_ne' (hv_ne (by dsimp; omega)), ?_⟩
      by_cases hL3 : L = 3
      · right
        have h1 : (⟨2, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, Finsupp.single_eq_same]
        exact hw_int ⟨L - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · left; exact Finsupp.single_eq_of_ne' (hv_ne (by dsimp; omega))

private def yArm (m n : ℕ) (i : Fin (m + 1)) : Fin (m + 2 + n) := ⟨i.val, by omega⟩
private def xArm (m n : ℕ) (j : Fin (n + 1)) : Fin (m + 2 + n) := ⟨m + 1 + n - j.val, by omega⟩

private def baseCover (m n : ℕ) (ay ax : Bool) : Set (Fin (m + 2 + n)) :=
  {u : Fin (m + 2 + n) |
    u.val ≠ (if ay then 1 else 0) ∧ u.val ≠ (if ax then m + n else m + 1 + n)}

private lemma isStrongVertexCover_baseCover {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {w : Fin (m + 2 + n) → ℕ}
    (hwY : ∀ i : Fin m, 0 < i.val → 2 ≤ w (yVertexTwo m n i))
    (hwX : ∀ j : Fin n, 0 < j.val → 2 ≤ w (xVertexTwo m n j)) (ay ax : Bool) :
    IsStrongVertexCover (commonSinkPathTwo m n) w (baseCover m n ay ax) := by
  let C := baseCover m n ay ax
  have hvc : IsVertexCover (commonSinkPathTwo m n) C := isVertexCover_iff.mpr fun u v huv ↦ by
    rw [commonSinkPathTwo_adj] at huv
    by_contra hnot; rw [not_or] at hnot
    dsimp [C, baseCover] at hnot
    cases ay <;> cases ax <;> simp only [Bool.false_eq_true, ↓reduceIte, not_and,
      not_not] at hnot <;>
      omega
  refine isStrongVertexCover_iff.mpr ⟨hvc, fun v hv ↦ ?_⟩
  obtain ⟨hvC, hvo, hvi⟩ := mem_coverL3_iff.mp hv
  dsimp [C, baseCover] at hvC
  by_cases hvm : v.val ≤ m
  · have hv2 : 2 ≤ v.val := by
      cases ay
      · have h0 : v.val ≠ 0 := by simpa only [Bool.false_eq_true, ↓reduceIte] using hvC.1
        have h1 : v.val ≠ 1 := fun h ↦ by
          have := hvi ⟨0, by omega⟩ (by rw [commonSinkPathTwo_adj]; dsimp; omega)
          dsimp [C, baseCover] at this; exact this.1 rfl
        omega
      · have h1 : v.val ≠ 1 := by simpa only [↓reduceIte] using hvC.1
        have h0 : v.val ≠ 0 := fun h ↦ by
          have := hvo ⟨1, by omega⟩ (by rw [commonSinkPathTwo_adj]; dsimp; omega)
          dsimp [C, baseCover] at this; exact this.1 rfl
        have h2 : v.val ≠ 2 := fun h ↦ by
          have := hvi ⟨1, by omega⟩ (by rw [commonSinkPathTwo_adj]; dsimp; omega)
          dsimp [C, baseCover] at this; exact this.1 rfl
        omega
    let u : Fin (m + 2 + n) := ⟨v.val - 1, by omega⟩
    have huv : (commonSinkPathTwo m n).Adj u v := by rw [commonSinkPathTwo_adj]; dsimp [u]; omega
    have hu_nL1 : u ∉ coverL1 (commonSinkPathTwo m n) C := fun h1 ↦ by
      obtain ⟨_, z, huz, hzC⟩ := mem_coverL1_iff.mp h1
      rw [commonSinkPathTwo_adj] at huz
      exact hzC ((Fin.ext (by dsimp [u] at huz; omega) : z = v) ▸ hvC)
    refine isSVCSupported_iff.mpr ⟨u, huv, (coverL2_union_coverL3_eq _ _).symm ▸ ⟨hvi u huv,
      hu_nL1⟩, ?_⟩
    have hu_eq : u = yVertexTwo m n ⟨v.val - 1, by omega⟩ := Fin.ext (by rw [val_yVertexTwo])
    rw [hu_eq]; exact hwY ⟨v.val - 1, by omega⟩ (by dsimp; omega)
  · have hv_lt : v.val + 1 < m + 1 + n := by
      cases ax
      · have h0 : v.val ≠ m + 1 + n := by simpa only [Bool.false_eq_true, ↓reduceIte] using hvC.2
        have h1 : v.val ≠ m + n := fun h ↦ by
          have := hvi ⟨m + 1 + n, by omega⟩ (by rw [commonSinkPathTwo_adj]; dsimp; omega)
          dsimp [C, baseCover] at this; exact this.2 rfl
        omega
      · have h1 : v.val ≠ m + n := by simpa only [↓reduceIte] using hvC.2
        have h0 : v.val ≠ m + 1 + n := fun h ↦ by
          have := hvo ⟨m + n, by omega⟩ (by rw [commonSinkPathTwo_adj]; dsimp; omega)
          dsimp [C, baseCover] at this; exact this.2 rfl
        have h2 : v.val ≠ m + n - 1 := fun h ↦ by
          have := hvi ⟨m + n, by omega⟩ (by rw [commonSinkPathTwo_adj]; dsimp; omega)
          dsimp [C, baseCover] at this; exact this.2 rfl
        omega
    let u : Fin (m + 2 + n) := ⟨v.val + 1, by omega⟩
    have huv : (commonSinkPathTwo m n).Adj u v := by rw [commonSinkPathTwo_adj]; dsimp [u]; omega
    have hu_nL1 : u ∉ coverL1 (commonSinkPathTwo m n) C := fun h1 ↦ by
      obtain ⟨_, z, huz, hzC⟩ := mem_coverL1_iff.mp h1
      rw [commonSinkPathTwo_adj] at huz
      exact hzC ((Fin.ext (by dsimp [u] at huz; omega) : z = v) ▸ hvC)
    refine isSVCSupported_iff.mpr ⟨u, huv, (coverL2_union_coverL3_eq _ _).symm ▸ ⟨hvi u huv,
      hu_nL1⟩, ?_⟩
    have hu_eq : u = xVertexTwo m n ⟨m + 1 + n - (v.val + 1), by omega⟩ :=
      Fin.ext (by rw [val_xVertexTwo]; dsimp [u]; omega)
    rw [hu_eq]; exact hwX ⟨m + 1 + n - (v.val + 1), by omega⟩ (by dsimp; omega)

private lemma coverSubIdeal_baseCover_le (R : Type*) [CommSemiring R] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) {w : Fin (m + 2 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathTwo m n) w)
    (hwz₂ : w (sinkVertexTwo m n) = 1) (ay ax : Bool)
    (hvc : IsVertexCover (commonSinkPathTwo m n) (baseCover m n ay ax)) :
    coverSubIdeal R (commonSinkPathTwo m n) w (baseCover m n ay ax) ≤
      (if ay then armK R w hm (yArm m n) else armJ R w hm (yArm m n)) ⊔
        Ideal.span {MvPolynomial.X (zOneVertexTwo m n) * MvPolynomial.X (sinkVertexTwo m n)} ⊔
        (if ax then armK R w hn (xArm m n) else armJ R w hn (xArm m n)) := by
  let D := commonSinkPathTwo m n
  let C := baseCover m n ay ax
  rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hvc]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [Ideal.span_le]; rintro _ ⟨u, hu, rfl⟩
    obtain ⟨_, z, huz, hzC⟩ := mem_coverL1_iff.mp hu; rw [commonSinkPathTwo_adj] at huz
    have hz_or : z.val = (if ay then 1 else 0) ∨ z.val = (if ax then m + n else m + 1 + n) := by
      by_contra hnot; rw [not_or] at hnot; exact hzC hnot
    rcases hz_or with hzy | hzx
    · cases ay
      · simp only [Bool.false_eq_true, ↓reduceIte] at hzy; omega
      · simp only [↓reduceIte] at hzy
        have hu0 : u = yArm m n ⟨0, by omega⟩ := Fin.ext (by dsimp [yArm]; omega)
        rw [SetLike.mem_coe, hu0]
        exact Ideal.mem_sup_left (Ideal.mem_sup_left
          (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span rfl))))
    · cases ax
      · simp only [Bool.false_eq_true, ↓reduceIte] at hzx; omega
      · simp only [↓reduceIte] at hzx
        have hu0 : u = xArm m n ⟨0, by omega⟩ := Fin.ext (by dsimp [xArm]; omega)
        rw [SetLike.mem_coe, hu0]
        exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span rfl)))
  · rw [Ideal.span_le]; rintro _ ⟨u, hu, rfl⟩
    obtain ⟨_, _, z, hzu, hzC⟩ := mem_coverL2_iff.mp hu; rw [commonSinkPathTwo_adj] at hzu
    have hz_or : z.val = (if ay then 1 else 0) ∨ z.val = (if ax then m + n else m + 1 + n) := by
      by_contra hnot; rw [not_or] at hnot; exact hzC hnot
    rcases hz_or with hzy | hzx
    · cases ay
      · simp only [Bool.false_eq_true, ↓reduceIte] at hzy
        have hu1 : u = yArm m n ⟨1, by omega⟩ := Fin.ext (by dsimp [yArm]; omega)
        rw [SetLike.mem_coe, hu1]
        exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span rfl)))
      · simp only [↓reduceIte] at hzy
        have hu2 : u = yArm m n ⟨2, by omega⟩ := Fin.ext (by dsimp [yArm]; omega)
        rw [SetLike.mem_coe, hu2]
        exact Ideal.mem_sup_left (Ideal.mem_sup_left
          (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl))))
    · cases ax
      · simp only [Bool.false_eq_true, ↓reduceIte] at hzx
        have hu1 : u = xArm m n ⟨1, by omega⟩ := Fin.ext (by dsimp [xArm]; omega)
        rw [SetLike.mem_coe, hu1]
        exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span rfl))
      · simp only [↓reduceIte] at hzx
        have hu2 : u = xArm m n ⟨2, by omega⟩ := Fin.ext (by dsimp [xArm]; omega)
        rw [SetLike.mem_coe, hu2]
        exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  · rw [Ideal.span_le]; rintro _ ⟨u, v, huv, hu23, _, rfl⟩
    have huC : u ∈ C := hu23.elim (coverL2_subset D C ·) (coverL3_subset D C ·)
    have hu_nL1 : u ∉ coverL1 D C := (coverL2_union_coverL3_eq D C ▸ hu23).2
    rw [commonSinkPathTwo_adj] at huv
    rcases huv with ⟨hum, huv1⟩ | ⟨hvm, hvu1⟩
    · by_cases hum' : u.val = m
      · have hu_eq : u = zOneVertexTwo m n := Fin.ext (by rw [val_zOneVertexTwo]; exact hum')
        have hv_eq : v = sinkVertexTwo m n := Fin.ext (by rw [val_sinkVertexTwo]; omega)
        rw [SetLike.mem_coe, hu_eq, hv_eq, hwz₂, pow_one]
        exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl))
      · have hu_eq : u = yArm m n ⟨u.val, by omega⟩ := Fin.ext rfl
        have hv_eq : v = yArm m n ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp [yArm]; omega)
        have hmem_tail : ∀ r : ℕ, r ≤ u.val →
            MvPolynomial.X u * MvPolynomial.X v ^ w v ∈ armTail R w (yArm m n) r := fun r hr ↦ by
          rw [hu_eq, hv_eq]
          exact (le_armTail R w (yArm m n) ⟨u.val, by omega⟩ hr) (Ideal.subset_span rfl)
        rw [SetLike.mem_coe]
        cases ay
        · have hu1 : 1 ≤ u.val := by
            have h0 : u.val ≠ 0 := by simpa only [Bool.false_eq_true, ↓reduceIte] using huC.1
            omega
          exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (hmem_tail 1 hu1)))
        · have hu2 : 2 ≤ u.val := by
            have hne1 : u.val ≠ 1 := by simpa only [↓reduceIte] using huC.1
            have hne0 : u.val ≠ 0 := fun h0 ↦ hu_nL1 (mem_coverL1_iff.mpr
              ⟨huC, ⟨1, by omega⟩, by rw [commonSinkPathTwo_adj]; dsimp; omega,
                fun h1 ↦ by exact h1.1 rfl⟩)
            omega
          exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (hmem_tail 2 hu2)))
    · let j : ℕ := m + 1 + n - u.val
      have hj_lt : j < n := by omega
      have hu_eq : u = xArm m n ⟨j, by omega⟩ := Fin.ext (by dsimp [xArm, j]; omega)
      have hv_eq : v = xArm m n ⟨j + 1, by omega⟩ := Fin.ext (by dsimp [xArm, j]; omega)
      have hmem_tail : ∀ r : ℕ, r ≤ j →
          MvPolynomial.X u * MvPolynomial.X v ^ w v ∈ armTail R w (xArm m n) r := fun r hr ↦ by
        rw [hu_eq, hv_eq]
        exact (le_armTail R w (xArm m n) ⟨j, hj_lt⟩ hr) (Ideal.subset_span rfl)
      rw [SetLike.mem_coe]
      cases ax
      · have hj1 : 1 ≤ j := by
          have h0 : u.val ≠ m + 1 + n := by simpa only [Bool.false_eq_true, ↓reduceIte] using huC.2
          omega
        exact Ideal.mem_sup_right (Ideal.mem_sup_right (hmem_tail 1 hj1))
      · have hj2 : 2 ≤ j := by
          have hne1 : u.val ≠ m + n := by simpa only [↓reduceIte] using huC.2
          have hne0 : u.val ≠ m + 1 + n := fun h0 ↦ hu_nL1 (mem_coverL1_iff.mpr
            ⟨huC, ⟨m + n, by omega⟩, by rw [commonSinkPathTwo_adj]; dsimp; omega,
              fun h1 ↦ by exact h1.2 rfl⟩)
          omega
        exact Ideal.mem_sup_right (Ideal.mem_sup_right (hmem_tail 2 hj2))

/-- Base-case equality of symbolic and ordinary powers for `commonSinkPathTwo m n` (`2 ≤ m`,
`2 ≤ n`) when the middle bridge vertices `z₁` and `z₂` carry weight `1` and every non-source
vertex on both arms carries weight at least `2`. -/
theorem assocSymbolicPow_commonSinkPathTwo_base_eq_pow (R : Type*) [CommRing R] [IsDomain R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {w : Fin (m + 2 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathTwo m n) w)
    (hwz₁ : w (zOneVertexTwo m n) = 1) (hwz₂ : w (sinkVertexTwo m n) = 1)
    (hwY : ∀ i : Fin m, 0 < i.val → 2 ≤ w (yVertexTwo m n i))
    (hwX : ∀ j : Fin n, 0 < j.val → 2 ≤ w (xVertexTwo m n j)) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w) s =
      MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w ^ s := by
  let D := commonSinkPathTwo m n
  let I := MvPolynomial.weightedEdgeIdeal R D w
  let B : Ideal (MvPolynomial (Fin (m + 2 + n)) R) :=
    Ideal.span {MvPolynomial.X (zOneVertexTwo m n) * MvPolynomial.X (sinkVertexTwo m n)}
  let Jy := armJ R w hm (yArm m n); let Ky := armK R w hm (yArm m n)
  let Jx := armJ R w hn (xArm m n); let Kx := armK R w hn (xArm m n)
  let Dy := armTail R w (yArm m n) 0; let Dx := armTail R w (xArm m n) 0
  have hy_inj : Function.Injective (yArm m n) := fun _ _ h ↦
    Fin.ext (by simpa [yArm] using congrArg Fin.val h)
  have hx_inj : Function.Injective (xArm m n) := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [xArm] at this; omega)
  have hy_last : yArm m n ⟨m, by omega⟩ = zOneVertexTwo m n :=
    Fin.ext (by rw [val_zOneVertexTwo]; rfl)
  have hx_last : xArm m n ⟨n, by omega⟩ = sinkVertexTwo m n :=
    Fin.ext (by rw [val_sinkVertexTwo]; dsimp [xArm]; omega)
  have hyz₂ : ∀ i : Fin (m + 1), yArm m n i ≠ sinkVertexTwo m n := fun i h ↦ by
    have := congrArg Fin.val h; rw [val_sinkVertexTwo] at this; dsimp [yArm] at this; omega
  have hxz₁ : ∀ j : Fin (n + 1), xArm m n j ≠ zOneVertexTwo m n := fun j h ↦ by
    have := congrArg Fin.val h; rw [val_zOneVertexTwo] at this; dsimp [xArm] at this; omega
  have hyx_ne : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), yArm m n i ≠ xArm m n j := fun i j h ↦ by
    have := congrArg Fin.val h; dsimp [yArm, xArm] at this; omega
  have hwY_arm : ∀ i : Fin (m + 1), 0 < i.val → i.val < m → 2 ≤ w (yArm m n i) := fun i h1 h2 ↦ by
    have heq : yArm m n i = yVertexTwo m n ⟨i.val, h2⟩ := Fin.ext (by rw [val_yVertexTwo]; rfl)
    rw [heq]; exact hwY ⟨i.val, h2⟩ h1
  have hwX_arm : ∀ j : Fin (n + 1), 0 < j.val → j.val < n → 2 ≤ w (xArm m n j) := fun j h1 h2 ↦ by
    have heq : xArm m n j = xVertexTwo m n ⟨j.val, h2⟩ := Fin.ext (by rw [val_xVertexTwo]; rfl)
    rw [heq]; exact hwX ⟨j.val, h2⟩ h1
  have hsym_le_ab : ∀ ay ax : Bool,
      assocSymbolicPow I s ≤
        ((if ay then Ky else Jy) ⊔ B ⊔ (if ax then Kx else Jx)) ^ s := fun ay ax ↦ by
    have hstr := isStrongVertexCover_baseCover hm hn hwY hwX ay ax
    obtain ⟨Cmax, hsub, hCmax⟩ := hstr.exists_subset_isMaximalStrongVertexCover
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD s]
    exact (iInf₂_le Cmax hCmax).trans (Ideal.pow_right_mono
      ((coverSubIdeal_anti R D w hsub).trans
        (coverSubIdeal_baseCover_le R hm hn hD hwz₂ ay ax hstr.isVertexCover)) s)
  have hvan_Jx : ∀ i : Fin (m + 1), VanishesAt (yArm m n i) Jx := fun i ↦
    (VanishesAt.varPow (hyx_ne i ⟨1, by omega⟩).symm _).sup
      (vanishesAt_armTail R w fun j _ ↦ (hyx_ne i j).symm)
  have hvan_Kx : ∀ i : Fin (m + 1), VanishesAt (yArm m n i) Kx := fun i ↦ by
    have h0 : VanishesAt (yArm m n i)
        (Ideal.span (Set.singleton (MvPolynomial.X (xArm m n ⟨0, by omega⟩) :
          MvPolynomial (Fin (m + 2 + n)) R))) := by
      have := VanishesAt.varPow (R := R) (hyx_ne i ⟨0, by omega⟩).symm 1
      rwa [pow_one] at this
    exact (h0.sup (VanishesAt.varPow (hyx_ne i ⟨2, by omega⟩).symm _)).sup
      (vanishesAt_armTail R w fun j _ ↦ (hyx_ne i j).symm)
  have hvan_Dy : ∀ j : Fin (n + 1), VanishesAt (xArm m n j) Dy := fun j ↦
    vanishesAt_armTail R w fun i _ ↦ hyx_ne i j
  have hjump_Jx : HasStepTwoJump R (sinkVertexTwo m n) Jx :=
    hx_last ▸ hasStepTwoJump_armJ hn hx_inj (hx_last.symm ▸ hwz₂) hwX_arm
  have hjump_Kx : HasStepTwoJump R (sinkVertexTwo m n) Kx :=
    hx_last ▸ hasStepTwoJump_armK hn hx_inj (hx_last.symm ▸ hwz₂) hwX_arm
  have hjump_Dy : HasStepTwoJump R (zOneVertexTwo m n) Dy := by
    have h0 : HasStepTwoJump R (yArm m n ⟨m, by omega⟩) (⊥ ⊔ Dy) := by
      have hbot : (⊥ : Ideal (MvPolynomial (Fin (m + 2 + n)) R)) =
          Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : R)) '' ∅) := by simp
      rw [hbot]
      exact hasStepTwoJump_arm_sup hm hy_inj (hy_last.symm ▸ hwz₁) hwY_arm (by omega)
        fun _ h ↦ h.elim
    rw [bot_sup_eq, hy_last] at h0; exact h0
  have hstep1a : assocSymbolicPow I s ≤ (Dy ⊔ B ⊔ Jx) ^ s := by
    have helim := arm_elim_of_stepTwoJump hm hy_inj hyz₂ (hy_last.symm ▸ hwz₁) hwY_arm hvan_Jx
      hjump_Jx s
    rw [hy_last] at helim
    exact (le_inf (hsym_le_ab false false) (hsym_le_ab true false)).trans helim
  have hstep1b : assocSymbolicPow I s ≤ (Dy ⊔ B ⊔ Kx) ^ s := by
    have helim := arm_elim_of_stepTwoJump hm hy_inj hyz₂ (hy_last.symm ▸ hwz₁) hwY_arm hvan_Kx
      hjump_Kx s
    rw [hy_last] at helim
    exact (le_inf (hsym_le_ab false true) (hsym_le_ab true true)).trans helim
  have hB_comm : Ideal.span
      {(MvPolynomial.X (xArm m n ⟨n, by omega⟩) : MvPolynomial (Fin (m + 2 + n)) R) *
        MvPolynomial.X (zOneVertexTwo m n)} = B := by rw [hx_last, mul_comm]
  have hstep2 : assocSymbolicPow I s ≤ (Dx ⊔ B ⊔ Dy) ^ s := by
    have hle1 : Dy ⊔ B ⊔ Jx = Jx ⊔ B ⊔ Dy := by
      rw [sup_assoc, sup_comm B Jx, ← sup_assoc, sup_comm Dy Jx, sup_assoc, sup_comm Dy B,
        ← sup_assoc]
    have hle2 : Dy ⊔ B ⊔ Kx = Kx ⊔ B ⊔ Dy := by
      rw [sup_assoc, sup_comm B Kx, ← sup_assoc, sup_comm Dy Kx, sup_assoc, sup_comm Dy B,
        ← sup_assoc]
    have helim := arm_elim_of_stepTwoJump hn hx_inj hxz₁ (hx_last.symm ▸ hwz₂) hwX_arm hvan_Dy
      hjump_Dy s
    rw [hB_comm] at helim
    exact (le_inf (hle1 ▸ hstep1a) (hle2 ▸ hstep1b)).trans helim
  have hI_eq : Dx ⊔ B ⊔ Dy ≤ I := by
    refine sup_le (sup_le (iSup₂_le fun j _ ↦ ?_) ?_) (iSup₂_le fun i _ ↦ ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact MvPolynomial.weightedEdgeMonomial_def R w _ _ ▸
        MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w
          (by rw [commonSinkPathTwo_adj]; dsimp [xArm]; omega)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have hB_mem : MvPolynomial.X (zOneVertexTwo m n) *
          MvPolynomial.X (sinkVertexTwo m n) ^ w (sinkVertexTwo m n) ∈ I :=
        MvPolynomial.weightedEdgeMonomial_def R w _ _ ▸
          MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w
            (by rw [commonSinkPathTwo_adj, val_zOneVertexTwo, val_sinkVertexTwo]; omega)
      rwa [hwz₂, pow_one] at hB_mem
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact MvPolynomial.weightedEdgeMonomial_def R w _ _ ▸
        MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w
          (by rw [commonSinkPathTwo_adj]; dsimp [yArm]; omega)
  exact le_antisymm (hstep2.trans (Ideal.pow_right_mono hI_eq s)) (pow_le_assocSymbolicPow I s)

end ArmElimination

end Papers.arxiv_2205_03765
