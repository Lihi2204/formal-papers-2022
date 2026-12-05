module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Albin Mathew, Germina K A,
   Thomas Zaslavsky, "Vector Valued Switching in Signed Graphs", arXiv:2208.00149,
   https://arxiv.org/abs/2208.00149. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00149.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Vector Valued Switching and Elementary Properties of Balancing Dimensions

This module proves the foundational switching laws, the incidence-matrix construction establishing
existence of `bdim` and `sbdim`, and the elementary properties of balancing and strong balancing
dimensions from *Vector Valued Switching in Signed Graphs* (`arXiv:2208.00149`), all under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2208_00149

open SimpleGraph
open SimpleGraph.SignedGraph

/-! ### 1. Balance, Isolated Zero Values, and Vector Switching Laws -/

section BalanceAndSwitching

variable {V : Type*}

private theorem units_val_mul_self (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide
private theorem walkSign_copy (S : SignedGraph V) {u v u' v' : V} (p : S.ground.Walk u v)
    (hu : u = u') (hv : v = v') : walkSign S (p.copy hu hv) = walkSign S p := by
  subst hu; subst hv; rfl
private theorem walkSign_eq_one_of_isAllPos {S : SignedGraph V} (h : IsAllPos S) :
    ∀ {u v : V} (p : S.ground.Walk u v), walkSign S p = 1
  | _, _, .nil => walkSign_nil S _
  | _, _, .cons hadj p => by
    rw [walkSign_cons, (isAllPos_iff S).mp h hadj, walkSign_eq_one_of_isAllPos h p, mul_one]
private theorem exists_closed_subwalk_of_not_isPath {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), ¬ p.IsPath →
      ∃ (x : V) (p₁ : G.Walk u x) (c : G.Walk x x) (p₂ : G.Walk x v),
        ¬ c.Nil ∧ p = p₁.append (c.append p₂)
  | _, _, .nil, hp => absurd Walk.IsPath.nil hp
  | u, _, .cons h q, hp => by
    classical
    by_cases hu : u ∈ q.support
    · exact ⟨u, .nil, .cons h (q.takeUntil u hu), q.dropUntil u hu, by simp,
        by simp [Walk.take_spec]⟩
    · obtain ⟨x, p₁, c, p₂, hc, rfl⟩ :=
        exists_closed_subwalk_of_not_isPath q fun hqp ↦ hp (Walk.IsPath.cons hqp hu)
      exact ⟨x, .cons h p₁, c, p₂, hc, rfl⟩

private theorem walkSign_closed_eq_one_of_isBalanced (S : SignedGraph V) (hbal : IsBalanced S) :
    ∀ n : ℕ, ∀ {u : V} (w : S.ground.Walk u u), w.length = n → walkSign S w = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hw
    cases w with
    | nil => exact walkSign_nil S u
    | @cons _ v _ h p =>
      classical
      by_cases hp : p.IsPath
      · cases p with
        | nil => exact absurd rfl (S.ground.ne_of_adj h)
        | @cons _ x _ h₁ q =>
          cases q with
          | nil =>
            rw [walkSign_cons, walkSign_cons, walkSign_nil, mul_one, S.edgeSign_symm h₁]
            exact Int.units_mul_self _
          | @cons _ y _ h₂ r =>
            have hnodup := hp.support_nodup
            have hnotmem : s(u, v) ∉ (Walk.cons h₁ (Walk.cons h₂ r)).edges := by
              rw [Walk.edges_cons, List.mem_cons, not_or]
              refine ⟨fun heq ↦ ?_, fun hmem ↦ (List.nodup_cons.mp hnodup).1
                (Walk.snd_mem_support_of_mem_edges _ hmem)⟩
              rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨hux, _⟩
              · exact S.ground.ne_of_adj h huv
              · subst hux
                exact (List.nodup_cons.mp (by simpa [Walk.support_cons] using hnodup.of_cons)).1
                  (Walk.end_mem_support r)
            have htrail : (Walk.cons h (Walk.cons h₁ (Walk.cons h₂ r))).IsTrail :=
              ⟨by rw [Walk.edges_cons, List.nodup_cons]; exact ⟨hnotmem, hp.isTrail.edges_nodup⟩⟩
            exact (isBalanced_def S).mp hbal _
              ⟨⟨htrail, by simp⟩, by simpa [Walk.support_cons] using hnodup⟩
      · obtain ⟨x, p₁, c, p₂, hc, rfl⟩ := exists_closed_subwalk_of_not_isPath p hp
        have hc_pos : 0 < c.length := by
          cases c with | nil => exact absurd .nil hc | cons _ _ => simp
        have hlen_c : c.length < n := by
          rw [← hw]; simp only [Walk.length_cons, Walk.length_append]; omega
        let w' : S.ground.Walk u u := Walk.cons h (p₁.append p₂)
        have hlen_w' : w'.length < n := by
          rw [← hw]; simp only [w', Walk.length_cons, Walk.length_append]; omega
        rw [walkSign_cons, walkSign_append, walkSign_append, ih c.length hlen_c c rfl, one_mul]
        simpa [w', walkSign_cons, walkSign_append] using ih w'.length hlen_w' w' rfl

/-- A signed graph is balanced iff it switches to the all-positive signed graph via `V → ℤˣ`. -/
theorem thm1_isBalanced_iff (S : SignedGraph V) :
    IsBalanced S ↔ ∃ η : V → ℤˣ, S.switchBy η = S.ground.toAllPos := by
  constructor
  · intro hbal
    classical
    let rep : S.ground.ConnectedComponent → V := fun c ↦ Classical.choose c.exists_rep
    have hreach : ∀ v : V, S.ground.Reachable (rep (S.ground.connectedComponentMk v)) v :=
      fun v ↦ ConnectedComponent.exact
        (Classical.choose_spec (S.ground.connectedComponentMk v).exists_rep)
    let walkFromBase : ∀ v : V, S.ground.Walk (rep (S.ground.connectedComponentMk v)) v :=
      fun v ↦ (hreach v).some
    let η : V → ℤˣ := fun v ↦ walkSign S (walkFromBase v)
    refine ⟨η, ext_edgeSign rfl fun u v (h : S.ground.Adj u v) _ ↦ ?_⟩
    have hc : S.ground.connectedComponentMk u = S.ground.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable h)
    let pv' := (walkFromBase v).copy (congrArg rep hc.symm) rfl
    let closed := (walkFromBase u).append ((Walk.cons h Walk.nil).append pv'.reverse)
    have hclosed := walkSign_closed_eq_one_of_isBalanced S hbal closed.length closed rfl
    have hcalc : walkSign S closed = η u * S.edgeSign h * η v := by
      simp only [closed, pv', walkSign_append, walkSign_cons, walkSign_nil, walkSign_reverse,
        mul_one, walkSign_copy S (walkFromBase v) _ rfl, η, mul_assoc]
    calc (S.switchBy η).edgeSign h = η u * S.edgeSign h * η v := S.edgeSign_switchBy η h
      _ = 1 := hcalc.symm.trans hclosed
      _ = S.ground.toAllPos.edgeSign h := (edgeSign_toAllPos S.ground h).symm
  · rintro ⟨η, hη⟩
    refine (isBalanced_def S).mpr fun v c _ ↦ ?_
    rw [← walkSign_switchBy_closed S η c]
    exact walkSign_eq_one_of_isAllPos ((isAllPos_def _).mpr hη) c

private theorem neg_switchBy (S : SignedGraph V) (η : V → ℤˣ) :
    -(S.switchBy η) = (-S).switchBy η :=
  ext_edgeSign rfl fun u v (h : S.ground.Adj u v) _ ↦ by
    calc (-(S.switchBy η)).edgeSign h = -(S.switchBy η).edgeSign h := edgeSign_neg (S.switchBy η) h
      _ = -(η u * S.edgeSign h * η v) := by rw [S.edgeSign_switchBy η h]
      _ = η u * (-S).edgeSign h * η v := by rw [S.edgeSign_neg h]; simp [mul_assoc]
      _ = ((-S).switchBy η).edgeSign h := ((-S).edgeSign_switchBy η h).symm

/-- A signed graph is antibalanced iff it switches to the all-negative signed graph. -/
theorem isAntibalanced_iff_exists_switchBy_toAllNeg (S : SignedGraph V) :
    IsAntibalanced S ↔ ∃ η : V → ℤˣ, S.switchBy η = S.ground.toAllNeg := by
  rw [isAntibalanced_def, thm1_isBalanced_iff]
  exact ⟨fun ⟨η, hη⟩ ↦ ⟨η, neg_injective (by rw [neg_switchBy, hη, ground_neg, neg_toAllNeg])⟩,
    fun ⟨η, hη⟩ ↦ ⟨η, by rw [← neg_switchBy, hη, neg_toAllNeg, ground_neg]⟩⟩

/-- If a `k`-switching function assigns the zero vector to `v`, then `v` is isolated. -/
theorem rmk_zero {S : SignedGraph V} {k : ℕ} {ζ : V → Fin k → ℤ}
    (hζ : IsKSwitching S k ζ) {v : V} (hv : ζ v = 0) : ∀ u, ¬ S.ground.Adj v u := fun u hadj ↦ by
  have hne := ((isKSwitching_def S k ζ).mp hζ).2 hadj
  rw [hv, dotProd_zero_left] at hne; exact hne rfl

/-- Pointwise scalar product of a `1`-switching function `η` with a `k`-switching function `ζ`. -/
def switchProd {k : ℕ} (η : V → Fin 1 → ℤ) (ζ : V → Fin k → ℤ) : V → Fin k → ℤ :=
  fun v i ↦ η v 0 * ζ v i
theorem switchProd_def {k : ℕ} (η : V → Fin 1 → ℤ) (ζ : V → Fin k → ℤ) :
    switchProd η ζ = fun v i ↦ η v 0 * ζ v i := by rfl
@[simp] theorem switchProd_apply {k : ℕ} (η : V → Fin 1 → ℤ) (ζ : V → Fin k → ℤ) (v : V)
    (i : Fin k) : switchProd η ζ v i = η v 0 * ζ v i := by rfl

private theorem dotProd_fin_one (a b : Fin 1 → ℤ) : dotProd a b = a 0 * b 0 := by simp [dotProd_def]
private theorem dotProd_switchProd {k : ℕ} (η : V → Fin 1 → ℤ) (ζ : V → Fin k → ℤ) (u v : V) :
    dotProd (switchProd η ζ u) (switchProd η ζ v) = dotProd (η u) (η v) * dotProd (ζ u) (ζ v) := by
  rw [dotProd_fin_one, dotProd_def, dotProd_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [switchProd_apply]; ring

/-- Vector switchings commute with each other. -/
theorem switchByVec_comm (S : SignedGraph V) {k k' : ℕ}
    (ζ : V → Fin k → ℤ) (ζ' : V → Fin k' → ℤ) :
    switchByVec (switchByVec S ζ) ζ' = switchByVec (switchByVec S ζ') ζ :=
  ext_edgeSign rfl fun _ _ (_ : S.ground.Adj _ _) _ ↦ mul_right_comm _ _ _

/-- The pointwise product of a `1`-switching and a `k`-switching is a `k`-switching. -/
theorem isKSwitching_prod {S : SignedGraph V} {k : ℕ} {η : V → Fin 1 → ℤ} {ζ : V → Fin k → ℤ}
    (hη : IsKSwitching S 1 η) (hζ : IsKSwitching S k ζ) : IsKSwitching S k (switchProd η ζ) := by
  rw [isKSwitching_def] at hη hζ ⊢
  exact ⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦
      isOmegaCoord_mul ((isOmegaVec_def _).mp (hη.1 v) 0) ((isOmegaVec_def _).mp (hζ.1 v) i),
    fun _ _ hadj ↦ by rw [dotProd_switchProd]; exact mul_ne_zero (hη.2 hadj) (hζ.2 hadj)⟩

/-- Switching by `ηζ` equals switching first by `η` and then by `ζ`. -/
theorem switchByVec_prod_left {S : SignedGraph V} {k : ℕ} {η : V → Fin 1 → ℤ}
    {ζ : V → Fin k → ℤ} (hη : IsKSwitching S 1 η) (hζ : IsKSwitching S k ζ) :
    switchByVec S (switchProd η ζ) = switchByVec (switchByVec S η) ζ := by
  rw [isKSwitching_def] at hη hζ
  exact ext_edgeSign rfl fun u v (h : S.ground.Adj u v) _ ↦ by
    change S.edgeSign h * signUnit (dotProd (switchProd η ζ u) (switchProd η ζ v)) =
      S.edgeSign h * signUnit (dotProd (η u) (η v)) * signUnit (dotProd (ζ u) (ζ v))
    rw [dotProd_switchProd, signUnit_mul (hη.2 h) (hζ.2 h), mul_assoc]
/-- Switching by `ηζ` equals switching first by `ζ` and then by `η`. -/
theorem switchByVec_prod_right {S : SignedGraph V} {k : ℕ} {η : V → Fin 1 → ℤ}
    {ζ : V → Fin k → ℤ} (hη : IsKSwitching S 1 η) (hζ : IsKSwitching S k ζ) :
    switchByVec S (switchProd η ζ) = switchByVec (switchByVec S ζ) η := by
  rw [switchByVec_prod_left hη hζ, switchByVec_comm]
/-- Switching by `ηζ` agrees with sequential switching by `η` and `ζ` in either order. -/
theorem switchByVec_prod {S : SignedGraph V} {k : ℕ} {η : V → Fin 1 → ℤ} {ζ : V → Fin k → ℤ}
    (hη : IsKSwitching S 1 η) (hζ : IsKSwitching S k ζ) :
    switchByVec S (switchProd η ζ) = switchByVec (switchByVec S η) ζ ∧
      switchByVec S (switchProd η ζ) = switchByVec (switchByVec S ζ) η :=
  ⟨switchByVec_prod_left hη hζ, switchByVec_prod_right hη hζ⟩

/-- Negating a `k`-switching function yields a `k`-switching function. -/
theorem isKSwitching_neg {S : SignedGraph V} {k : ℕ} {ζ : V → Fin k → ℤ}
    (hζ : IsKSwitching S k ζ) : IsKSwitching S k (-ζ) := by
  rw [isKSwitching_def] at hζ ⊢
  exact ⟨fun v ↦ by simpa [Pi.neg_apply] using isOmegaVec_neg_iff.mpr (hζ.1 v),
    fun _ _ hadj ↦ by simpa [Pi.neg_apply] using hζ.2 hadj⟩
/-- Negating a switching function does not change the switched signed graph. -/
theorem switchByVec_neg (S : SignedGraph V) {k : ℕ} (ζ : V → Fin k → ℤ) :
    switchByVec S (-ζ) = switchByVec S ζ :=
  ext_edgeSign rfl fun u v (h : S.ground.Adj u v) _ ↦ by
    change S.edgeSign h * signUnit (dotProd ((-ζ) u) ((-ζ) v)) =
      S.edgeSign h * signUnit (dotProd (ζ u) (ζ v))
    simp [Pi.neg_apply]
/-- Switching twice by the same vector switching function restores the original signed graph. -/
theorem switchByVec_self (S : SignedGraph V) {k : ℕ} (ζ : V → Fin k → ℤ) :
    switchByVec (switchByVec S ζ) ζ = S :=
  ext_edgeSign rfl fun u v (h : S.ground.Adj u v) _ ↦ by
    change S.edgeSign h * signUnit (dotProd (ζ u) (ζ v)) * signUnit (dotProd (ζ u) (ζ v)) = _
    rw [mul_assoc, Int.units_mul_self, mul_one]
/-- Negation of signed graphs commutes with vector switching. -/
theorem neg_switchByVec (S : SignedGraph V) {k : ℕ} (ζ : V → Fin k → ℤ) :
    -(switchByVec S ζ) = switchByVec (-S) ζ :=
  ext_edgeSign rfl fun u v (h : S.ground.Adj u v) _ ↦ by
    calc (-(switchByVec S ζ)).edgeSign h = -(switchByVec S ζ).edgeSign h :=
          edgeSign_neg (switchByVec S ζ) h
      _ = -(S.edgeSign h * signUnit (dotProd (ζ u) (ζ v))) := rfl
      _ = (-S).edgeSign h * signUnit (dotProd (ζ u) (ζ v)) := by rw [S.edgeSign_neg h, neg_mul]
      _ = (switchByVec (-S) ζ).edgeSign h := rfl

/-- Combined algebraic laws of vector valued switching. -/
theorem thm2 (S : SignedGraph V) {k k' : ℕ}
    {ζ : V → Fin k → ℤ} {ζ' : V → Fin k' → ℤ} {η : V → Fin 1 → ℤ}
    (hζ : IsKSwitching S k ζ) (hη : IsKSwitching S 1 η) :
    switchByVec (switchByVec S ζ) ζ' = switchByVec (switchByVec S ζ') ζ ∧
      switchByVec S (switchProd η ζ) = switchByVec (switchByVec S η) ζ ∧
      switchByVec S (switchProd η ζ) = switchByVec (switchByVec S ζ) η ∧
      switchByVec S (-ζ) = switchByVec S ζ ∧
      switchByVec (switchByVec S ζ) ζ = S ∧
      -(switchByVec S ζ) = switchByVec (-S) ζ :=
  ⟨switchByVec_comm S ζ ζ', switchByVec_prod_left hη hζ, switchByVec_prod_right hη hζ,
    switchByVec_neg S ζ, switchByVec_self S ζ, neg_switchByVec S ζ⟩

/-- Every ordinary switching function `η : V → ℤˣ` induces a `1`-switching function. -/
theorem isKSwitching_of_units (S : SignedGraph V) (η : V → ℤˣ) :
    IsKSwitching S 1 (fun v _ ↦ (η v : ℤ)) :=
  (isKSwitching_def _ _ _).mpr ⟨fun v ↦ (isOmegaVec_def _).mpr fun _ ↦ isOmegaCoord_units_coe (η v),
    fun u v _ ↦ by rw [dotProd_fin_one]; exact mul_ne_zero (Units.ne_zero (η u)) (Units.ne_zero _)⟩
/-- Ordinary switching agrees with `1`-switching via the embedding `ℤˣ → Fin 1 → ℤ`. -/
theorem switchBy_eq_switchByVec (S : SignedGraph V) (η : V → ℤˣ) :
    S.switchBy η = switchByVec S (fun v (_ : Fin 1) ↦ (η v : ℤ)) :=
  ext_edgeSign rfl fun u v (h : S.ground.Adj u v) _ ↦ by
    have hcoe : (η u : ℤ) * (η v : ℤ) = ((η u * η v : ℤˣ) : ℤ) := rfl
    calc (S.switchBy η).edgeSign h = η u * S.edgeSign h * η v := S.edgeSign_switchBy η h
      _ = S.edgeSign h * (η u * η v) := by ac_rfl
      _ = S.edgeSign h * signUnit ((η u : ℤ) * (η v : ℤ)) := by rw [hcoe, signUnit_units_coe]
      _ = (switchByVec S (fun v (_ : Fin 1) ↦ (η v : ℤ))).edgeSign h := by
        rw [edgeSign_switchByVec, dotProd_fin_one]

end BalanceAndSwitching

/-! ### 2. Monotonicity in Dimension, Incidence Construction, and `sInf` API -/

section IncidenceAndSInf

variable {V : Type*}

private def padZero (j k : ℕ) (u : Fin j → ℤ) : Fin k → ℤ :=
  fun i ↦ if hi : i.1 < j then u ⟨i.1, hi⟩ else 0
private theorem padZero_castLE {j k : ℕ} (hjk : j ≤ k) (u : Fin j → ℤ) (i : Fin j) :
    padZero j k u (Fin.castLE hjk i) = u i := by simp [padZero, i.2]
private theorem isOmegaVec_padZero {j k : ℕ} {u : Fin j → ℤ} (hu : IsOmegaVec u) :
    IsOmegaVec (padZero j k u) := by
  rw [isOmegaVec_def] at hu ⊢; intro i; by_cases hi : i.1 < j <;> simp [padZero, hi, hu]
private theorem dotProd_padZero {j k : ℕ} (hjk : j ≤ k) (u v : Fin j → ℤ) :
    dotProd (padZero j k u) (padZero j k v) = dotProd u v := by
  rw [dotProd_def, dotProd_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hjk)))]
  · rw [Finset.sum_image (Fin.castLE_injective hjk).injOn]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [padZero_castLE, padZero_castLE]
  · intro i _ hi
    have hnotlt : ¬ i.1 < j := fun hlt ↦
      hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padZero, hnotlt]
private theorem padZero_injective {j k : ℕ} (hjk : j ≤ k) : Function.Injective (padZero j k) := by
  intro u v huv; funext i; simpa [padZero_castLE] using congrFun huv (Fin.castLE hjk i)

/-- Padding with zeros preserves existence of a `k`-positive switching function. -/
theorem HasKPositive.mono {S : SignedGraph V} {j k : ℕ} (hjk : j ≤ k)
    (h : HasKPositive S j) : HasKPositive S k := by
  rcases (hasKPositive_def _ _).mp h with ⟨ζ, hζ⟩
  rw [isKPositive_iff] at hζ
  exact (hasKPositive_def _ _).mpr ⟨fun v ↦ padZero j k (ζ v), (isKPositive_iff _ _ _).mpr
    ⟨fun v ↦ isOmegaVec_padZero (hζ.1 v), fun _ _ hadj ↦ by
      rw [dotProd_padZero hjk]; exact hζ.2 hadj⟩⟩

/-- Padding with zeros preserves existence of a strongly `k`-positive switching function. -/
theorem HasStrongKPositive.mono {S : SignedGraph V} {j k : ℕ} (hjk : j ≤ k)
    (h : HasStrongKPositive S j) : HasStrongKPositive S k := by
  rcases (hasStrongKPositive_def _ _).mp h with ⟨ζ, hζ⟩
  rw [isStrongKPositive_def, isKPositive_iff] at hζ
  exact (hasStrongKPositive_def _ _).mpr ⟨fun v ↦ padZero j k (ζ v),
    (isStrongKPositive_def _ _ _).mpr ⟨(isKPositive_iff _ _ _).mpr
      ⟨fun v ↦ isOmegaVec_padZero (hζ.1.1 v),
        fun _ _ hadj ↦ by rw [dotProd_padZero hjk]; exact hζ.1.2 hadj⟩,
      (padZero_injective hjk).comp hζ.2⟩⟩

/-- Entry of the signed incidence matrix of `-Σ` at vertex `v` and edge `e`. -/
noncomputable def incidenceEntry (S : SignedGraph V) (v : V) (e : S.ground.edgeSet) : ℤ := by
  classical
  exact if v = (Quot.out e.1).1 then 1 else if v = (Quot.out e.1).2 then (S.sign e : ℤ) else 0
theorem incidenceEntry_def (S : SignedGraph V) (v : V) (e : S.ground.edgeSet) :
    incidenceEntry S v e = by
      classical
      exact if v = (Quot.out e.1).1 then 1
        else if v = (Quot.out e.1).2 then (S.sign e : ℤ) else 0 := by rfl
private theorem incidenceEntry_isOmegaCoord (S : SignedGraph V) (v : V) (e : S.ground.edgeSet) :
    IsOmegaCoord (incidenceEntry S v e) := by
  classical
  simp only [incidenceEntry]; split_ifs <;>
    first | exact isOmegaCoord_one | exact isOmegaCoord_units_coe _ | exact isOmegaCoord_zero
private theorem incidenceEntry_mul_of_ne (S : SignedGraph V) {u v : V} (huv : u ≠ v)
    (e : S.ground.edgeSet) :
    incidenceEntry S u e * incidenceEntry S v e =
      by classical exact if e.1 = s(u, v) then (S.sign e : ℤ) else 0 := by
  classical
  have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
  simp only [incidenceEntry]
  set a := (Quot.out e.1).1; set b := (Quot.out e.1).2
  have hne : a ≠ b := S.ground.ne_of_adj (by rw [← S.ground.mem_edgeSet, hout]; exact e.2)
  have he_iff : e.1 = s(u, v) ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by rw [← hout, Sym2.eq_iff]
  simp only [he_iff]
  by_cases hau : u = a
  · by_cases hbv : v = b
    · subst hau hbv; simp [hne.symm]
    · subst hau; simp [huv.symm, hbv, Ne.symm hbv, hne.symm]
  · by_cases hbu : u = b
    · by_cases hav : v = a
      · subst hbu hav; simp [hne.symm]
      · subst hbu; simp [huv.symm, hav, Ne.symm hav, hne, hne.symm]
    · simp [hau, hbu, Ne.symm hau, Ne.symm hbu]
private theorem incidenceEntry_mul_self (S : SignedGraph V) (v : V) (e : S.ground.edgeSet) :
    incidenceEntry S v e * incidenceEntry S v e =
      by classical exact if v ∈ e.1 then 1 else 0 := by
  classical
  have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
  have hmem_iff : v ∈ e.1 ↔ v = (Quot.out e.1).1 ∨ v = (Quot.out e.1).2 := by
    conv_lhs => rw [← hout]
    exact Sym2.mem_iff
  simp only [incidenceEntry]
  split_ifs with h1 hmem h2 hmem' hmem''
  · norm_num
  · exact absurd (hmem_iff.mpr (Or.inl h1)) hmem
  · exact units_val_mul_self (S.sign e)
  · exact absurd (hmem_iff.mpr (Or.inr h2)) hmem'
  · rcases hmem_iff.mp hmem'' with rfl | rfl <;> exact absurd rfl ‹_›
  · norm_num

/-- The incidence-matrix switching function `μ : V → Ω^m` indexed by the edges of `S`. -/
noncomputable def incidenceVec (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (v : V) (i : Fin (Fintype.card S.ground.edgeSet)) : ℤ :=
  incidenceEntry S v ((Fintype.equivFin S.ground.edgeSet).symm i)
theorem incidenceVec_def (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (v : V) (i : Fin (Fintype.card S.ground.edgeSet)) :
    incidenceVec S v i = incidenceEntry S v ((Fintype.equivFin S.ground.edgeSet).symm i) := by rfl
/-- Every vector produced by `incidenceVec` lies in `Ω^m`. -/
theorem incidenceVec_isOmegaVec (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (v : V) : IsOmegaVec (incidenceVec S v) :=
  (isOmegaVec_def _).mpr fun i ↦ by rw [incidenceVec_def]; exact incidenceEntry_isOmegaCoord S v _
/-- For every edge `uv`, `dotProd (incidenceVec S u) (incidenceVec S v) = (S.edgeSign h : ℤ)`. -/
theorem incidenceVec_property_i (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] {u v : V} (h : S.ground.Adj u v) :
    dotProd (incidenceVec S u) (incidenceVec S v) = (S.edgeSign h : ℤ) := by
  classical
  rw [dotProd_def]; simp_rw [incidenceVec_def]
  rw [Equiv.sum_comp (Fintype.equivFin S.ground.edgeSet).symm
    (fun e ↦ incidenceEntry S u e * incidenceEntry S v e)]
  have huv : u ≠ v := S.ground.ne_of_adj h
  let e₀ : S.ground.edgeSet := ⟨s(u, v), S.ground.mem_edgeSet.mpr h⟩
  rw [Finset.sum_eq_single e₀]
  · rw [incidenceEntry_mul_of_ne S huv e₀]; simp [e₀, S.edgeSign_def h]
  · intro e _ hne; rw [incidenceEntry_mul_of_ne S huv e]
    simp [show e.1 ≠ s(u, v) from fun he ↦ hne (Subtype.ext he)]
  · intro hnot; exact absurd (Finset.mem_univ e₀) hnot
/-- For every vertex `v`, `dotProd (incidenceVec S v) (incidenceVec S v) = S.ground.degree v`. -/
theorem incidenceVec_property_ii (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (v : V) :
    dotProd (incidenceVec S v) (incidenceVec S v) = (S.ground.degree v : ℤ) := by
  classical
  rw [dotProd_def]; simp_rw [incidenceVec_def]
  rw [Equiv.sum_comp (Fintype.equivFin S.ground.edgeSet).symm
    (fun e ↦ incidenceEntry S v e * incidenceEntry S v e)]
  have hcongr : (∑ e : S.ground.edgeSet, incidenceEntry S v e * incidenceEntry S v e) =
      ∑ e : S.ground.edgeSet, if v ∈ e.1 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun e _ ↦ incidenceEntry_mul_self S v e
  rw [hcongr, Finset.sum_boole, ← S.ground.card_incidenceFinset_eq_degree v]
  congr 1
  refine Finset.card_bij (fun (e : S.ground.edgeSet) _ ↦ e.1)
    (fun e he ↦ SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
  rw [SimpleGraph.mem_incidenceFinset] at he
  exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
/-- The incidence-matrix construction yields an `m`-positive switching function. -/
theorem incidenceVec_isKPositive (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] :
    IsKPositive S (Fintype.card S.ground.edgeSet) (incidenceVec S) :=
  (isKPositive_iff _ _ _).mpr ⟨incidenceVec_isOmegaVec S, fun _ _ h ↦ by
    rw [incidenceVec_property_i S h, units_val_mul_self]; decide⟩

/-- Every finite signed graph admits a `k`-positive switching function for some `k ≥ 1`. -/
theorem exists_hasKPositive [Finite V] (S : SignedGraph V) :
    ∃ k : ℕ, 1 ≤ k ∧ HasKPositive S k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ⟨max (Fintype.card S.ground.edgeSet) 1, le_max_right _ _,
    HasKPositive.mono (le_max_left _ _)
      ((hasKPositive_def _ _).mpr ⟨incidenceVec S, incidenceVec_isKPositive S⟩)⟩
/-- Every finite signed graph admits an injective `k`-positive switching function for `k ≥ 1`. -/
theorem exists_hasStrongKPositive [Finite V] (S : SignedGraph V) :
    ∃ k : ℕ, 1 ≤ k ∧ HasStrongKPositive S k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let m := Fintype.card S.ground.edgeSet; let n := Fintype.card V; let eV := Fintype.equivFin V
  let ζ : V → Fin (m + n + 1) → ℤ := fun v i ↦
    if hi : i.1 < m then incidenceVec S v ⟨i.1, hi⟩ else if i.1 = m + (eV v).1 then 1 else 0
  refine ⟨m + n + 1, by omega, (hasStrongKPositive_def _ _).mpr
    ⟨ζ, (isStrongKPositive_def _ _ _).mpr ⟨(isKPositive_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩⟩⟩
  · intro v; refine (isOmegaVec_def _).mpr fun i ↦ ?_; simp only [ζ]; split_ifs with hi _
    · exact (isOmegaVec_def _).mp (incidenceVec_isOmegaVec S v) ⟨i.1, hi⟩
    · exact isOmegaCoord_one
    · exact isOmegaCoord_zero
  · intro u v h
    have hev : (eV u).1 ≠ (eV v).1 := fun h1 ↦ S.ground.ne_of_adj h (eV.injective (Fin.ext h1))
    have hdot : dotProd (ζ u) (ζ v) = dotProd (incidenceVec S u) (incidenceVec S v) := by
      have hle : m ≤ m + n + 1 := by omega
      rw [dotProd_def, dotProd_def,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
      · rw [Finset.sum_image (Fin.castLE_injective hle).injOn]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [ζ, i.2]
      · intro i _ hi
        have hnotlt : ¬ i.1 < m := fun hlt ↦
          hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [ζ, hnotlt, ↓reduceDIte]; split_ifs <;> omega
    rw [hdot, incidenceVec_property_i S h, units_val_mul_self]; decide
  · intro u v huv
    have h1 := congrFun huv ⟨m + (eV u).1, by omega⟩; dsimp only [ζ] at h1
    split_ifs at h1 with hlt hequ heqv <;>
      first | omega | exact eV.injective (Fin.ext (by omega))

/-! #### `sInf` API for `bdim`, `pureSbdim`, and `sbdim` -/

private theorem bdimSet_nonempty [Finite V] (S : SignedGraph V) :
    {k : ℕ | 1 ≤ k ∧ HasKPositive S k}.Nonempty := exists_hasKPositive S
private theorem pureSbdimSet_nonempty [Finite V] (S : SignedGraph V) :
    {k : ℕ | 1 ≤ k ∧ HasStrongKPositive S k}.Nonempty := exists_hasStrongKPositive S

theorem one_le_bdim [Finite V] (S : SignedGraph V) : 1 ≤ bdim S := by
  rw [bdim_def]; exact (Nat.sInf_mem (bdimSet_nonempty S)).1
theorem hasKPositive_bdim [Finite V] (S : SignedGraph V) : HasKPositive S (bdim S) := by
  rw [bdim_def]; exact (Nat.sInf_mem (bdimSet_nonempty S)).2
theorem bdim_le_of_hasKPositive {S : SignedGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : HasKPositive S k) : bdim S ≤ k := by rw [bdim_def]; exact Nat.sInf_le ⟨hk, h⟩
theorem le_bdim_iff [Finite V] {S : SignedGraph V} {k : ℕ} :
    k ≤ bdim S ↔ ∀ j, 1 ≤ j → HasKPositive S j → k ≤ j := by
  rw [bdim_def, le_csInf_iff' (bdimSet_nonempty S)]
  exact ⟨fun h j hj hp ↦ h j ⟨hj, hp⟩, fun h j ⟨hj, hp⟩ ↦ h j hj hp⟩

theorem one_le_pureSbdim [Finite V] (S : SignedGraph V) : 1 ≤ pureSbdim S := by
  rw [pureSbdim_def]; exact (Nat.sInf_mem (pureSbdimSet_nonempty S)).1
theorem hasStrongKPositive_pureSbdim [Finite V] (S : SignedGraph V) :
    HasStrongKPositive S (pureSbdim S) := by
  rw [pureSbdim_def]; exact (Nat.sInf_mem (pureSbdimSet_nonempty S)).2
theorem pureSbdim_le_of_hasStrongKPositive {S : SignedGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : HasStrongKPositive S k) : pureSbdim S ≤ k := by
  rw [pureSbdim_def]; exact Nat.sInf_le ⟨hk, h⟩
theorem le_pureSbdim_iff [Finite V] {S : SignedGraph V} {k : ℕ} :
    k ≤ pureSbdim S ↔ ∀ j, 1 ≤ j → HasStrongKPositive S j → k ≤ j := by
  rw [pureSbdim_def, le_csInf_iff' (pureSbdimSet_nonempty S)]
  exact ⟨fun h j hj hp ↦ h j ⟨hj, hp⟩, fun h j ⟨hj, hp⟩ ↦ h j hj hp⟩

theorem one_le_sbdim [Finite V] (S : SignedGraph V) : 1 ≤ sbdim S := by
  classical
  by_cases h : IsAllPos S
  · rw [sbdim_of_isAllPos h]
  · rw [sbdim_of_not_isAllPos h]; exact one_le_pureSbdim S
private theorem hasKPositive_one_of_isAllPos {S : SignedGraph V} (h : IsAllPos S) :
    HasKPositive S 1 :=
  (hasKPositive_def _ _).mpr ⟨fun _ _ ↦ 1, (isKPositive_iff _ _ _).mpr
    ⟨fun _ ↦ (isOmegaVec_def _).mpr fun _ ↦ isOmegaCoord_one,
      fun _ _ hadj ↦ by rw [(isAllPos_iff S).mp h hadj, dotProd_fin_one]; decide⟩⟩
theorem bdim_le_sbdim [Finite V] (S : SignedGraph V) : bdim S ≤ sbdim S := by
  classical
  by_cases h : IsAllPos S
  · rw [sbdim_of_isAllPos h]; exact bdim_le_of_hasKPositive le_rfl (hasKPositive_one_of_isAllPos h)
  · rw [sbdim_of_not_isAllPos h]
    exact bdim_le_of_hasKPositive (one_le_pureSbdim S) (hasStrongKPositive_pureSbdim S).hasKPositive
theorem sbdim_le_pureSbdim [Finite V] (S : SignedGraph V) : sbdim S ≤ pureSbdim S := by
  classical
  by_cases h : IsAllPos S
  · rw [sbdim_of_isAllPos h]; exact one_le_pureSbdim S
  · rw [sbdim_of_not_isAllPos h]
theorem sbdim_le_of_hasStrongKPositive {S : SignedGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : HasStrongKPositive S k) : sbdim S ≤ k := by
  classical
  by_cases hall : IsAllPos S
  · rw [sbdim_of_isAllPos hall]; exact hk
  · rw [sbdim_of_not_isAllPos hall]; exact pureSbdim_le_of_hasStrongKPositive hk h
theorem hasStrongKPositive_sbdim_of_not_isAllPos [Finite V] {S : SignedGraph V}
    (h : ¬ IsAllPos S) : HasStrongKPositive S (sbdim S) := by
  rw [sbdim_of_not_isAllPos h]; exact hasStrongKPositive_pureSbdim S

end IncidenceAndSInf

/-! ### 3. Elementary Properties of Balancing Dimensions -/

section ElementaryProperties

variable {V V' : Type*}

/-- Every finite signed graph has a `k`-positive switching function for every `k ≥ bdim S`. -/
theorem lem_up [Finite V] (S : SignedGraph V) {k : ℕ} (hk : bdim S ≤ k) : HasKPositive S k :=
  (hasKPositive_bdim S).mono hk

/-- A finite signed graph has balancing dimension `1` if and only if it is balanced. -/
theorem thm4_bdim [Finite V] (S : SignedGraph V) : bdim S = 1 ↔ IsBalanced S := by
  constructor
  · intro hb
    rcases (hasKPositive_def _ _).mp (hb ▸ hasKPositive_bdim S) with ⟨ζ, hζ⟩
    rw [isKPositive_iff] at hζ; rw [thm1_isBalanced_iff]
    let η : V → ℤˣ := fun v ↦ if ζ v 0 = -1 then -1 else 1
    have hη : ∀ x, ζ x 0 ≠ 0 → (η x : ℤ) = ζ x 0 := fun x hx ↦ by
      rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 x) 0) with h | h | h <;>
        first | exact absurd h hx | simp [η, h]
    refine ⟨η, ext_edgeSign rfl fun u v (hadj : S.ground.Adj u v) _ ↦ ?_⟩
    have hdot := hζ.2 hadj; rw [dotProd_fin_one] at hdot
    have hu0 : ζ u 0 ≠ 0 := fun h0 ↦ by simp [h0] at hdot
    have hv0 : ζ v 0 ≠ 0 := fun h0 ↦ by simp [h0] at hdot
    have hunit_pos : 0 < ((η u * S.edgeSign hadj * η v : ℤˣ) : ℤ) := by
      have hmul : ((η u * S.edgeSign hadj * η v : ℤˣ) : ℤ) =
          (S.edgeSign hadj : ℤ) * (ζ u 0 * ζ v 0) := by
        simp only [Units.val_mul, hη u hu0, hη v hv0]; ring
      omega
    have h1 : η u * S.edgeSign hadj * η v = 1 := by
      rcases Int.units_eq_one_or (η u * S.edgeSign hadj * η v) with h1 | hneg
      · exact h1
      · rw [hneg] at hunit_pos; exact absurd hunit_pos (by decide)
    calc (S.switchBy η).edgeSign hadj = η u * S.edgeSign hadj * η v := S.edgeSign_switchBy η hadj
      _ = 1 := h1
      _ = S.ground.toAllPos.edgeSign hadj := (edgeSign_toAllPos S.ground hadj).symm
  · intro hbal
    rcases (thm1_isBalanced_iff S).mp hbal with ⟨η, hη⟩
    have hpos : HasKPositive S 1 := (hasKPositive_def _ _).mpr
      ⟨fun v _ ↦ (η v : ℤ), (isKPositive_def _ _ _).mpr ⟨isKSwitching_of_units S η, by
        rw [← switchBy_eq_switchByVec S η, hη]; exact isAllPos_toAllPos S.ground⟩⟩
    exact le_antisymm (bdim_le_of_hasKPositive le_rfl hpos) (one_le_bdim S)

/-! #### The Five Canonical Signed Graphs with `HasStrongKPositive S 1` -/

/-- The single-vertex signed graph `K_1`. -/
def K1 : SignedGraph (Fin 1) := (⊥ : SimpleGraph (Fin 1)).toAllPos
/-- The edgeless signed graph `K_1 ∪ K_1` on two vertices. -/
def K1_union_K1 : SignedGraph (Fin 2) := (⊥ : SimpleGraph (Fin 2)).toAllPos
/-- The edgeless signed graph `K_1 ∪ K_1 ∪ K_1` on three vertices. -/
def K1_union_K1_union_K1 : SignedGraph (Fin 3) := (⊥ : SimpleGraph (Fin 3)).toAllPos
/-- The negative edge `-K_2`. -/
def negK2 : SignedGraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toAllNeg
/-- The graph underlying `-K_2 ∪ K_1`: a single edge between `0` and `1` and isolated vertex `2`. -/
def negK2UnionK1Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩
/-- The signed graph `-K_2 ∪ K_1` consisting of a single negative edge and an isolated vertex. -/
def negK2_union_K1 : SignedGraph (Fin 3) := negK2UnionK1Graph.toAllNeg

theorem K1_def : K1 = (⊥ : SimpleGraph (Fin 1)).toAllPos := by rfl
theorem K1_union_K1_def : K1_union_K1 = (⊥ : SimpleGraph (Fin 2)).toAllPos := by rfl
theorem K1_union_K1_union_K1_def :
    K1_union_K1_union_K1 = (⊥ : SimpleGraph (Fin 3)).toAllPos := by rfl
theorem negK2_def : negK2 = (⊤ : SimpleGraph (Fin 2)).toAllNeg := by rfl
theorem negK2_union_K1_def : negK2_union_K1 = negK2UnionK1Graph.toAllNeg := by rfl

private theorem hasKPositive_of_signedEmb {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) {k : ℕ} (h : HasKPositive S k) : HasKPositive S' k := by
  rcases (hasKPositive_def _ _).mp h with ⟨ζ, hζ⟩; rw [isKPositive_iff] at hζ
  exact (hasKPositive_def _ _).mpr ⟨ζ ∘ f, (isKPositive_iff _ _ _).mpr
    ⟨fun v ↦ hζ.1 (f v), fun _ _ hadj ↦ by rw [← f.map_edgeSign hadj]; exact hζ.2 (f.map_adj hadj)⟩⟩
private theorem hasStrongKPositive_of_signedEmb {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) {k : ℕ} (h : HasStrongKPositive S k) : HasStrongKPositive S' k := by
  rcases (hasStrongKPositive_def _ _).mp h with ⟨ζ, hζ⟩
  rw [isStrongKPositive_def, isKPositive_iff] at hζ
  exact (hasStrongKPositive_def _ _).mpr ⟨ζ ∘ f, (isStrongKPositive_def _ _ _).mpr
    ⟨(isKPositive_iff _ _ _).mpr ⟨fun v ↦ hζ.1.1 (f v), fun _ _ hadj ↦ by
        rw [← f.map_edgeSign hadj]; exact hζ.1.2 (f.map_adj hadj)⟩, hζ.2.comp f.injective⟩⟩
private theorem isAllPos_of_signedEmb {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) (h : IsAllPos S) : IsAllPos S' :=
  (isAllPos_iff S').mpr fun _ _ hadj ↦ by
    rw [← f.map_edgeSign hadj]; exact (isAllPos_iff S).mp h (f.map_adj hadj)

private theorem fin2_ne_iff {a b : Fin 2} (h : a ≠ b) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp_all
private theorem fin3_ne_two_iff {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) (hab : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by fin_cases a <;> fin_cases b <;> simp_all
private def signedIso_bot {S : SignedGraph V} {n : ℕ} (e : V ≃ Fin n)
    (hno : ∀ u v : V, ¬ S.ground.Adj u v) : SignedIso S (⊥ : SimpleGraph (Fin n)).toAllPos :=
  ⟨⟨e, fun {u v} ↦ ⟨False.elim, fun h ↦ hno u v h⟩⟩, fun {u v} h ↦ absurd h (hno u v)⟩

private theorem hasStrongKPositive_one_of_fn {S : SignedGraph V} (f : V → ℤ)
    (hfΩ : ∀ v, IsOmegaCoord (f v)) (hfinj : Function.Injective f)
    (hfpos : ∀ ⦃u v : V⦄ (h : S.ground.Adj u v), 0 < (S.edgeSign h : ℤ) * (f u * f v)) :
    HasStrongKPositive S 1 :=
  (hasStrongKPositive_def _ _).mpr ⟨fun v _ ↦ f v, (isStrongKPositive_def _ _ _).mpr
    ⟨(isKPositive_iff _ _ _).mpr ⟨fun v ↦ (isOmegaVec_def _).mpr fun _ ↦ hfΩ v,
      fun _ _ h ↦ by rw [dotProd_fin_one]; exact hfpos h⟩, fun _ _ h ↦ hfinj (congrFun h 0)⟩⟩
private theorem hasStrongKPositive_K1 : HasStrongKPositive K1 1 :=
  hasStrongKPositive_one_of_fn (fun _ ↦ 0) (fun _ ↦ isOmegaCoord_zero)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ h ↦ False.elim h)
private theorem hasStrongKPositive_K1_union_K1 : HasStrongKPositive K1_union_K1 1 :=
  hasStrongKPositive_one_of_fn (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ by fin_cases i <;> decide)
    (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all) (fun _ _ h ↦ False.elim h)
private theorem hasStrongKPositive_K1_union_K1_union_K1 :
    HasStrongKPositive K1_union_K1_union_K1 1 :=
  hasStrongKPositive_one_of_fn (fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0)
    (fun i ↦ by fin_cases i <;> decide)
    (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all) (fun _ _ h ↦ False.elim h)
private theorem hasStrongKPositive_negK2 : HasStrongKPositive negK2 1 :=
  hasStrongKPositive_one_of_fn (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ by fin_cases i <;> decide)
    (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all) (fun u v h ↦ by
      rw [show negK2.edgeSign h = -1 from edgeSign_toAllNeg _ h]
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | decide)
private theorem hasStrongKPositive_negK2_union_K1 : HasStrongKPositive negK2_union_K1 1 :=
  hasStrongKPositive_one_of_fn (fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0)
    (fun i ↦ by fin_cases i <;> decide) (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all)
    (fun u v h ↦ by
      rw [show negK2_union_K1.edgeSign h = -1 from edgeSign_toAllNeg _ h]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

/-- A finite nonempty signed graph admits a strongly `1`-positive switching function iff it is
signed-isomorphic to `K_1`, `K_1 ∪ K_1`, `K_1 ∪ K_1 ∪ K_1`, `-K_2`, or `-K_2 ∪ K_1`. -/
theorem thm4_hasStrongKPositive_one_iff [Finite V] [Nonempty V] (S : SignedGraph V) :
    HasStrongKPositive S 1 ↔
      Nonempty (SignedIso S K1) ∨ Nonempty (SignedIso S K1_union_K1) ∨
        Nonempty (SignedIso S K1_union_K1_union_K1) ∨
        Nonempty (SignedIso S negK2) ∨ Nonempty (SignedIso S negK2_union_K1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hstrong
    rcases (hasStrongKPositive_def _ _).mp hstrong with ⟨ζ, hζ⟩
    rcases (isStrongKPositive_def _ _ _).mp hζ with ⟨hζ, hinj⟩
    rw [isKPositive_iff] at hζ
    let g : V → Fin 3 := fun v ↦ if ζ v 0 = 1 then 0 else if ζ v 0 = -1 then 1 else 2
    have hg_inj : Function.Injective g := fun u v huv ↦ by
      have hu := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 u) 0)
      have hv := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 v) 0)
      apply hinj; funext i; rw [Fin.eq_zero i]
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> simp_all [g]
    have hcard_le : Fintype.card V ≤ 3 := by simpa using Fintype.card_le_of_injective g hg_inj
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hedge_neg : ∀ ⦃u v : V⦄ (h : S.ground.Adj u v), S.edgeSign h = -1 := fun u v h ↦ by
      have hne : ζ u 0 ≠ ζ v 0 := fun h0 ↦ S.ground.ne_of_adj h (hinj (funext fun i ↦ by
        rw [Fin.eq_zero i]; exact h0))
      have hdot := hζ.2 h; rw [dotProd_fin_one] at hdot
      have hu := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 u) 0)
      have hv := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 v) 0)
      have hprod : ζ u 0 * ζ v 0 = -1 := by
        rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> simp_all
      rw [hprod] at hdot
      rcases Int.units_eq_one_or (S.edgeSign h) with h1 | hm1
      · rw [h1] at hdot; exact absurd hdot (by decide)
      · exact hm1
    have hcard_cases : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
    rcases hcard_cases with hc1 | hc2 | hc3
    · left; let e := Fintype.equivFinOfCardEq hc1
      exact ⟨signedIso_bot e fun u v h ↦
        S.ground.ne_of_adj h (e.injective (Subsingleton.elim (e u) (e v)))⟩
    · let e := Fintype.equivFinOfCardEq hc2
      by_cases hadj : S.ground.Adj (e.symm 0) (e.symm 1)
      · right; right; right; left
        refine ⟨⟨⟨e, fun {u v} ↦ ⟨fun hne ↦ ?_,
          fun h heq ↦ S.ground.ne_of_adj h (e.injective heq)⟩⟩,
          fun {u v} h ↦ (edgeSign_toAllNeg _ _).trans (hedge_neg h).symm⟩⟩
        rcases fin2_ne_iff hne with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          rw [← e.symm_apply_apply u, ← e.symm_apply_apply v, hu, hv]
        · exact hadj
        · exact hadj.symm
      · right; left
        refine ⟨signedIso_bot e fun u v h ↦ ?_⟩
        rcases fin2_ne_iff (fun heq ↦ S.ground.ne_of_adj h (e.injective heq)) with
          ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          exact hadj (by rw [← hu, ← hv, e.symm_apply_apply, e.symm_apply_apply]; first
            | exact h | exact h.symm)
    · let e : V ≃ Fin 3 := Equiv.ofBijective g
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simpa using hc3⟩)
      have h2_iso : ∀ v : V, ¬ S.ground.Adj (e.symm 2) v := fun v hv ↦ by
        have hg2 : g (e.symm 2) = 2 := e.apply_symm_apply 2
        have hζ2 : ζ (e.symm 2) 0 = 0 := by
          rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 (e.symm 2)) 0) with h | h | h
          · simp [g, h] at hg2
          · exact h
          · simp [g, h] at hg2
        have hdot := hζ.2 hv; rw [dotProd_fin_one, hζ2, zero_mul, mul_zero] at hdot
        exact lt_irrefl 0 hdot
      have hedge_01 : ∀ {u v : V}, S.ground.Adj u v →
          (e u = 0 ∧ e v = 1) ∨ (e u = 1 ∧ e v = 0) := fun {u v} h ↦
        fin3_ne_two_iff (fun hu ↦ h2_iso v (by rw [← hu, e.symm_apply_apply]; exact h))
          (fun hv ↦ h2_iso u (by rw [← hv, e.symm_apply_apply]; exact h.symm))
          (fun heq ↦ S.ground.ne_of_adj h (e.injective heq))
      by_cases hadj : S.ground.Adj (e.symm 0) (e.symm 1)
      · right; right; right; right
        refine ⟨⟨⟨e, fun {u v} ↦ ⟨fun hne ↦ ?_, fun h ↦ hedge_01 h⟩⟩,
          fun {u v} h ↦ (edgeSign_toAllNeg _ _).trans (hedge_neg h).symm⟩⟩
        rcases hne with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          rw [← e.symm_apply_apply u, ← e.symm_apply_apply v, hu, hv]
        · exact hadj
        · exact hadj.symm
      · right; right; left
        refine ⟨signedIso_bot e fun u v h ↦ ?_⟩
        rcases hedge_01 h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          exact hadj (by rw [← hu, ← hv, e.symm_apply_apply, e.symm_apply_apply]; first
            | exact h | exact h.symm)
  · intro hcases
    rcases hcases with h | h | h | h | h <;> rcases h with ⟨φ⟩
    · exact hasStrongKPositive_of_signedEmb (.ofSignedIso φ) hasStrongKPositive_K1
    · exact hasStrongKPositive_of_signedEmb (.ofSignedIso φ) hasStrongKPositive_K1_union_K1
    · exact hasStrongKPositive_of_signedEmb (.ofSignedIso φ) hasStrongKPositive_K1_union_K1_union_K1
    · exact hasStrongKPositive_of_signedEmb (.ofSignedIso φ) hasStrongKPositive_negK2
    · exact hasStrongKPositive_of_signedEmb (.ofSignedIso φ) hasStrongKPositive_negK2_union_K1

/-- Counterexample showing that `+K_2` satisfies `sbdim (+K_2) = 1` yet does not satisfy
`HasStrongKPositive _ 1` and is not signed-isomorphic to any of the five graphs above. -/
theorem thm4_sbdim_counterexample :
    sbdim (⊤ : SimpleGraph (Fin 2)).toAllPos = 1 ∧
      ¬ HasStrongKPositive (⊤ : SimpleGraph (Fin 2)).toAllPos 1 ∧
      ¬ Nonempty (SignedIso (⊤ : SimpleGraph (Fin 2)).toAllPos K1) ∧
      ¬ Nonempty (SignedIso (⊤ : SimpleGraph (Fin 2)).toAllPos K1_union_K1) ∧
      ¬ Nonempty (SignedIso (⊤ : SimpleGraph (Fin 2)).toAllPos K1_union_K1_union_K1) ∧
      ¬ Nonempty (SignedIso (⊤ : SimpleGraph (Fin 2)).toAllPos negK2) ∧
      ¬ Nonempty (SignedIso (⊤ : SimpleGraph (Fin 2)).toAllPos negK2_union_K1) := by
  have hnot : ¬ HasStrongKPositive (⊤ : SimpleGraph (Fin 2)).toAllPos 1 := fun hstrong ↦ by
    rcases (hasStrongKPositive_def _ _).mp hstrong with ⟨ζ, hζ⟩
    rcases (isStrongKPositive_def _ _ _).mp hζ with ⟨hζ, hinj⟩; rw [isKPositive_iff] at hζ
    have hdot := hζ.2 (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)
    rw [edgeSign_toAllPos, dotProd_fin_one] at hdot
    have h0 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 0) 0)
    have h1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hζ.1 1) 0)
    have heq : ζ 0 = ζ 1 := funext fun i ↦ by
      rw [Fin.eq_zero i]
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> simp_all
    exact absurd (hinj heq) (by decide)
  have h5 := (thm4_hasStrongKPositive_one_iff (⊤ : SimpleGraph (Fin 2)).toAllPos).not.mp hnot
  simp only [not_or] at h5
  exact ⟨sbdim_of_isAllPos (isAllPos_toAllPos _), hnot, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1,
    h5.2.2.2.2⟩

/-- Repaired classification of `sbdim S = 1`: a finite nonempty signed graph has strong balancing
dimension `1` iff it is all-positive or signed-isomorphic to `-K_2` or `-K_2 ∪ K_1`. -/
theorem thm4_sbdim_repaired [Finite V] [Nonempty V] (S : SignedGraph V) :
    sbdim S = 1 ↔
      IsAllPos S ∨ Nonempty (SignedIso S negK2) ∨ Nonempty (SignedIso S negK2_union_K1) := by
  classical
  by_cases hall : IsAllPos S
  · simp only [sbdim_of_isAllPos hall, hall, true_or]
  · rw [sbdim_of_not_isAllPos hall]
    have hpure : pureSbdim S = 1 ↔ HasStrongKPositive S 1 :=
      ⟨fun h ↦ h ▸ hasStrongKPositive_pureSbdim S,
        fun h ↦ le_antisymm (pureSbdim_le_of_hasStrongKPositive le_rfl h) (one_le_pureSbdim S)⟩
    have hbot : ∀ {n : ℕ}, ¬ Nonempty (SignedIso S (⊥ : SimpleGraph (Fin n)).toAllPos) :=
      fun ⟨φ⟩ ↦ hall (isAllPos_of_signedEmb (.ofSignedIso φ) (isAllPos_toAllPos _))
    rw [hpure, thm4_hasStrongKPositive_one_iff S]
    simp only [hall, show ¬ Nonempty (SignedIso S K1) from hbot,
      show ¬ Nonempty (SignedIso S K1_union_K1) from hbot,
      show ¬ Nonempty (SignedIso S K1_union_K1_union_K1) from hbot, false_or]

/-! #### Invariance under `1`-Switching, Subgraphs, Components, and Pendant Edges -/

private theorem hasKPositive_switchByVec_iff {S : SignedGraph V} {η : V → Fin 1 → ℤ}
    (hη : IsKSwitching S 1 η) (k : ℕ) : HasKPositive (switchByVec S η) k ↔ HasKPositive S k := by
  have forward : ∀ (T : SignedGraph V) (η' : V → Fin 1 → ℤ),
      IsKSwitching T 1 η' → HasKPositive (switchByVec T η') k → HasKPositive T k := by
    intro T η' hη' hpos
    rcases (hasKPositive_def _ _).mp hpos with ⟨ζ, hζ⟩
    rw [isKPositive_def] at hζ
    have hζT : IsKSwitching T k ζ :=
      (isKSwitching_def T k ζ).mpr ((isKSwitching_def (switchByVec T η') k ζ).mp hζ.1)
    exact (hasKPositive_def _ _).mpr ⟨switchProd η' ζ, (isKPositive_def _ _ _).mpr
      ⟨isKSwitching_prod hη' hζT, by rw [switchByVec_prod_left hη' hζT]; exact hζ.2⟩⟩
  refine ⟨forward S η hη, fun hS ↦ forward (switchByVec S η) η
    ((isKSwitching_def _ 1 η).mpr ((isKSwitching_def S 1 η).mp hη)) (by rwa [switchByVec_self])⟩

/-- Balancing dimension is invariant under `1`-switching. -/
theorem thm5_bdim_one_switching {S : SignedGraph V} {η : V → Fin 1 → ℤ}
    (hη : IsKSwitching S 1 η) : bdim (switchByVec S η) = bdim S := by
  simp only [bdim_def, hasKPositive_switchByVec_iff hη]
/-- Balancing dimension is invariant under ordinary switching `S.switchBy η`. -/
theorem thm5_bdim_switchBy (S : SignedGraph V) (η : V → ℤˣ) : bdim (S.switchBy η) = bdim S := by
  rw [switchBy_eq_switchByVec]; exact thm5_bdim_one_switching (isKSwitching_of_units S η)

/-- Balancing dimension is monotone under signed subgraph embeddings. -/
theorem thm6_bdim_le_of_emb [Finite V] {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) : bdim S' ≤ bdim S :=
  bdim_le_of_hasKPositive (one_le_bdim S) (hasKPositive_of_signedEmb f (hasKPositive_bdim S))
/-- Pure injective balancing dimension is monotone under signed subgraph embeddings. -/
theorem thm6_pureSbdim_le_of_emb [Finite V] {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) : pureSbdim S' ≤ pureSbdim S :=
  pureSbdim_le_of_hasStrongKPositive (one_le_pureSbdim S)
    (hasStrongKPositive_of_signedEmb f (hasStrongKPositive_pureSbdim S))
/-- Strong balancing dimension is monotone under signed subgraph embeddings. -/
theorem thm6_sbdim_le_of_emb [Finite V] {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) : sbdim S' ≤ sbdim S := by
  classical
  by_cases hall : IsAllPos S
  · rw [sbdim_of_isAllPos hall, sbdim_of_isAllPos (isAllPos_of_signedEmb f hall)]
  · exact sbdim_le_of_hasStrongKPositive (one_le_sbdim S)
      (hasStrongKPositive_of_signedEmb f (hasStrongKPositive_sbdim_of_not_isAllPos hall))

/-- Balancing dimension is invariant under signed graph isomorphism. -/
theorem bdim_eq_of_signedIso {S' : SignedGraph V'} {S : SignedGraph V}
    (φ : SignedIso S' S) : bdim S' = bdim S := by
  have hiff : ∀ k, HasKPositive S' k ↔ HasKPositive S k := fun _ ↦
    ⟨hasKPositive_of_signedEmb (.ofSignedIso φ.symm), hasKPositive_of_signedEmb (.ofSignedIso φ)⟩
  simp only [bdim_def, hiff]
/-- Pure injective balancing dimension is invariant under signed graph isomorphism. -/
theorem pureSbdim_eq_of_signedIso {S' : SignedGraph V'} {S : SignedGraph V}
    (φ : SignedIso S' S) : pureSbdim S' = pureSbdim S := by
  have hiff : ∀ k, HasStrongKPositive S' k ↔ HasStrongKPositive S k := fun _ ↦
    ⟨hasStrongKPositive_of_signedEmb (.ofSignedIso φ.symm),
      hasStrongKPositive_of_signedEmb (.ofSignedIso φ)⟩
  simp only [pureSbdim_def, hiff]
/-- Strong balancing dimension is invariant under signed graph isomorphism. -/
theorem sbdim_eq_of_signedIso {S' : SignedGraph V'} {S : SignedGraph V}
    (φ : SignedIso S' S) : sbdim S' = sbdim S := by
  classical
  have hall : IsAllPos S' ↔ IsAllPos S :=
    ⟨isAllPos_of_signedEmb (.ofSignedIso φ.symm), isAllPos_of_signedEmb (.ofSignedIso φ)⟩
  by_cases h : IsAllPos S
  · rw [sbdim_of_isAllPos (hall.mpr h), sbdim_of_isAllPos h]
  · rw [sbdim_of_not_isAllPos (mt hall.mp h), sbdim_of_not_isAllPos h, pureSbdim_eq_of_signedIso φ]

private theorem congr_comp_fn {α : Type*} {m : ℕ} {P : V → α → Prop}
    (f : ∀ a, {v // P v a} → Fin m → ℤ) {a b : α} (hab : a = b) (v : V)
    (h1 : P v a) (h2 : P v b) : f a ⟨v, h1⟩ = f b ⟨v, h2⟩ := by subst hab; rfl

/-- The balancing dimension of a finite nonempty signed graph equals the supremum of the balancing
dimensions of its connected components. -/
theorem thm_components [Finite V] [Nonempty V] (S : SignedGraph V)
    [Fintype S.ground.ConnectedComponent] :
    bdim S = Finset.univ.sup (fun c : S.ground.ConnectedComponent ↦
      bdim (S.induce {v | S.ground.connectedComponentMk v = c})) := by
  classical
  let m := Finset.univ.sup (fun c : S.ground.ConnectedComponent ↦
    bdim (S.induce {v | S.ground.connectedComponentMk v = c}))
  refine le_antisymm ?_ (Finset.sup_le fun c _ ↦ thm6_bdim_le_of_emb (SignedEmb.ofInduce S _))
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hm1 : 1 ≤ m := le_trans (one_le_bdim _)
    (Finset.le_sup (f := fun c ↦ bdim (S.induce {v | S.ground.connectedComponentMk v = c}))
      (Finset.mem_univ (S.ground.connectedComponentMk v₀)))
  have hcomp : ∀ c : S.ground.ConnectedComponent,
      ∃ ζ : {v | S.ground.connectedComponentMk v = c} → Fin m → ℤ,
        IsKPositive (S.induce {v | S.ground.connectedComponentMk v = c}) m ζ := fun c ↦
    (hasKPositive_def _ _).mp (lem_up _ (Finset.le_sup
      (f := fun c ↦ bdim (S.induce {v | S.ground.connectedComponentMk v = c})) (Finset.mem_univ c)))
  let ζc := fun c ↦ Classical.choose (hcomp c)
  have hζc := fun c ↦ Classical.choose_spec (hcomp c)
  let ζ : V → Fin m → ℤ := fun v ↦ ζc (S.ground.connectedComponentMk v) ⟨v, rfl⟩
  refine bdim_le_of_hasKPositive hm1 ((hasKPositive_def _ _).mpr ⟨ζ, (isKPositive_iff _ _ _).mpr
    ⟨fun v ↦ ((isKPositive_iff _ _ _).mp (hζc _)).1 ⟨v, rfl⟩, fun u v hadj ↦ ?_⟩⟩)
  have hc : S.ground.connectedComponentMk u = S.ground.connectedComponentMk v :=
    ConnectedComponent.sound (Adj.reachable hadj)
  rw [show ζ v = ζc (S.ground.connectedComponentMk u) ⟨v, hc.symm⟩ from
    congr_comp_fn (P := fun w c ↦ S.ground.connectedComponentMk w = c) ζc hc.symm v rfl hc.symm]
  exact ((isKPositive_iff _ _ _).mp (hζc _)).2 (u := ⟨u, rfl⟩) (v := ⟨v, hc.symm⟩) hadj

/-- Every finite nonempty signed graph has a connected component achieving its balancing dim. -/
theorem thm_components_exists [Finite V] [Nonempty V] (S : SignedGraph V) :
    ∃ c : S.ground.ConnectedComponent,
      bdim S = bdim (S.induce {v | S.ground.connectedComponentMk v = c}) := by
  classical
  have : Fintype S.ground.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨S.ground.connectedComponentMk v₀, Finset.mem_univ _⟩
    (fun c : S.ground.ConnectedComponent ↦
      bdim (S.induce {v | S.ground.connectedComponentMk v = c}))
  exact ⟨c, (thm_components S).trans hc⟩

/-- The underlying simple graph obtained by attaching a pendant vertex `none` to `some u`. -/
def addPendantGraph (G : SimpleGraph V) (u : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b = u
    | some a, none => a = u
    | none, none => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x h ↦ by cases x with | none => exact h | some _ => exact G.ne_of_adj h rfl⟩

/-- The signed graph obtained from `S` by adding a pendant vertex `none` adjacent only to `some u`
with edge sign `s`. -/
noncomputable def addPendant (S : SignedGraph V) (u : V) (s : ℤˣ) : SignedGraph (Option V) where
  ground := addPendantGraph S.ground u
  sign e := by
    classical
    exact Sym2.lift ⟨fun x y ↦ match x, y with
      | some a, some b => if h : S.ground.Adj a b then S.edgeSign h else 1
      | _, _ => s,
      fun x y ↦ by
        cases x with
        | none => cases y <;> rfl
        | some a => cases y with
          | none => rfl
          | some b =>
            by_cases h : S.ground.Adj a b
            · simp only [h, h.symm, ↓reduceDIte]; exact S.edgeSign_symm h.symm
            · have h' : ¬ S.ground.Adj b a := fun h2 ↦ h h2.symm
              simp only [h, h', ↓reduceDIte]⟩ e.1

theorem addPendant_ground (S : SignedGraph V) (u : V) (s : ℤˣ) :
    (addPendant S u s).ground = addPendantGraph S.ground u := by rfl
theorem addPendant_adj_some_some (S : SignedGraph V) (u a b : V) (s : ℤˣ) :
    (addPendant S u s).ground.Adj (some a) (some b) ↔ S.ground.Adj a b := by rfl
theorem addPendant_adj_none_some (S : SignedGraph V) (u b : V) (s : ℤˣ) :
    (addPendant S u s).ground.Adj none (some b) ↔ b = u := by rfl
theorem addPendant_adj_some_none (S : SignedGraph V) (u a : V) (s : ℤˣ) :
    (addPendant S u s).ground.Adj (some a) none ↔ a = u := by rfl
theorem edgeSign_addPendant_some_some (S : SignedGraph V) (u : V) (s : ℤˣ)
    {a b : V} (h : S.ground.Adj a b) :
    (addPendant S u s).edgeSign ((addPendant_adj_some_some S u a b s).mpr h) = S.edgeSign h := by
  classical simp [edgeSign_def, addPendant, h]
theorem edgeSign_addPendant_none_some (S : SignedGraph V) (u : V) (s : ℤˣ) :
    (addPendant S u s).edgeSign ((addPendant_adj_none_some S u u s).mpr rfl) = s := by
  classical simp [edgeSign_def, addPendant]
theorem edgeSign_addPendant_some_none (S : SignedGraph V) (u : V) (s : ℤˣ) :
    (addPendant S u s).edgeSign ((addPendant_adj_some_none S u u s).mpr rfl) = s := by
  classical simp [edgeSign_def, addPendant]

/-- The canonical signed subgraph embedding of `S` into `addPendant S u s`. -/
def SignedEmb.ofAddPendant (S : SignedGraph V) (u : V) (s : ℤˣ) :
    SignedEmb S (addPendant S u s) where
  toEmbedding := Function.Embedding.some
  map_adj' _ _ h := (addPendant_adj_some_some S u _ _ s).mpr h
  map_edgeSign' _ _ h := edgeSign_addPendant_some_some S u s h

/-- Attaching a pendant edge of arbitrary sign does not change the balancing dimension. -/
theorem thm9_add_pendant [Finite V] (S : SignedGraph V) (u : V) (s : ℤˣ) :
    bdim (addPendant S u s) = bdim S := by
  classical
  refine le_antisymm ?_ (thm6_bdim_le_of_emb (SignedEmb.ofAddPendant S u s))
  let k := bdim S; have hk : 1 ≤ k := one_le_bdim S
  obtain ⟨ζ, hζ⟩ := (hasKPositive_def _ _).mp (hasKPositive_bdim S)
  have hζ' := (isKPositive_iff _ _ _).mp hζ
  have hw : ∃ w : V → Fin k → ℤ, IsKPositive S k w ∧ w u ≠ 0 := by
    by_cases hzu : ζ u = 0
    · have hiso := rmk_zero ((isKPositive_def _ _ _).mp hζ).1 hzu
      let e0 : Fin k → ℤ := fun i ↦ if i.1 = 0 then 1 else 0
      have he0_Ω : IsOmegaVec e0 := (isOmegaVec_def _).mpr fun i ↦ by
        simp only [e0]; split_ifs <;> first | exact isOmegaCoord_one | exact isOmegaCoord_zero
      have he0_ne : e0 ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨0, hk⟩; simp [e0] at this
      refine ⟨fun v ↦ if v = u then e0 else ζ v, (isKPositive_iff _ _ _).mpr
        ⟨fun v ↦ by split_ifs <;> first | exact he0_Ω | exact hζ'.1 v, fun a b hab ↦ ?_⟩,
        by simp [he0_ne]⟩
      have hau : a ≠ u := fun h ↦ hiso b (h ▸ hab)
      have hbu : b ≠ u := fun h ↦ hiso a (h ▸ hab.symm)
      simp only [hau, hbu, ↓reduceIte]; exact hζ'.2 hab
    · exact ⟨ζ, hζ, hzu⟩
  obtain ⟨w, hw_pos, hwu⟩ := hw; have hw' := (isKPositive_iff _ _ _).mp hw_pos
  have hpos_u : 0 < dotProd (w u) (w u) := (dotProd_self_pos_iff (w u)).mpr hwu
  have hs_sq : (s : ℤ) * (s : ℤ) = 1 := units_val_mul_self s
  let ζ' : Option V → Fin k → ℤ | some v => w v | none => fun i ↦ (s : ℤ) * w u i
  refine bdim_le_of_hasKPositive hk ((hasKPositive_def _ _).mpr
    ⟨ζ', (isKPositive_iff _ _ _).mpr ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩⟩)
  · cases x with
    | none => exact (isOmegaVec_def _).mpr fun i ↦
        isOmegaCoord_mul (isOmegaCoord_units_coe s) ((isOmegaVec_def _).mp (hw'.1 u) i)
    | some v => exact hw'.1 v
  · cases x with
    | none => cases y with
      | none => exact False.elim hxy
      | some b =>
        have hbu := (addPendant_adj_none_some S u b s).mp hxy; subst b
        rw [edgeSign_addPendant_none_some S u s]; dsimp only [ζ']
        rw [dotProd_smul_left, ← mul_assoc, hs_sq, one_mul]; exact hpos_u
    | some a => cases y with
      | none =>
        have hau := (addPendant_adj_some_none S u a s).mp hxy; subst a
        rw [edgeSign_addPendant_some_none S u s]; dsimp only [ζ']
        rw [dotProd_smul_right, ← mul_assoc, hs_sq, one_mul]; exact hpos_u
      | some b =>
        have hab := (addPendant_adj_some_some S u a b s).mp hxy
        rw [edgeSign_addPendant_some_some S u s hab]; exact hw'.2 hab

end ElementaryProperties

end Papers.arxiv_2208_00149

end
