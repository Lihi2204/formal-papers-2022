module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Karpinski, "Hyperfiniteness of
   boundary actions of relatively hyperbolic groups", arXiv:2212.00236v1,
   https://arxiv.org/abs/2212.00236v1, DOI: https://doi.org/10.4171/ggd/813. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00236.GeodesicRayBundle

/-!
# Binary Label Coding, Minimal Infinite-Occurrence Matrices, and Distance Order
(`arXiv:2212.00236` §4)

Formalizes the first half of Section 4 of Chris Karpinski, *"Hyperfiniteness of boundary actions
of relatively hyperbolic groups"* (`arXiv:2212.00236`):

- **Binary coding of edge labels**: injective encoding `codedRayLabel : (ℕ → G) → (ℕ → List Bool)`
  of edge steps `(γ i)⁻¹ * γ (i + 1)` into finite binary strings (`List Bool`), invariance under
  left multiplication `codedRayLabel (fun i ↦ g * γ i) = codedRayLabel γ`, and unique recovery of a
  ray from its initial vertex and coded label (`eq_of_zero_eq_of_codedRayLabel_eq`).
- **Truncation-compatible order on `(2^n)^n`**: `BinaryMatrix n := Fin n → Fin n → Bool`, top-left
  restriction `restrictMatrix : BinaryMatrix (n + 1) → BinaryMatrix n`, sequence truncation
  `truncSeq : (ℕ → List Bool) → (n : ℕ) → BinaryMatrix n`, and a total order on `BinaryMatrix n`
  satisfying `restrictMatrix w < restrictMatrix v → w < v` (`matrixLt_of_restrictMatrix_lt`).
- **Minimal infinite-occurrence matrices $s_n^\eta$ (`\label{4.res}`)**: the set $C^\eta$,
  infinitely occurring matrices `occursInfOften`, existence via Proposition 5.8 of Marquis–Sabok
  and the Pigeonhole Principle (`exists_occursInfOften`), the `<_n`-minimal infinitely occurring
  matrix `minInfMatrix hrips η n`, **Proposition 4.2** (`restrictMatrix_minInfMatrix_succ`), and
  $G$-invariance `minInfMatrix_smul`.
- **Distance-monotone well-order on $G$, $T_n^\eta$, $g_n^\eta$, and $k_n^\eta$**: well-order
  `relDistLinearOrder` on $G$ with $g \le h \implies d(1, g) \le d(1, h)$, infinite subsets
  `tSet hrips η n`, minimal witnesses `gMin hrips η n`, and monotonicity `tSet_anti` and
  `kDist_mono`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2212_00236

/-! ### 1. Finite Binary Matrices and Truncation-Compatible Total Orders -/

section BinaryMatrices

/-- The type `(2^n)^n` of `n × n` binary matrices `Fin n → Fin n → Bool`. -/
abbrev BinaryMatrix (n : ℕ) : Type :=
  Fin n → Fin n → Bool

/-- Top-left `n × n` submatrix restriction `w|_n` of `w : BinaryMatrix (n + 1)`. -/
def restrictMatrix {n : ℕ} (w : BinaryMatrix (n + 1)) : BinaryMatrix n :=
  fun i j ↦ w i.castSucc j.castSucc

theorem restrictMatrix_def {n : ℕ} (w : BinaryMatrix (n + 1)) :
    restrictMatrix w = fun i j ↦ w i.castSucc j.castSucc := rfl

@[simp]
theorem restrictMatrix_apply {n : ℕ} (w : BinaryMatrix (n + 1)) (i j : Fin n) :
    restrictMatrix w i j = w i.castSucc j.castSucc := rfl

/-- Restriction `w|_n ∈ BinaryMatrix n` of an infinite sequence `w : ℕ → List Bool` of finite
binary strings, padded with `false` beyond the finite support of each string. -/
def truncSeq (w : ℕ → List Bool) (n : ℕ) : BinaryMatrix n :=
  fun i j ↦ (w i.1).getD j.1 false

theorem truncSeq_def (w : ℕ → List Bool) (n : ℕ) :
    truncSeq w n = fun i j ↦ (w i.1).getD j.1 false := rfl

@[simp]
theorem truncSeq_apply (w : ℕ → List Bool) (n : ℕ) (i j : Fin n) :
    truncSeq w n i j = (w i.1).getD j.1 false := rfl

@[simp]
theorem restrictMatrix_truncSeq (w : ℕ → List Bool) (n : ℕ) :
    restrictMatrix (truncSeq w (n + 1)) = truncSeq w n := rfl

/-- Flattens `w : BinaryMatrix n` recursively by `n × n` top-left blocks into `List Bool` so that
lexicographic comparison respects `restrictMatrix`. -/
def matrixKey : ∀ (n : ℕ), BinaryMatrix n → List Bool
  | 0, _ => []
  | n + 1, w =>
      matrixKey n (restrictMatrix w) ++
        List.ofFn (fun i : Fin (n + 1) ↦ w i (Fin.last n)) ++
        List.ofFn (fun j : Fin n ↦ w (Fin.last n) j.castSucc)

theorem matrixKey_length : ∀ (n : ℕ) (w : BinaryMatrix n), (matrixKey n w).length = n * n
  | 0, _ => rfl
  | n + 1, w => by
      simp only [matrixKey, List.length_append, List.length_ofFn, matrixKey_length n]
      ring

private lemma list_append_inj_of_length_eq {α : Type*} {a₁ a₂ b₁ b₂ : List α}
    (hlen : a₁.length = a₂.length) (happ : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => exact ⟨rfl, happ⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq, List.cons_append, List.cons.injEq] at hlen happ
      obtain ⟨rfl, hrest⟩ := happ
      obtain ⟨rfl, rfl⟩ := ih hlen hrest
      exact ⟨rfl, rfl⟩

theorem matrixKey_injective : ∀ (n : ℕ), Function.Injective (matrixKey n)
  | 0, w, v, _ => by
    ext i; exact Fin.elim0 i
  | n + 1, w, v, h => by
    have hlen1 : (matrixKey n (restrictMatrix w) ++
        List.ofFn (fun i : Fin (n + 1) ↦ w i (Fin.last n))).length =
        (matrixKey n (restrictMatrix v) ++
        List.ofFn (fun i : Fin (n + 1) ↦ v i (Fin.last n))).length := by
      simp [matrixKey_length]
    obtain ⟨h12, h3⟩ := list_append_inj_of_length_eq hlen1 h
    have hlen0 : (matrixKey n (restrictMatrix w)).length =
        (matrixKey n (restrictMatrix v)).length := by
      simp [matrixKey_length]
    obtain ⟨h1, h2⟩ := list_append_inj_of_length_eq hlen0 h12
    have hres : restrictMatrix w = restrictMatrix v := matrixKey_injective n h1
    have hcol : (fun i : Fin (n + 1) ↦ w i (Fin.last n)) =
        (fun i : Fin (n + 1) ↦ v i (Fin.last n)) := List.ofFn_inj.mp h2
    have hrow : (fun j : Fin n ↦ w (Fin.last n) j.castSucc) =
        (fun j : Fin n ↦ v (Fin.last n) j.castSucc) := List.ofFn_inj.mp h3
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact congrFun hcol (Fin.last n)
      · exact congrFun hrow j'
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact congrFun hcol i'.castSucc
      · exact congrFun (congrFun hres i') j'

/-- Total order on `BinaryMatrix n` pulled back from lexicographic order on `matrixKey n`. -/
@[instance_reducible] def matrixLinearOrder (n : ℕ) : LinearOrder (BinaryMatrix n) :=
  LinearOrder.lift' (matrixKey n) (matrixKey_injective n)

private lemma list_append_lt_of_lt_of_length_eq {α : Type*} [LinearOrder α]
    {a₁ a₂ b₁ b₂ : List α} (hlen : a₁.length = a₂.length) (hlt : a₁ < a₂) :
    a₁ ++ b₁ < a₂ ++ b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => exact (lt_irrefl [] hlt).elim
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      change List.Lex (· < ·) (x :: xs) (y :: ys) at hlt
      change List.Lex (· < ·) (x :: xs ++ b₁) (y :: ys ++ b₂)
      cases hlt with
      | rel hxy => exact List.Lex.rel hxy
      | cons hxs => exact List.Lex.cons (ih hlen hxs)

/-- Compatibility of the total orders `<_n` with restriction:
$w|_n <_n v|_n \implies w <_{n+1} v$. -/
theorem matrixLt_of_restrictMatrix_lt {n : ℕ} {w v : BinaryMatrix (n + 1)}
    (hlt : @LT.lt (BinaryMatrix n) (matrixLinearOrder n).toLT
      (restrictMatrix w) (restrictMatrix v)) :
    @LT.lt (BinaryMatrix (n + 1)) (matrixLinearOrder (n + 1)).toLT w v := by
  change matrixKey (n + 1) w < matrixKey (n + 1) v
  simp only [matrixKey, List.append_assoc]
  refine list_append_lt_of_lt_of_length_eq ?_ hlt
  simp [matrixKey_length]

end BinaryMatrices

/-! ### 2. Binary Coding of Geodesic Ray Labels -/

section RayLabelCoding

variable {G : Type*} [Group G] [Countable G]

/-- Canonical countable enumeration of `G` used to code edge labels into `List Bool`. -/
@[instance_reducible] noncomputable def groupEncodable : Encodable G :=
  Encodable.ofCountable G

/-- Binary coding `lab(γ) : ℕ → List Bool` of a sequence `γ : ℕ → G`, encoding each step
`(γ i)⁻¹ * γ (i + 1)` injectively as a finite binary list. -/
noncomputable def codedRayLabel (γ : ℕ → G) (i : ℕ) : List Bool :=
  List.replicate (@Encodable.encode G groupEncodable ((γ i)⁻¹ * γ (i + 1))) true

theorem codedRayLabel_def (γ : ℕ → G) (i : ℕ) :
    codedRayLabel γ i =
      List.replicate (@Encodable.encode G groupEncodable ((γ i)⁻¹ * γ (i + 1))) true := rfl

/-- Left multiplication by `g : G` preserves `codedRayLabel`. -/
@[simp]
theorem codedRayLabel_leftMul (g : G) (γ : ℕ → G) :
    codedRayLabel (fun i ↦ g * γ i) = codedRayLabel γ := by
  funext i
  simp only [codedRayLabel, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- A ray `γ : ℕ → G` is uniquely determined by its basepoint `γ 0` and its coded label
`codedRayLabel γ`. -/
theorem eq_of_zero_eq_of_codedRayLabel_eq {γ₁ γ₂ : ℕ → G}
    (h0 : γ₁ 0 = γ₂ 0) (hlab : codedRayLabel γ₁ = codedRayLabel γ₂) :
    γ₁ = γ₂ := by
  funext i
  induction i with
  | zero => exact h0
  | succ i ih =>
    have hi : codedRayLabel γ₁ i = codedRayLabel γ₂ i := congrFun hlab i
    simp only [codedRayLabel_def, List.replicate_inj] at hi
    have hstep : (γ₁ i)⁻¹ * γ₁ (i + 1) = (γ₂ i)⁻¹ * γ₂ (i + 1) :=
      @Encodable.encode_injective G groupEncodable _ _ hi.1
    rw [ih] at hstep
    exact mul_left_cancel hstep

/-- `codedRayLabel : (ℕ → G) → (ℕ → List Bool)` is continuous when `G` and `List Bool` carry
the discrete topology. -/
theorem continuous_codedRayLabel [TopologicalSpace G] [DiscreteTopology G] :
    @Continuous (ℕ → G) (ℕ → List Bool) Pi.topologicalSpace
      (@Pi.topologicalSpace ℕ (fun _ ↦ List Bool) (fun _ ↦ ⊥)) codedRayLabel := by
  let _ : TopologicalSpace (List Bool) := ⊥
  have _ : DiscreteTopology (List Bool) := ⟨rfl⟩
  refine continuous_pi fun i ↦ ?_
  have hc : Continuous fun γ : ℕ → G ↦ (γ i, γ (i + 1)) :=
    (continuous_apply (A := fun _ : ℕ ↦ G) i).prodMk
      (continuous_apply (A := fun _ : ℕ ↦ G) (i + 1))
  exact (continuous_of_discreteTopology
    (f := fun p : G × G ↦
      List.replicate (@Encodable.encode G groupEncodable (p.1⁻¹ * p.2)) true)).comp hc

end RayLabelCoding

/-! ### 3. Minimal Infinite-Occurrence Matrices $s_n^\eta$ (Proposition 4.2) -/

section MinInfMatrix

variable {G : Type*} [Group G] [Countable G] {κ : Type*}

/-- The set $C^\eta \subseteq G \times \Sigma n : \mathbb{N}, (2^n)^n$ of pairs
$(g, \mathrm{lab}(\gamma)|_n)$ with $g \in \mathrm{Geo}_1(1, \eta)$ and
$\gamma \in \mathrm{CGR}(g, \eta)$. -/
noncomputable def cEtaSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) : Set (G × Σ n : ℕ, BinaryMatrix n) :=
  {p | ∃ (g : G) (n : ℕ) (γ : ℕ → G),
    p = (g, ⟨n, truncSeq (codedRayLabel γ) n⟩) ∧
      g ∈ geoOneSet hrips 1 η ∧ γ ∈ cgrSet hrips g η}

/-- Predicate that `s : BinaryMatrix n` occurs infinitely often in $C^\eta$. -/
noncomputable def occursInfOften {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) (s : BinaryMatrix n) : Prop :=
  {g : G | g ∈ geoOneSet hrips 1 η ∧
    ∃ γ ∈ cgrSet hrips g η, truncSeq (codedRayLabel γ) n = s}.Infinite

theorem occursInfOften_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) (s : BinaryMatrix n) :
    occursInfOften hrips η n s =
      {g : G | g ∈ geoOneSet hrips 1 η ∧
        ∃ γ ∈ cgrSet hrips g η, truncSeq (codedRayLabel γ) n = s}.Infinite := rfl

/-- For every $\eta \in \partial \hat{\Gamma}$ and $n \in \mathbb{N}$, there exists
$s \in (2^n)^n$ occurring infinitely often in $C^\eta$. -/
theorem exists_occursInfOften {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) :
    ∃ s : BinaryMatrix n, occursInfOften hrips η n s := by
  obtain ⟨γ₀, hγ₀⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips 1 η
  have hΞ_fin : (horoLimitSet hrips η).Finite :=
    (SimpleGraph.finite_horoLimitSet_and_ncard_le hrips 1 η fun i ↦ by
      obtain ⟨hfin, hle⟩ := finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips 1 η i
      rw [← cgrSet_def, ← hfin.cast_ncard_eq]
      exact ENat.natCast_le_natCast.mpr hle).1
  have hdiff_fin : (Set.range γ₀ \ geoOneSet hrips 1 η).Finite :=
    SimpleGraph.finite_range_diff_modifiedGeodesicRayBundle hrips 1 1 hΞ_fin hγ₀
  have hγ₀_inj : Function.Injective γ₀ := fun k₁ k₂ hk ↦ by
    have hd := hγ₀.1 k₁ k₂
    rw [hk, SimpleGraph.dist_self, Nat.dist_eq_max_sub_min] at hd
    rcases le_total k₁ k₂ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle] at hd; omega
    · rw [max_eq_left hle, min_eq_right hle] at hd; omega
  have hnot_eq : {k : ℕ | γ₀ k ∉ geoOneSet hrips 1 η} =
      γ₀ ⁻¹' (Set.range γ₀ \ geoOneSet hrips 1 η) := by
    ext k; simp
  have hnot_fin : {k : ℕ | γ₀ k ∉ geoOneSet hrips 1 η}.Finite := by
    rw [hnot_eq]
    exact hdiff_fin.preimage fun k₁ _ k₂ _ hk ↦ hγ₀_inj hk
  obtain ⟨N, hN⟩ := hnot_fin.bddAbove
  let φ : ℕ → BinaryMatrix n := fun k ↦ truncSeq (codedRayLabel (fun i ↦ γ₀ (k + i))) n
  obtain ⟨s, hs_inf⟩ :=
    Finite.exists_infinite_fiber (f := fun k : Set.Ici (N + 1) ↦ φ k.1)
  have hs_set_inf : {k : Set.Ici (N + 1) | φ k.1 = s}.Infinite :=
    Set.infinite_coe_iff.mp hs_inf
  refine ⟨s, ?_⟩
  have hsub : (fun k : Set.Ici (N + 1) ↦ γ₀ k.1) '' {k : Set.Ici (N + 1) | φ k.1 = s} ⊆
      {g : G | g ∈ geoOneSet hrips 1 η ∧
        ∃ γ ∈ cgrSet hrips g η, truncSeq (codedRayLabel γ) n = s} := by
    rintro _ ⟨⟨k, hkN⟩, hk_eq, rfl⟩
    have hk_mem : γ₀ k ∈ geoOneSet hrips 1 η := by
      by_contra hnot
      have hle : k ≤ N := hN hnot
      have hkN' : N + 1 ≤ k := hkN
      omega
    refine ⟨hk_mem, fun i ↦ γ₀ (k + i), ?_, hk_eq⟩
    refine ⟨hγ₀.1.shift k, rfl, ?_⟩
    exact (hγ₀.1.limit_shift hrips 1 k).trans hγ₀.2.2
  refine (hs_set_inf.image (fun a _ b _ hab ↦ Subtype.ext (hγ₀_inj hab))).mono hsub

/-- The `<_n`-minimal matrix $s_n^\eta \in (2^n)^n$ occurring infinitely often in $C^\eta$. -/
noncomputable def minInfMatrix {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) : BinaryMatrix n :=
  let _ : LinearOrder (BinaryMatrix n) := matrixLinearOrder n
  let S : Finset (BinaryMatrix n) :=
    (Set.toFinite {s : BinaryMatrix n | occursInfOften hrips η n s}).toFinset
  S.min' (by
    obtain ⟨s, hs⟩ := exists_occursInfOften hX_fin hX_gen hslim hrips η n
    exact ⟨s, (Set.Finite.mem_toFinset _).mpr hs⟩)

theorem occursInfOften_minInfMatrix {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) :
    occursInfOften hrips η n (minInfMatrix hX_fin hX_gen hslim hrips η n) := by
  let _ : LinearOrder (BinaryMatrix n) := matrixLinearOrder n
  have hmem := Finset.min'_mem
    (Set.toFinite {s : BinaryMatrix n | occursInfOften hrips η n s}).toFinset
    (by
      obtain ⟨s, hs⟩ := exists_occursInfOften hX_fin hX_gen hslim hrips η n
      exact ⟨s, (Set.Finite.mem_toFinset _).mpr hs⟩)
  exact (Set.Finite.mem_toFinset _).mp hmem

theorem minInfMatrix_le_of_occursInfOften {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) {s : BinaryMatrix n}
    (hs : occursInfOften hrips η n s) :
    @LE.le (BinaryMatrix n) (matrixLinearOrder n).toLE
      (minInfMatrix hX_fin hX_gen hslim hrips η n) s := by
  let _ : LinearOrder (BinaryMatrix n) := matrixLinearOrder n
  exact Finset.min'_le _ s ((Set.Finite.mem_toFinset _).mpr hs)

/-- **Proposition 4.2 (`\label{4.res}`)**: For each $n \in \mathbb{N}$ and
$\eta \in \partial \hat{\Gamma}$, $(s_{n+1}^\eta)|_n = s_n^\eta$. -/
theorem restrictMatrix_minInfMatrix_succ {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) :
    restrictMatrix (minInfMatrix hX_fin hX_gen hslim hrips η (n + 1)) =
      minInfMatrix hX_fin hX_gen hslim hrips η n := by
  let sₙ := minInfMatrix hX_fin hX_gen hslim hrips η n
  let sₙ₁ := minInfMatrix hX_fin hX_gen hslim hrips η (n + 1)
  have hres_inf : occursInfOften hrips η n (restrictMatrix sₙ₁) := by
    refine (occursInfOften_minInfMatrix hX_fin hX_gen hslim hrips η (n + 1)).mono ?_
    rintro g ⟨hg, γ, hγ, htrunc⟩
    exact ⟨hg, γ, hγ, by rw [← restrictMatrix_truncSeq, htrunc]⟩
  have hle : @LE.le (BinaryMatrix n) (matrixLinearOrder n).toLE sₙ (restrictMatrix sₙ₁) :=
    minInfMatrix_le_of_occursInfOften hX_fin hX_gen hslim hrips η n hres_inf
  rcases @eq_or_lt_of_le (BinaryMatrix n) (matrixLinearOrder n).toPartialOrder _ _ hle with
    heq | hlt
  · exact heq.symm
  · exfalso
    let A := {g : G | g ∈ geoOneSet hrips 1 η ∧
      ∃ γ ∈ cgrSet hrips g η, truncSeq (codedRayLabel γ) n = sₙ}
    have hA_inf : A.Infinite := occursInfOften_minInfMatrix hX_fin hX_gen hslim hrips η n
    have : Infinite A := Set.infinite_coe_iff.mpr hA_inf
    let ψ : A → BinaryMatrix (n + 1) := fun a ↦
      truncSeq (codedRayLabel (Classical.choose a.2.2)) (n + 1)
    obtain ⟨s', hs'_inf⟩ := Finite.exists_infinite_fiber (f := ψ)
    have hs'_set_inf : {a : A | ψ a = s'}.Infinite := Set.infinite_coe_iff.mp hs'_inf
    have hs'_occ : occursInfOften hrips η (n + 1) s' := by
      refine (hs'_set_inf.image (fun a _ b _ hab ↦ Subtype.ext hab)).mono ?_
      rintro _ ⟨⟨g, hg_mem, hg_ex⟩, hψ_eq, rfl⟩
      exact ⟨hg_mem, Classical.choose hg_ex, (Classical.choose_spec hg_ex).1, hψ_eq⟩
    have hs'_res : restrictMatrix s' = sₙ := by
      obtain ⟨⟨g, hg_mem, hg_ex⟩, hψ_eq⟩ := hs'_set_inf.nonempty
      change truncSeq (codedRayLabel (Classical.choose hg_ex)) (n + 1) = s' at hψ_eq
      rw [← hψ_eq, restrictMatrix_truncSeq]
      exact (Classical.choose_spec hg_ex).2
    have hs'_lt : @LT.lt (BinaryMatrix (n + 1)) (matrixLinearOrder (n + 1)).toLT s' sₙ₁ :=
      matrixLt_of_restrictMatrix_lt (hs'_res ▸ hlt)
    exact @not_lt_of_ge (BinaryMatrix (n + 1)) (matrixLinearOrder (n + 1)).toPreorder _ _
      (minInfMatrix_le_of_occursInfOften hX_fin hX_gen hslim hrips η (n + 1) hs'_occ) hs'_lt

/-- Left-invariance of infinite-occurrence matrices: $s_n^{g \cdot \eta} = s_n^\eta$ for every
$g \in G$, $\eta \in \partial \hat{\Gamma}$, and $n \in \mathbb{N}$ (Lemma 4.17, Step 1). -/
theorem minInfMatrix_smul {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (g : G) (η : RelCayleyBoundary hrips) (n : ℕ) :
    let _ := relBoundaryAction hrips
    minInfMatrix hX_fin hX_gen hslim hrips (g • η) n =
      minInfMatrix hX_fin hX_gen hslim hrips η n := by
  let _ := relBoundaryAction hrips
  have h_occ_iff : ∀ s : BinaryMatrix n,
      occursInfOften hrips (g • η) n s ↔ occursInfOften hrips η n s := by
    intro s
    let φ := Group.relCayleyLeftMulIso X H g
    have himg : φ '' geoOneSet hrips 1 η = geoOneSet hrips g (g • η) := by
      rw [geoOneSet_def, geoOneSet_def]
      simpa [φ, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
        relBoundaryHomeomorph_def] using
        SimpleGraph.iso_image_modifiedGeodesicRayBundle hrips 1 1 φ η
    have hsymm : (symmDiff (geoOneSet hrips g (g • η)) (geoOneSet hrips 1 (g • η))).Finite :=
      finite_symmDiff_geoOneSet hX_fin hX_gen hslim hrips g 1 (g • η)
    have hcgr_iff : ∀ y : G,
        (∃ γ ∈ cgrSet hrips y η, truncSeq (codedRayLabel γ) n = s) ↔
        (∃ γ' ∈ cgrSet hrips (g * y) (g • η), truncSeq (codedRayLabel γ') n = s) := by
      intro y
      have hmap := SimpleGraph.map_cgrSet_of_iso φ hrips hrips 1 1 y η
      constructor
      · rintro ⟨γ, hγ, hlab⟩
        refine ⟨fun i ↦ g * γ i, ?_, ?_⟩
        · have hmem : (fun i ↦ φ (γ i)) ∈
              SimpleGraph.cgrSet hrips 1 (φ y) (relBoundaryHomeomorph hrips g η) := by
            rw [relBoundaryHomeomorph_def, ← hmap]; exact ⟨γ, hγ, rfl⟩
          simpa [φ, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
            cgrSet_def] using hmem
        · rw [codedRayLabel_leftMul]; exact hlab
      · rintro ⟨γ', hγ', hlab⟩
        have hmem : γ' ∈
            SimpleGraph.cgrSet hrips 1 (φ y) (relBoundaryHomeomorph hrips g η) := by
          simpa [φ, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
            cgrSet_def] using hγ'
        rw [relBoundaryHomeomorph_def, ← hmap] at hmem
        obtain ⟨γ, hγ, hγ_eq⟩ := hmem
        refine ⟨γ, hγ, ?_⟩
        have hγ_fun : (fun i ↦ g * γ i) = γ' := by
          funext i; exact congrFun hγ_eq i
        rw [← codedRayLabel_leftMul g γ, hγ_fun]
        exact hlab
    let B₁ := {y : G | y ∈ geoOneSet hrips 1 η ∧
      ∃ γ ∈ cgrSet hrips y η, truncSeq (codedRayLabel γ) n = s}
    let B₂ := {z : G | z ∈ geoOneSet hrips 1 (g • η) ∧
      ∃ γ' ∈ cgrSet hrips z (g • η), truncSeq (codedRayLabel γ') n = s}
    have hdiff12 : ((fun y ↦ g * y) '' B₁ \ B₂).Finite := by
      refine hsymm.subset ?_
      rintro _ ⟨⟨y, ⟨hy_geo, hy_cgr⟩, rfl⟩, hz_not⟩
      refine Set.mem_symmDiff.mpr (Or.inl ⟨?_, fun h1 ↦ hz_not ⟨h1, (hcgr_iff y).mp hy_cgr⟩⟩)
      rw [← himg]
      exact ⟨y, hy_geo, rfl⟩
    have hdiff21 : (B₂ \ (fun y ↦ g * y) '' B₁).Finite := by
      refine hsymm.subset ?_
      rintro z ⟨⟨hz_geo1, hz_cgr⟩, hz_not⟩
      refine Set.mem_symmDiff.mpr (Or.inr ⟨hz_geo1, fun hz_geog ↦ hz_not ?_⟩)
      rw [← himg] at hz_geog
      obtain ⟨y, hy_geo, rfl⟩ := hz_geog
      exact ⟨y, ⟨hy_geo, (hcgr_iff y).mpr hz_cgr⟩, rfl⟩
    constructor
    · intro hB₂
      change B₂.Infinite at hB₂
      have himg_inf : ((fun y ↦ g * y) '' B₁).Infinite := by
        by_contra himg_fin
        rw [Set.not_infinite] at himg_fin
        refine hB₂ ((himg_fin.union hdiff21).subset fun z hz ↦ ?_)
        by_cases h : z ∈ (fun y ↦ g * y) '' B₁
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩
      exact himg_inf.of_image _
    · intro hB₁
      change B₁.Infinite at hB₁
      have himg_inf : ((fun y ↦ g * y) '' B₁).Infinite :=
        hB₁.image (fun _ _ _ _ hab ↦ mul_left_cancel hab)
      change B₂.Infinite
      by_contra hB₂_fin
      rw [Set.not_infinite] at hB₂_fin
      refine himg_inf ((hB₂_fin.union hdiff12).subset fun z hz ↦ ?_)
      by_cases h : z ∈ B₂
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
  refine @le_antisymm (BinaryMatrix n) (matrixLinearOrder n).toPartialOrder _ _ ?_ ?_
  · exact minInfMatrix_le_of_occursInfOften hX_fin hX_gen hslim hrips (g • η) n
      ((h_occ_iff _).mpr (occursInfOften_minInfMatrix hX_fin hX_gen hslim hrips η n))
  · exact minInfMatrix_le_of_occursInfOften hX_fin hX_gen hslim hrips η n
      ((h_occ_iff _).mp (occursInfOften_minInfMatrix hX_fin hX_gen hslim hrips (g • η) n))

end MinInfMatrix

/-! ### 4. Distance-Monotone Well-Order on $G$, $T_n^\eta$, $g_n^\eta$, and $k_n^\eta$ -/

section DistanceOrderAndMinWitness

variable {G : Type*} [Group G] [Countable G] {κ : Type*}

/-- Key `g ↦ (d(1, g), encode g)` inducing a well-order on `G` compatible with word distance
`d(1, g)` in `RelCayleyGraph X H`. -/
noncomputable def relDistKey (X : Set G) (H : κ → Subgroup G) (g : G) : ℕ ×ₗ ℕ :=
  toLex ((RelCayleyGraph X H).dist 1 g, @Encodable.encode G groupEncodable g)

theorem relDistKey_injective (X : Set G) (H : κ → Subgroup G) :
    Function.Injective (relDistKey X H) := by
  intro g₁ g₂ h
  have h2 := congrArg (fun p : ℕ ×ₗ ℕ ↦ (ofLex p).2) h
  exact @Encodable.encode_injective G groupEncodable _ _ h2

/-- Distance-monotone well-order on `G` pulled back along `relDistKey X H`. -/
@[instance_reducible] noncomputable def relDistLinearOrder (X : Set G) (H : κ → Subgroup G) :
    LinearOrder G :=
  LinearOrder.lift' (relDistKey X H) (relDistKey_injective X H)

theorem relDistWellFoundedLT (X : Set G) (H : κ → Subgroup G) :
    @WellFoundedLT G (relDistLinearOrder X H).toLT :=
  InvImage.wf (relDistKey X H) wellFounded_lt

/-- Monotonicity of `relDistLinearOrder`: $g \le h \implies d_{\hat{\Gamma}}(1, g) \le
d_{\hat{\Gamma}}(1, h)$. -/
theorem relDist_le_of_relDistLE (X : Set G) (H : κ → Subgroup G) {g h : G}
    (hle : @LE.le G (relDistLinearOrder X H).toLE g h) :
    (RelCayleyGraph X H).dist 1 g ≤ (RelCayleyGraph X H).dist 1 h := by
  change relDistKey X H g ≤ relDistKey X H h at hle
  rw [Prod.Lex.le_iff] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- The set $T_n^\eta = \{g \in \mathrm{Geo}_1(1, \eta) : (g, s_n^\eta) \in C^\eta\}$. -/
noncomputable def tSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) : Set G :=
  {g : G | g ∈ geoOneSet hrips 1 η ∧
    ∃ γ ∈ cgrSet hrips g η,
      truncSeq (codedRayLabel γ) n = minInfMatrix hX_fin hX_gen hslim hrips η n}

@[simp]
theorem mem_tSet_iff {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) (g : G) :
    g ∈ tSet hX_fin hX_gen hslim hrips η n ↔
      g ∈ geoOneSet hrips 1 η ∧
        ∃ γ ∈ cgrSet hrips g η,
          truncSeq (codedRayLabel γ) n = minInfMatrix hX_fin hX_gen hslim hrips η n :=
  Iff.rfl

theorem tSet_infinite {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) :
    (tSet hX_fin hX_gen hslim hrips η n).Infinite :=
  occursInfOften_minInfMatrix hX_fin hX_gen hslim hrips η n

theorem tSet_nonempty {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) :
    (tSet hX_fin hX_gen hslim hrips η n).Nonempty :=
  (tSet_infinite hX_fin hX_gen hslim hrips η n).nonempty

/-- Antitonicity $T_{n+1}^\eta \subseteq T_n^\eta$ from Proposition 4.2. -/
theorem tSet_succ_subset {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) :
    tSet hX_fin hX_gen hslim hrips η (n + 1) ⊆ tSet hX_fin hX_gen hslim hrips η n := by
  rintro g ⟨hg_geo, γ, hγ, hlab⟩
  refine ⟨hg_geo, γ, hγ, ?_⟩
  rw [← restrictMatrix_truncSeq, hlab, restrictMatrix_minInfMatrix_succ]

theorem tSet_anti {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) :
    Antitone (tSet hX_fin hX_gen hslim hrips η) :=
  antitone_nat_of_succ_le fun n ↦ tSet_succ_subset hX_fin hX_gen hslim hrips η n

/-- The minimal element $g_n^\eta = \min T_n^\eta$ with respect to `relDistLinearOrder`. -/
noncomputable def gMin {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) : G :=
  @WellFounded.min G (relDistLinearOrder X H).lt (relDistWellFoundedLT X H)
    (tSet hX_fin hX_gen hslim hrips η n) (tSet_nonempty hX_fin hX_gen hslim hrips η n)

theorem gMin_mem_tSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) :
    gMin hX_fin hX_gen hslim hrips η n ∈ tSet hX_fin hX_gen hslim hrips η n :=
  @WellFounded.min_mem G (relDistLinearOrder X H).lt (relDistWellFoundedLT X H) _ _

theorem gMin_le_of_mem_tSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) {g : G}
    (hg : g ∈ tSet hX_fin hX_gen hslim hrips η n) :
    @LE.le G (relDistLinearOrder X H).toLE (gMin hX_fin hX_gen hslim hrips η n) g := by
  let _ : LinearOrder G := relDistLinearOrder X H
  exact not_lt.mp fun hlt ↦
    @WellFounded.not_lt_min G (relDistLinearOrder X H).lt (relDistWellFoundedLT X H)
      (tSet hX_fin hX_gen hslim hrips η n) g hg hlt

/-- The distance $k_n^\eta = d_{\hat{\Gamma}}(1, g_n^\eta)$. -/
noncomputable def kDist {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) : ℕ :=
  (RelCayleyGraph X H).dist 1 (gMin hX_fin hX_gen hslim hrips η n)

/-- Monotonicity of $(k_n^\eta)_{n \in \mathbb{N}}$. -/
theorem kDist_mono {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) :
    Monotone (kDist hX_fin hX_gen hslim hrips η) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  refine relDist_le_of_relDistLE X H ?_
  exact gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips η n
    (tSet_succ_subset hX_fin hX_gen hslim hrips η n
      (gMin_mem_tSet hX_fin hX_gen hslim hrips η (n + 1)))

end DistanceOrderAndMinWitness

end Papers.arxiv_2212_00236
