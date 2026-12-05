module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2201_02481.NeighborlyGraphs
public import Papers.arxiv_2201_02481.WeightedMonomialQuotient
public import TauCeti.RingTheory.PowerSeries.PiTopology

/-! # Infinite Monomial Polarization, Truncated Algebras, and Hilbert-Poincare Limits
Section 2.3 (`main.tex` lines 344–383, Equation (4) ) of Mohsen and Mourtada
(`arXiv:2201.02481v1`): $\mathcal{P}_i$, $R_i$, polarization, $R_{i, n}$, $\mathcal{P}_{i, n}$,
colimit universal property, stabilization, and infinite polarization.
## Source correspondence
* Section 2.3 (`arXiv:2201.02481v1`, `main.tex` lines 344–383, Equation (4) ):
  `Papers.arxiv_2201_02481.polarizedGrading`, `Papers.arxiv_2201_02481.UnpolarizedRing`,
  `Papers.arxiv_2201_02481.edgeIdeal_infiniteNeighborlyGraph_eq_span_polarize`,
  `Papers.arxiv_2201_02481.existsUnique_algHom_of_truncUnpolarized`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_truncUnpolarized_eq_mul_prod`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarized_mul_tprod`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarized_eq_mul_invOfUnit`.
## Formalization Notes
None. -/
public section
namespace Papers.arxiv_2201_02481
open MvPolynomial SimpleGraph TauCeti.GradedAlgebra
open scoped PowerSeries PowerSeries.WithPiTopology
attribute [local instance] MvPolynomial.weightedGradedAlgebra
private lemma monomial_single_add_single_eq_X_mul_X {σ K : Type*} [CommSemiring K] (u v : σ) :
    monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) = X u * X v := by
  rw [← one_mul (1 : K), ← monomial_mul_monomial, ← pow_one (X u), ← pow_one (X v),
    X_pow_eq_monomial, X_pow_eq_monomial]
private lemma monomial_two_nsmul_single_eq_X_sq {σ K : Type*} [CommSemiring K] (u : σ) :
    monomial (2 • Finsupp.single u 1) (1 : K) = (X u : MvPolynomial σ K) ^ 2 := by
  simp [← X_pow_eq_monomial]
private lemma single_add_single_le_one {σ : Type*} {u v : σ} (huv : u ≠ v) (x : σ) :
    (Finsupp.single u 1 + Finsupp.single v 1 : σ →₀ ℕ) x ≤ 1 := by
  classical
  simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs with h1 h2
  · exact False.elim (huv (h1.trans h2.symm))
  all_goals omega
private lemma part_finite_sublevel (m : ℕ) : {v : PartVertex | v.part ≤ m}.Finite :=
  (((Set.finite_Iic m).image PartVertex.x).union ((Set.finite_Iic m).image PartVertex.y)).subset
    fun v hv ↦ by cases v with | x j => exact .inl ⟨j, hv, rfl⟩ | y k => exact .inr ⟨k, hv, rfl⟩
private lemma mapDomain_apply_inj {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (d : σ →₀ ℕ) (a : σ) : (d.mapDomain f) (f a) = d a :=
  Finsupp.mapDomain_apply' Set.univ d (Set.subset_univ _) hf.injOn (Set.mem_univ a)
private lemma weight_mapDomain_eq {σ τ : Type*} (w : τ → ℕ) (f : σ → τ) (d : σ →₀ ℕ) :
    Finsupp.weight w (d.mapDomain f) = Finsupp.weight (w ∘ f) d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)
private lemma finrank_quotientPiece_congr_ideal {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) {I₁ I₂ : Ideal A} (hI : I₁ = I₂) (h : ℕ) :
    Module.finrank K (quotientPiece 𝒜 I₁ h) = Module.finrank K (quotientPiece 𝒜 I₂ h) :=
  hI ▸ rfl
private lemma finrank_quotientPiece_eq_of_injective {σ τ K : Type*} [Field K] {w₁ : σ → ℕ}
    {w₂ : τ → ℕ} {f : σ → τ} (hf : Function.Injective f) (hw : w₂ ∘ f = w₁)
    {G₁ : Set (σ →₀ ℕ)} {G₂ : Set (τ →₀ ℕ)} (hG_fwd : Finsupp.mapDomain f '' G₁ ⊆ G₂) {h n : ℕ}
    (hhn : h ≤ n) (hsupp : ∀ v : τ, w₂ v ≤ n → v ∈ Set.range f)
    (hG_bwd : ∀ d : τ →₀ ℕ, (∀ v : τ, 1 ≤ d v → w₂ v ≤ n) →
      ∀ β ∈ G₂, β ≤ d → ∃ α ∈ G₁, α.mapDomain f = β) :
    Module.finrank K (quotientPiece (weightedHomogeneousSubmodule K w₁)
      (Ideal.span ((fun α ↦ monomial α (1 : K)) '' G₁)) h) = Module.finrank K (quotientPiece
      (weightedHomogeneousSubmodule K w₂) (Ideal.span ((fun β ↦ monomial β (1 : K)) '' G₂)) h) := by
  classical
  have hle_wt (d : τ →₀ ℕ) (hd : Finsupp.weight w₂ d = h) (v : τ) (hv : 1 ≤ d v) : w₂ v ≤ n := by
    have hcoord : d v * w₂ v ≤ Finsupp.weight w₂ d := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      simpa only [smul_eq_mul] using Finset.single_le_sum (fun a _ ↦ Nat.zero_le (d a • w₂ a))
        (Finsupp.mem_support_iff.mpr (by omega))
    have := (Nat.le_mul_of_pos_left (w₂ v) hv).trans hcoord; omega
  have hmem_iff (d : σ →₀ ℕ) (hd : Finsupp.weight w₁ d = h) :
      monomial (d.mapDomain f) (1 : K) ∈ Ideal.span ((fun β ↦ monomial β (1 : K)) '' G₂) ↔
        monomial d (1 : K) ∈ Ideal.span ((fun α ↦ monomial α (1 : K)) '' G₁) := by
    rw [mem_ideal_span_monomial_image, mem_ideal_span_monomial_image]
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton, forall_eq]
    refine ⟨fun ⟨β, hβ, hle⟩ ↦ ?_, fun ⟨α, hα, hle⟩ ↦
      ⟨α.mapDomain f, hG_fwd ⟨α, hα, rfl⟩, Finsupp.mapDomain_mono hle⟩⟩
    obtain ⟨α, hα, rfl⟩ := hG_bwd (d.mapDomain f)
      (hle_wt _ (by rw [weight_mapDomain_eq, hw]; exact hd)) β hβ hle
    exact ⟨α, hα, fun u ↦ by simpa only [mapDomain_apply_inj hf] using hle (f u)⟩
  let invExp (d : τ →₀ ℕ) : σ →₀ ℕ := d.comapDomain f hf.injOn
  have hmap_inv (d : τ →₀ ℕ) (hd : Finsupp.weight w₂ d = h) : (invExp d).mapDomain f = d := by
    ext v; by_cases hv : v ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hv; rw [mapDomain_apply_inj hf]; exact Finsupp.comapDomain_apply _ _ _ _
    · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.notMem_support_iff.mp fun hs ↦
        hv (hsupp v (hle_wt d hd v (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))))]
      exact hv
  exact LinearEquiv.finrank_eq <| quotientPieceEquivOfStandardWeightIdxEquiv
    (isMonomialIdeal_span_monomial_image G₁) (isMonomialIdeal_span_monomial_image G₂)
    { toFun := fun d ↦ ⟨d.1.mapDomain f, by rw [weight_mapDomain_eq, hw]; exact d.2.1,
        (hmem_iff d.1 d.2.1).not.mpr d.2.2⟩
      invFun := fun d ↦ ⟨invExp d.1,
        by rw [← hw, ← weight_mapDomain_eq, hmap_inv d.1 d.2.1]; exact d.2.1,
        fun hm ↦ d.2.2 (hmap_inv d.1 d.2.1 ▸ (hmem_iff _
          (by rw [← hw, ← weight_mapDomain_eq, hmap_inv d.1 d.2.1]; exact d.2.1)).mpr hm)⟩
      left_inv := fun d ↦ Subtype.ext <| by
        ext u; change (d.1.mapDomain f) (f u) = d.1 u; exact mapDomain_apply_inj hf d.1 u
      right_inv := fun d ↦ Subtype.ext (hmap_inv d.1 d.2.1) }

/-! ### 1. Weighted graded edge ring $\mathcal{P}_i$ -/
/-- Weight function $w(x_j) = w(y_j) = j$ on the vertex set of $G_i^\infty$. -/
def vertWeight (i : ℕ) (v : InfiniteGraphVertex i) : ℕ := v.1.part
theorem vertWeight_def (i : ℕ) (v : InfiniteGraphVertex i) : vertWeight i v = v.1.part := by rfl
@[simp, grind =] theorem vertWeight_xVert (i j : ℕ) (hj : 3 - i ≤ j) :
    vertWeight i (xVert i j hj) = j := by rw [vertWeight_def, xVert_val, PartVertex.part_x]
@[simp, grind =] theorem vertWeight_yVert (i j : ℕ) (hj : 3 - i ≤ j) :
    vertWeight i (yVert i j hj) = j := by rw [vertWeight_def, yVert_val, PartVertex.part_y]
/-- For $i \le 2$, every vertex in `InfiniteGraphVertex i` has strictly positive weight. -/
theorem vertWeight_pos {i : ℕ} (hi : i ≤ 2) (v : InfiniteGraphVertex i) : 0 < vertWeight i v := by
  have hv := v.2; rw [← vertWeight_def] at hv; omega
/-- Finitely many vertices of $G_i^\infty$ have weight $\le m$. -/
theorem finite_vertWeight_le (i m : ℕ) : {v : InfiniteGraphVertex i | vertWeight i v ≤ m}.Finite :=
  (part_finite_sublevel m).preimage Subtype.val_injective.injOn
/-- Monomial generator presentation of $\mathcal{I}(G_i^\infty)$. -/
theorem edgeIdeal_infiniteNeighborlyGraph_eq_span (K : Type*) [CommSemiring K] (i : ℕ) :
    (infiniteNeighborlyGraph i).edgeIdeal K = Ideal.span
      ({p : MvPolynomial (InfiniteGraphVertex i) K |
          ∃ (j : ℕ) (hj : 3 - i ≤ j), p = X (xVert i j hj) * X (yVert i j hj)} ∪
        {p : MvPolynomial (InfiniteGraphVertex i) K | ∃ (j : ℕ) (hj : 3 - i ≤ j),
          p = X (xVert i j hj) * X (xVert i (j + 1) (Nat.le_succ_of_le hj))}) := by
  rw [SimpleGraph.edgeIdeal_def]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨u, v, huv, rfl⟩; rcases infiniteNeighborlyGraph_adj_explicit.mp huv with
      ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Ideal.subset_span (.inr ⟨j, hj, rfl⟩)
    · rw [mul_comm]; exact Ideal.subset_span (.inr ⟨j, hj, rfl⟩)
    · exact Ideal.subset_span (.inl ⟨j, hj, rfl⟩)
    · rw [mul_comm]; exact Ideal.subset_span (.inl ⟨j, hj, rfl⟩)
  · rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Ideal.subset_span ⟨_, _,
        infiniteNeighborlyGraph_adj_explicit.mpr ⟨j, hj, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩, rfl⟩
    · exact Ideal.subset_span ⟨_, _,
        infiniteNeighborlyGraph_adj_explicit.mpr ⟨j, hj, .inl ⟨rfl, rfl⟩⟩, rfl⟩
/-- The edge ideal of $G_i^\infty$ is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal_infiniteNeighborlyGraph (K : Type*) [CommSemiring K] (i : ℕ) :
    IsMonomialIdeal ((infiniteNeighborlyGraph i).edgeIdeal K) := by
  rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact isMonomialIdeal_stanleyReisnerIdeal K _
/-- The `ℕ`-indexed weighted grading $\mathcal{P}_i$ on `(infiniteNeighborlyGraph i).EdgeRing K`. -/
noncomputable def polarizedGrading (K : Type*) [CommRing K] (i : ℕ) :
    ℕ → Submodule K ((infiniteNeighborlyGraph i).EdgeRing K) :=
  quotientPiece (weightedHomogeneousSubmodule K (vertWeight i))
    ((infiniteNeighborlyGraph i).edgeIdeal K)
theorem polarizedGrading_def (K : Type*) [CommRing K] (i : ℕ) : polarizedGrading K i =
    quotientPiece (weightedHomogeneousSubmodule K (vertWeight i))
      ((infiniteNeighborlyGraph i).edgeIdeal K) := by rfl
/-- Internal direct-sum decomposition of $\mathcal{P}_i$ into weighted pieces. -/
theorem isInternal_polarizedGrading (K : Type*) [CommRing K] (i : ℕ) :
    DirectSum.IsInternal (polarizedGrading K i) :=
  isInternal_quotientPiece_weighted_of_isMonomialIdeal _
    (isMonomialIdeal_edgeIdeal_infiniteNeighborlyGraph K i)
/-- Induced `GradedAlgebra` instance on `(infiniteNeighborlyGraph i).EdgeRing K`. -/
noncomputable instance instGradedAlgebraPolarizedGrading (K : Type*) [CommRing K] (i : ℕ) :
    GradedAlgebra (polarizedGrading K i) := (polarizedGrading_def K i).symm ▸
  gradedAlgebraWeightedMonomialQuotient _ (isMonomialIdeal_edgeIdeal_infiniteNeighborlyGraph K i)
/-- For $i \le 2$, every graded piece $\mathcal{P}_{i, h}$ is a finite `K`-module. -/
theorem moduleFinite_polarizedGrading (K : Type*) [CommRing K] {i : ℕ} (hi : i ≤ 2) (h : ℕ) :
    Module.Finite K (polarizedGrading K i h) :=
  moduleFinite_quotientPiece_weighted K (vertWeight_pos hi) (finite_vertWeight_le i) _ h
/-! ### 2. Unpolarized weighted graded algebra $R_i$ and generator polarization -/
/-- Variable index type $\{j \in \mathbb{N} : 3 - i \le j\}$ for $K[x_j : j \ge 3 - i]$. -/
abbrev UnpolarizedVar (i : ℕ) : Type := {j : ℕ // 3 - i ≤ j}
/-- Weight $w(x_j) = j$ on `UnpolarizedVar i`. -/
def unpolWeight (i : ℕ) (j : UnpolarizedVar i) : ℕ := j.1
theorem unpolWeight_def (i : ℕ) (j : UnpolarizedVar i) : unpolWeight i j = j.1 := by rfl
@[simp, grind =] theorem unpolWeight_mk (i j : ℕ) (hj : 3 - i ≤ j) : unpolWeight i ⟨j, hj⟩ = j := by
  rfl
/-- Successor variable $x_{j+1}$ associated with $x_j$ in `UnpolarizedVar i`. -/
def unpolSucc {i : ℕ} (j : UnpolarizedVar i) : UnpolarizedVar i := ⟨j.1 + 1, Nat.le_succ_of_le j.2⟩
@[simp, grind =] theorem unpolSucc_val {i : ℕ} (j : UnpolarizedVar i) :
    (unpolSucc j).1 = j.1 + 1 := by rfl
/-- For $i \le 2$, every variable in `UnpolarizedVar i` has positive weight. -/
theorem unpolWeight_pos {i : ℕ} (hi : i ≤ 2) (j : UnpolarizedVar i) : 0 < unpolWeight i j := by
  have hj := j.2; rw [← unpolWeight_def] at hj; omega
/-- Finitely many variables in `UnpolarizedVar i` have weight $\le m$. -/
theorem finite_unpolWeight_le (i m : ℕ) : {j : UnpolarizedVar i | unpolWeight i j ≤ m}.Finite :=
  (Set.finite_Iic m).preimage Subtype.val_injective.injOn
/-- Exponent generator set $\{2 e_j, e_j + e_{j+1} : j \ge 3 - i\}$ for the unpolarized ideal. -/
noncomputable def unpolarizedGenExps (i : ℕ) : Set (UnpolarizedVar i →₀ ℕ) :=
  (Set.range fun j : UnpolarizedVar i ↦ 2 • Finsupp.single j 1) ∪
    (Set.range fun j : UnpolarizedVar i ↦ Finsupp.single j 1 + Finsupp.single (unpolSucc j) 1)
/-- The unpolarized monomial ideal $\langle x_j^2, x_j x_{j+1} : j \ge 3 - i \rangle$. -/
noncomputable abbrev unpolarizedIdeal (K : Type*) [CommSemiring K] (i : ℕ) :
    Ideal (MvPolynomial (UnpolarizedVar i) K) :=
  Ideal.span ((fun α ↦ monomial α (1 : K)) '' unpolarizedGenExps i)
theorem unpolarizedIdeal_def (K : Type*) [CommSemiring K] (i : ℕ) : unpolarizedIdeal K i =
    Ideal.span ((fun α ↦ monomial α (1 : K)) '' unpolarizedGenExps i) := by rfl
/-- `unpolarizedIdeal K i` is a monomial ideal. -/
theorem isMonomialIdeal_unpolarizedIdeal (K : Type*) [CommSemiring K] (i : ℕ) :
    IsMonomialIdeal (unpolarizedIdeal K i) := isMonomialIdeal_span_monomial_image _
/-- Presentation of `unpolarizedIdeal K i` as $\langle x_j^2, x_j x_{j+1} : j \ge 3 - i \rangle$. -/
theorem unpolarizedIdeal_eq_span_sq_and_succ (K : Type*) [CommSemiring K] (i : ℕ) :
    unpolarizedIdeal K i = Ideal.span
      ((Set.range fun j : UnpolarizedVar i ↦ (X j : MvPolynomial (UnpolarizedVar i) K) ^ 2) ∪
        (Set.range fun j : UnpolarizedVar i ↦ X j * X (unpolSucc j))) := by
  rw [unpolarizedIdeal_def, unpolarizedGenExps, Set.image_union]; congr 2
  · ext p; simp [← X_pow_eq_monomial]
  · ext p; simp [monomial_single_add_single_eq_X_mul_X]
/-- `monomial d 1 ∈ unpolarizedIdeal K i` iff `d` has a repeated or consecutive part. -/
theorem monomial_one_mem_unpolarizedIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {i : ℕ} {d : UnpolarizedVar i →₀ ℕ} : monomial d (1 : K) ∈ unpolarizedIdeal K i ↔
      ∃ j : UnpolarizedVar i, 2 ≤ d j ∨ (1 ≤ d j ∧ 1 ≤ d (unpolSucc j)) := by
  classical
  rw [unpolarizedIdeal_def, mem_ideal_span_monomial_image]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton, forall_eq,
    unpolarizedGenExps, Set.mem_union, Set.mem_range]
  have hne (j : UnpolarizedVar i) : unpolSucc j ≠ j := fun h ↦ by
    have := congrArg Subtype.val h; simp at this
  refine ⟨fun ⟨α, hα, hle⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rcases hα with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j, .inl (by simpa using hle j)⟩
    · exact ⟨j, .inr ⟨by simpa [Finsupp.single_eq_of_ne (hne j).symm] using hle j,
        by simpa [Finsupp.single_eq_of_ne (hne j)] using hle (unpolSucc j)⟩⟩
  · rcases hj with hj2 | ⟨hj1, hj1'⟩
    · refine ⟨2 • Finsupp.single j 1, .inl ⟨j, rfl⟩, fun v ↦ ?_⟩
      if hv : v = j then subst hv; simpa using hj2 else simp [Finsupp.single_eq_of_ne hv]
    · refine ⟨Finsupp.single j 1 + Finsupp.single (unpolSucc j) 1, .inr ⟨j, rfl⟩, fun v ↦ ?_⟩
      if hv1 : v = j then subst hv1; simpa [Finsupp.single_eq_of_ne (hne v).symm] using hj1
      else if hv2 : v = unpolSucc j then
        subst hv2; simpa [Finsupp.single_eq_of_ne (hne j)] using hj1'
      else simp [Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hv2]
/-- The unpolarized quotient algebra $R_i$. -/
abbrev UnpolarizedRing (K : Type*) [CommRing K] (i : ℕ) : Type _ :=
  MvPolynomial (UnpolarizedVar i) K ⧸ unpolarizedIdeal K i
/-- Weighted grading on `UnpolarizedRing K i` assigning weight $j$ to $x_j$. -/
noncomputable abbrev unpolarizedGrading (K : Type*) [CommRing K] (i : ℕ) :
    ℕ → Submodule K (UnpolarizedRing K i) :=
  quotientPiece (weightedHomogeneousSubmodule K (unpolWeight i)) (unpolarizedIdeal K i)
theorem unpolarizedGrading_def (K : Type*) [CommRing K] (i : ℕ) : unpolarizedGrading K i =
    quotientPiece (weightedHomogeneousSubmodule K (unpolWeight i)) (unpolarizedIdeal K i) := by rfl
/-- Internal direct-sum decomposition of `UnpolarizedRing K i` into weighted pieces. -/
theorem isInternal_unpolarizedGrading (K : Type*) [CommRing K] (i : ℕ) :
    DirectSum.IsInternal (unpolarizedGrading K i) :=
  isInternal_quotientPiece_weighted_of_isMonomialIdeal _ (isMonomialIdeal_unpolarizedIdeal K i)
/-- Induced `GradedAlgebra` instance on `UnpolarizedRing K i`. -/
noncomputable instance instGradedAlgebraUnpolarizedGrading (K : Type*) [CommRing K] (i : ℕ) :
    GradedAlgebra (unpolarizedGrading K i) :=
  gradedAlgebraWeightedMonomialQuotient (unpolWeight i) (isMonomialIdeal_unpolarizedIdeal K i)
/-- For $i \le 2$, every graded piece of `UnpolarizedRing K i` is a finite `K`-module. -/
theorem moduleFinite_unpolarizedGrading (K : Type*) [CommRing K] {i : ℕ} (hi : i ≤ 2) (h : ℕ) :
    Module.Finite K (unpolarizedGrading K i h) :=
  moduleFinite_quotientPiece_weighted K (unpolWeight_pos hi) (finite_unpolWeight_le i) _ h
/-- Simultaneous square polarization map on exponents in `UnpolarizedVar i →₀ ℕ`. -/
noncomputable def polarizeInfiniteExp (i : ℕ) (α : UnpolarizedVar i →₀ ℕ) :
    InfiniteGraphVertex i →₀ ℕ :=
  α.sum fun j e ↦ if e = 2 then Finsupp.single (xVert i j.1 j.2) 1 +
    Finsupp.single (yVert i j.1 j.2) 1 else Finsupp.single (xVert i j.1 j.2) e
@[simp, grind =] theorem polarizeInfiniteExp_single_two {i : ℕ} (j : UnpolarizedVar i) :
    polarizeInfiniteExp i (Finsupp.single j 2) =
      Finsupp.single (xVert i j.1 j.2) 1 + Finsupp.single (yVert i j.1 j.2) 1 := by
  rw [polarizeInfiniteExp, Finsupp.sum_single_index (by simp)]; simp
theorem polarizeInfiniteExp_two_nsmul_single {i : ℕ} (j : UnpolarizedVar i) :
    polarizeInfiniteExp i (2 • Finsupp.single j 1) =
      Finsupp.single (xVert i j.1 j.2) 1 + Finsupp.single (yVert i j.1 j.2) 1 := by simp
@[simp, grind =] theorem polarizeInfiniteExp_single_add_succ {i : ℕ} (j : UnpolarizedVar i) :
    polarizeInfiniteExp i (Finsupp.single j 1 + Finsupp.single (unpolSucc j) 1) =
      Finsupp.single (xVert i j.1 j.2) 1 +
        Finsupp.single (xVert i (j.1 + 1) (Nat.le_succ_of_le j.2)) 1 := by
  classical
  have hdisj : Disjoint (Finsupp.single j 1).support (Finsupp.single (unpolSucc j) 1).support :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      if huj : u = j then
        subst huj; exact Finsupp.mem_support_iff.mp hu2 (Finsupp.single_eq_of_ne fun h ↦ by
          have := congrArg Subtype.val h; simp at this)
      else exact Finsupp.mem_support_iff.mp hu1 (Finsupp.single_eq_of_ne huj)
  rw [polarizeInfiniteExp, Finsupp.sum_add_index_of_disjoint hdisj,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; rfl
/-- Edge-exponent generator set $\{e_{x_j} + e_{y_j}, e_{x_j} + e_{x_{j+1}} : j \ge 3 - i\}$. -/
noncomputable def edgeGenExps (i : ℕ) : Set (InfiniteGraphVertex i →₀ ℕ) :=
  (Set.range fun j : UnpolarizedVar i ↦
      Finsupp.single (xVert i j.1 j.2) 1 + Finsupp.single (yVert i j.1 j.2) 1) ∪
    (Set.range fun j : UnpolarizedVar i ↦ Finsupp.single (xVert i j.1 j.2) 1 +
      Finsupp.single (xVert i (j.1 + 1) (Nat.le_succ_of_le j.2)) 1)
/-- Polarizing the generator exponents of `unpolarizedGenExps i` yields `edgeGenExps i`. -/
theorem image_polarizeInfiniteExp_unpolarizedGenExps (i : ℕ) :
    polarizeInfiniteExp i '' unpolarizedGenExps i = edgeGenExps i := by
  rw [unpolarizedGenExps, Set.image_union, ← Set.range_comp, ← Set.range_comp, edgeGenExps]
  exact congrArg₂ (· ∪ ·) (congrArg Set.range (funext polarizeInfiniteExp_two_nsmul_single))
    (congrArg Set.range (funext polarizeInfiniteExp_single_add_succ))
/-- $\mathcal{I}(G_i^\infty)$ is generated by the polarized monomials of `unpolarizedGenExps i`. -/
theorem edgeIdeal_infiniteNeighborlyGraph_eq_span_polarize (K : Type*) [CommSemiring K] (i : ℕ) :
    (infiniteNeighborlyGraph i).edgeIdeal K = Ideal.span
      ((fun α ↦ monomial (polarizeInfiniteExp i α) (1 : K)) '' unpolarizedGenExps i) := by
  rw [← Set.image_image (g := fun β ↦ monomial β (1 : K)) (f := polarizeInfiniteExp i),
    image_polarizeInfiniteExp_unpolarizedGenExps, edgeIdeal_infiniteNeighborlyGraph_eq_span,
    edgeGenExps, Set.image_union]
  congr 2 <;> { ext p; simp [Subtype.exists, monomial_single_add_single_eq_X_mul_X, eq_comm] }

/-! ### 3. Finite truncations, inductive limit, and stabilization -/
/-- Variable index set $\{j \in \mathbb{N} : 3 - i \le j \le n + 1\}$ for $R_{i, n}$. -/
abbrev TruncUnpolarizedVar (i n : ℕ) : Type := {j : ℕ // 3 - i ≤ j ∧ j ≤ n + 1}
/-- Weight $w(x_j) = j$ on `TruncUnpolarizedVar i n`. -/
def truncUnpolWeight (i n : ℕ) (j : TruncUnpolarizedVar i n) : ℕ := j.1
/-- Exponent generator set $\{2 e_j, e_j + e_{j+1} : 3 - i \le j \le n\}$ for $R_{i, n}$. -/
noncomputable def truncUnpolarizedGenExps (i n : ℕ) : Set (TruncUnpolarizedVar i n →₀ ℕ) :=
  Set.range fun p : {j : ℕ // 3 - i ≤ j ∧ j ≤ n} × Bool ↦ match p with
    | ⟨⟨j, hj1, hj2⟩, false⟩ => 2 • Finsupp.single ⟨j, hj1, Nat.le_succ_of_le hj2⟩ 1
    | ⟨⟨j, hj1, hj2⟩, true⟩ => Finsupp.single ⟨j, hj1, Nat.le_succ_of_le hj2⟩ 1 +
        Finsupp.single ⟨j + 1, Nat.le_succ_of_le hj1, Nat.add_le_add_right hj2 1⟩ 1
/-- The truncated unpolarized ideal $\langle x_j^2, x_j x_{j+1} : 3 - i \le j \le n \rangle$. -/
noncomputable abbrev truncUnpolarizedIdeal (K : Type*) [CommSemiring K] (i n : ℕ) :
    Ideal (MvPolynomial (TruncUnpolarizedVar i n) K) :=
  Ideal.span ((fun α ↦ monomial α (1 : K)) '' truncUnpolarizedGenExps i n)
theorem truncUnpolarizedIdeal_def (K : Type*) [CommSemiring K] (i n : ℕ) :
    truncUnpolarizedIdeal K i n =
      Ideal.span ((fun α ↦ monomial α (1 : K)) '' truncUnpolarizedGenExps i n) := by rfl
/-- The finitely generated `K`-algebra $R_{i, n}$. -/
abbrev TruncUnpolarizedRing (K : Type*) [CommRing K] (i n : ℕ) : Type _ :=
  MvPolynomial (TruncUnpolarizedVar i n) K ⧸ truncUnpolarizedIdeal K i n
/-- Weighted grading on `TruncUnpolarizedRing K i n`. -/
noncomputable abbrev truncUnpolarizedGrading (K : Type*) [CommRing K] (i n : ℕ) :
    ℕ → Submodule K (TruncUnpolarizedRing K i n) :=
  quotientPiece (weightedHomogeneousSubmodule K (truncUnpolWeight i n))
    (truncUnpolarizedIdeal K i n)
theorem truncUnpolarizedGrading_def (K : Type*) [CommRing K] (i n : ℕ) :
    truncUnpolarizedGrading K i n =
      quotientPiece (weightedHomogeneousSubmodule K (truncUnpolWeight i n))
        (truncUnpolarizedIdeal K i n) := by rfl
private def truncVarIncl {i m n : ℕ} (hmn : m ≤ n) (v : TruncUnpolarizedVar i m) :
    TruncUnpolarizedVar i n := ⟨v.1, v.2.1, v.2.2.trans (Nat.add_le_add_right hmn 1)⟩
private def truncVarToInf {i : ℕ} (n : ℕ) (v : TruncUnpolarizedVar i n) : UnpolarizedVar i :=
  ⟨v.1, v.2.1⟩
/-- Canonical transition `K`-algebra homomorphism $R_{i, m} \to R_{i, n}$ for $m \le n$. -/
noncomputable def truncTransitionAlgHom (K : Type*) [CommRing K] (i : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    TruncUnpolarizedRing K i m →ₐ[K] TruncUnpolarizedRing K i n :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (truncUnpolarizedIdeal K i n)).comp
    (rename (truncVarIncl hmn))) fun _ hp ↦ RingHom.mem_ker.mp <| Ideal.span_le.mpr (by
      rintro _ ⟨_, ⟨⟨⟨j, hj1, hj2⟩, b⟩, rfl⟩, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, rename_monomial,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.subset_span ⟨_, ⟨⟨⟨j, hj1, hj2.trans hmn⟩, b⟩, ?_⟩, rfl⟩
      cases b <;> simp [Finsupp.mapDomain_add, truncVarIncl]) hp
private lemma truncTransitionAlgHom_mk_X {K : Type*} [CommRing K] {i m n : ℕ} (hmn : m ≤ n)
    (v : TruncUnpolarizedVar i m) : truncTransitionAlgHom K i hmn (Ideal.Quotient.mk _ (X v)) =
      Ideal.Quotient.mk _ (X (truncVarIncl hmn v)) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.comp_apply, truncTransitionAlgHom,
    Ideal.Quotient.liftₐ_comp]; simp [truncVarIncl]
/-- Canonical cocone `K`-algebra homomorphism $R_{i, n} \to R_i$. -/
noncomputable def truncToUnpolarizedAlgHom (K : Type*) [CommRing K] (i n : ℕ) :
    TruncUnpolarizedRing K i n →ₐ[K] UnpolarizedRing K i :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (unpolarizedIdeal K i)).comp
    (rename (truncVarToInf n))) fun _ hp ↦ RingHom.mem_ker.mp <| Ideal.span_le.mpr (by
      rintro _ ⟨_, ⟨⟨⟨j, hj1, _⟩, (_ | _)⟩, rfl⟩, rfl⟩ <;>
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, rename_monomial,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      · exact Ideal.subset_span ⟨_, .inl ⟨⟨j, hj1⟩, by simp [truncVarToInf]⟩, rfl⟩
      · exact Ideal.subset_span
          ⟨_, .inr ⟨⟨j, hj1⟩, by simp [Finsupp.mapDomain_add, truncVarToInf, unpolSucc]⟩, rfl⟩) hp
@[simp] theorem truncTransitionAlgHom_comp (K : Type*) [CommRing K] (i : ℕ) {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) : (truncTransitionAlgHom K i hmn).comp
      (truncTransitionAlgHom K i hlm) = truncTransitionAlgHom K i (hlm.trans hmn) := by
  apply Ideal.Quotient.algHom_ext; dsimp only [truncTransitionAlgHom]
  rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, Ideal.Quotient.liftₐ_comp,
    ← AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]; apply algHom_ext; intro v; simp [truncVarIncl]
@[simp] theorem truncToUnpolarizedAlgHom_comp_transition (K : Type*) [CommRing K] (i : ℕ) {m n : ℕ}
    (hmn : m ≤ n) : (truncToUnpolarizedAlgHom K i n).comp (truncTransitionAlgHom K i hmn) =
      truncToUnpolarizedAlgHom K i m := by
  apply Ideal.Quotient.algHom_ext; dsimp only [truncToUnpolarizedAlgHom, truncTransitionAlgHom]
  rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, Ideal.Quotient.liftₐ_comp,
    ← AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
  apply algHom_ext; intro v; simp [truncVarIncl, truncVarToInf]
private noncomputable def truncGenX (K : Type*) [CommRing K] {i : ℕ} (j : UnpolarizedVar i) :
    TruncUnpolarizedRing K i j.1 :=
  Ideal.Quotient.mk (truncUnpolarizedIdeal K i j.1) (X ⟨j.1, j.2, Nat.le_succ j.1⟩)
/-- Induced `K`-algebra homomorphism $R_i \to B$ from a compatible cocone. -/
noncomputable def unpolarizedColimitDesc {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    {i : ℕ} (f : ∀ n, TruncUnpolarizedRing K i n →ₐ[K] B)
    (hf : ∀ {m n : ℕ} (hmn : m ≤ n), (f n).comp (truncTransitionAlgHom K i hmn) = f m) :
    UnpolarizedRing K i →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (aeval fun j : UnpolarizedVar i ↦ f j.1 (truncGenX K j)) fun _ hp ↦
    RingHom.mem_ker.mp <| Ideal.span_le.mpr (by
      rintro _ ⟨_, (⟨j, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · dsimp only [truncGenX]; rw [SetLike.mem_coe, RingHom.mem_ker,
          monomial_two_nsmul_single_eq_X_sq, map_pow, aeval_X, ← map_pow (f j.1),
          ← map_pow (Ideal.Quotient.mk _), ← monomial_two_nsmul_single_eq_X_sq]
        have hm : monomial _ (1 : K) ∈ truncUnpolarizedIdeal K i j.1 :=
          Ideal.subset_span ⟨_, ⟨⟨⟨j.1, j.2, le_rfl⟩, false⟩, rfl⟩, rfl⟩
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
      · dsimp only [truncGenX]; rw [SetLike.mem_coe, RingHom.mem_ker,
          monomial_single_add_single_eq_X_mul_X, map_mul, aeval_X, aeval_X]
        have hstep : f (unpolSucc j).1 (truncGenX K (unpolSucc j)) = f j.1 (Ideal.Quotient.mk
            (truncUnpolarizedIdeal K i j.1) (X ⟨j.1 + 1, Nat.le_succ_of_le j.2, le_rfl⟩)) := by
          have hc := AlgHom.congr_fun (hf (Nat.le_succ j.1)) (Ideal.Quotient.mk
            (truncUnpolarizedIdeal K i j.1) (X ⟨j.1 + 1, Nat.le_succ_of_le j.2, le_rfl⟩))
          rwa [AlgHom.comp_apply, truncTransitionAlgHom_mk_X] at hc
        have hm : monomial (Finsupp.single ⟨j.1, j.2, Nat.le_succ j.1⟩ 1 +
            Finsupp.single ⟨j.1 + 1, Nat.le_succ_of_le j.2, le_rfl⟩ 1) (1 : K) ∈
            truncUnpolarizedIdeal K i j.1 :=
          Ideal.subset_span ⟨_, ⟨⟨⟨j.1, j.2, le_rfl⟩, true⟩, rfl⟩, rfl⟩
        change _ * f (unpolSucc j).1 (truncGenX K (unpolSucc j)) = 0
        rw [hstep, ← map_mul (f j.1), ← map_mul (Ideal.Quotient.mk _),
          ← monomial_single_add_single_eq_X_mul_X, Ideal.Quotient.eq_zero_iff_mem.mpr hm,
          map_zero]) hp
/-- Inductive-limit universal property of $R_i = \varinjlim_n R_{i, n}$. -/
theorem existsUnique_algHom_of_truncUnpolarized {K B : Type*} [CommRing K] [CommRing B]
    [Algebra K B] {i : ℕ} (f : ∀ n, TruncUnpolarizedRing K i n →ₐ[K] B)
    (hf : ∀ {m n : ℕ} (hmn : m ≤ n), (f n).comp (truncTransitionAlgHom K i hmn) = f m) :
    ∃! g : UnpolarizedRing K i →ₐ[K] B, ∀ n, g.comp (truncToUnpolarizedAlgHom K i n) = f n := by
  refine ⟨unpolarizedColimitDesc f hf, fun n ↦ ?_, fun g hg ↦ ?_⟩
  · apply Ideal.Quotient.algHom_ext; dsimp only [unpolarizedColimitDesc, truncToUnpolarizedAlgHom]
    rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, ← AlgHom.comp_assoc,
      Ideal.Quotient.liftₐ_comp]; apply algHom_ext; intro v
    simp only [AlgHom.comp_apply, rename_X, aeval_X, truncVarToInf, Ideal.Quotient.mkₐ_eq_mk,
      truncGenX]
    have h1 := AlgHom.congr_fun (hf (le_max_left n v.1))
      (Ideal.Quotient.mk (truncUnpolarizedIdeal K i n) (X v))
    have h2 := AlgHom.congr_fun (hf (le_max_right n v.1)) (truncGenX K ⟨v.1, v.2.1⟩)
    dsimp only [truncGenX] at h2; rw [AlgHom.comp_apply, truncTransitionAlgHom_mk_X] at h1 h2
    exact h2.symm.trans h1
  · apply Ideal.Quotient.algHom_ext; apply algHom_ext; intro j
    rw [unpolarizedColimitDesc, Ideal.Quotient.liftₐ_comp, aeval_X, ← hg j.1, truncGenX,
      ← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.comp_apply, AlgHom.comp_assoc,
      truncToUnpolarizedAlgHom, Ideal.Quotient.liftₐ_comp]; simp [truncVarToInf]
/-- Vertex predicate for the finite polarized algebra $\mathcal{P}_{i, n}$. -/
def IsTruncPolVar (i n : ℕ) : PartVertex → Prop
  | .x j => 3 - i ≤ j ∧ j ≤ n + 1 | .y k => 3 - i ≤ k ∧ k ≤ n
/-- Variable type for the finite polarized algebra $\mathcal{P}_{i, n}$. -/
abbrev TruncPolarizedVar (i n : ℕ) : Type := {v : PartVertex // IsTruncPolVar i n v}
/-- Weight $w(v) = \mathrm{part}(v)$ on `TruncPolarizedVar i n`. -/
def truncPolWeight (i n : ℕ) (v : TruncPolarizedVar i n) : ℕ := v.1.part
/-- Exponent generator set $\{e_{x_k} + e_{y_k}, e_{x_k} + e_{x_{k+1}} : 3 - i \le k \le n\}$. -/
noncomputable def truncPolarizedGenExps (i n : ℕ) : Set (TruncPolarizedVar i n →₀ ℕ) :=
  Set.range fun p : {j : ℕ // 3 - i ≤ j ∧ j ≤ n} × Bool ↦ match p with
    | ⟨⟨j, hj1, hj2⟩, false⟩ =>
      Finsupp.single ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ 1 + Finsupp.single ⟨.y j, hj1, hj2⟩ 1
    | ⟨⟨j, hj1, hj2⟩, true⟩ => Finsupp.single ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ 1 +
        Finsupp.single ⟨.x (j + 1), Nat.le_succ_of_le hj1, Nat.add_le_add_right hj2 1⟩ 1
/-- The truncated polarized ideal $\langle x_k y_k, x_k x_{k+1} : 3 - i \le k \le n \rangle$. -/
noncomputable abbrev truncPolarizedIdeal (K : Type*) [CommSemiring K] (i n : ℕ) :
    Ideal (MvPolynomial (TruncPolarizedVar i n) K) :=
  Ideal.span ((fun β ↦ monomial β (1 : K)) '' truncPolarizedGenExps i n)
theorem truncPolarizedIdeal_def (K : Type*) [CommSemiring K] (i n : ℕ) : truncPolarizedIdeal K i n =
    Ideal.span ((fun β ↦ monomial β (1 : K)) '' truncPolarizedGenExps i n) := by rfl
/-- The finitely generated polarized quotient algebra $\mathcal{P}_{i, n}$. -/
abbrev TruncPolarizedRing (K : Type*) [CommRing K] (i n : ℕ) : Type _ :=
  MvPolynomial (TruncPolarizedVar i n) K ⧸ truncPolarizedIdeal K i n
/-- Weighted grading on `TruncPolarizedRing K i n`. -/
noncomputable abbrev truncPolarizedGrading (K : Type*) [CommRing K] (i n : ℕ) :
    ℕ → Submodule K (TruncPolarizedRing K i n) :=
  quotientPiece (weightedHomogeneousSubmodule K (truncPolWeight i n)) (truncPolarizedIdeal K i n)
theorem truncPolarizedGrading_def (K : Type*) [CommRing K] (i n : ℕ) :
    truncPolarizedGrading K i n = quotientPiece
      (weightedHomogeneousSubmodule K (truncPolWeight i n)) (truncPolarizedIdeal K i n) := by rfl
private abbrev PartialPolVar (i n m : ℕ) : Type := {v : PartVertex // match v with
  | .x j => 3 - i ≤ j ∧ j ≤ n + 1 | .y k => 3 - i ≤ k ∧ k ≤ n ∧ k < m}
private def partialPolWeight (i n m : ℕ) (v : PartialPolVar i n m) : ℕ := v.1.part
private noncomputable def partialPolPair (i n m : ℕ) :
    {j : ℕ // 3 - i ≤ j ∧ j ≤ n} × Bool → PartialPolVar i n m →₀ ℕ
  | ⟨⟨j, hj1, hj2⟩, false⟩ => if hlt : j < m then
      Finsupp.single ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ 1 + Finsupp.single ⟨.y j, hj1, hj2, hlt⟩ 1
    else 2 • Finsupp.single ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ 1
  | ⟨⟨j, hj1, hj2⟩, true⟩ => Finsupp.single ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ 1 +
      Finsupp.single ⟨.x (j + 1), Nat.le_succ_of_le hj1, Nat.add_le_add_right hj2 1⟩ 1
private noncomputable abbrev partialPolGrading (K : Type*) [CommRing K] (i n m : ℕ) :=
  quotientPiece (weightedHomogeneousSubmodule K (partialPolWeight i n m))
    (Ideal.span ((fun γ ↦ monomial γ (1 : K)) '' Set.range (partialPolPair i n m)))
private def partialPolStepEquiv {i n m : ℕ} (hm1 : 3 - i ≤ m) (hmn : m ≤ n) :
    Option (PartialPolVar i n m) ≃ PartialPolVar i n (m + 1) where
  toFun | none => ⟨.y m, hm1, hmn, Nat.lt_succ_self m⟩ | some ⟨.x j, hj⟩ => ⟨.x j, hj⟩
        | some ⟨.y k, hk⟩ => ⟨.y k, hk.1, hk.2.1, Nat.lt_succ_of_lt hk.2.2⟩
  invFun | ⟨.x j, hj⟩ => some ⟨.x j, hj⟩
         | ⟨.y k, hk1, hk2, _⟩ => if hkm : k < m then some ⟨.y k, hk1, hk2, hkm⟩ else none
  left_inv | none => by simp | some ⟨.x _, _⟩ => rfl | some ⟨.y _, _, _, hkm⟩ => by simp [hkm]
  right_inv
    | ⟨.x _, _⟩ => rfl
    | ⟨.y k, _, _, hk_lt⟩ => by
      dsimp only; split_ifs with hkm
      · rfl
      · obtain rfl : k = m := by omega
        rfl
private def truncUnpolEquivPartialPolStart (i n : ℕ) :
    TruncUnpolarizedVar i n ≃ PartialPolVar i n (3 - i) where
  toFun := fun ⟨j, hj⟩ ↦ ⟨.x j, hj⟩
  invFun | ⟨.x j, hj⟩ => ⟨j, hj⟩ | ⟨.y _, hk1, _, hkm⟩ => False.elim (Nat.not_lt.mpr hk1 hkm)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv | ⟨.x _, _⟩ => rfl | ⟨.y _, hk1, _, hkm⟩ => False.elim (Nat.not_lt.mpr hk1 hkm)
private def partialPolSuccEquivTruncPol (i n : ℕ) :
    PartialPolVar i n (n + 1) ≃ TruncPolarizedVar i n where
  toFun | ⟨.x j, hj⟩ => ⟨.x j, hj⟩ | ⟨.y k, hk1, hk2, _⟩ => ⟨.y k, hk1, hk2⟩
  invFun | ⟨.x j, hj⟩ => ⟨.x j, hj⟩ | ⟨.y k, hk1, hk2⟩ => ⟨.y k, hk1, hk2, Nat.lt_succ_of_le hk2⟩
  left_inv | ⟨.x _, _⟩ => rfl | ⟨.y _, _, _, _⟩ => rfl
  right_inv | ⟨.x _, _⟩ => rfl | ⟨.y _, _, _⟩ => rfl
private lemma partialPol_xy_ne (i n m j : ℕ) (hj1 : 3 - i ≤ j) (hj2 : j ≤ n) (hlt : j < m) :
    (⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ : PartialPolVar i n m) ≠ ⟨.y j, hj1, hj2, hlt⟩ :=
  fun h ↦ by injection Subtype.ext_iff.mp h
private lemma partialPol_xx_ne (i n m j : ℕ) (hj1 : 3 - i ≤ j) (hj2 : j ≤ n) :
    (⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ : PartialPolVar i n m) ≠
      ⟨.x (j + 1), Nat.le_succ_of_le hj1, Nat.add_le_add_right hj2 1⟩ :=
  fun h ↦ by injection Subtype.ext_iff.mp h; omega
private lemma hilbertPoincareSeries_partialPol_step (K : Type*) [Field K] (R : Type*) [CommRing R]
    {i n m : ℕ} (hi : i ≤ 2) (hm1 : 3 - i ≤ m) (hmn : m ≤ n) :
    hilbertPoincareSeries K R (partialPolGrading K i n m) =
      hilbertPoincareSeries K R (partialPolGrading K i n (m + 1)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ m) := by
  let x₀ : PartialPolVar i n m := ⟨.x m, hm1, Nat.le_succ_of_le hmn⟩
  have hx₀_le2 : ∀ γ ∈ Set.range (partialPolPair i n m), γ x₀ ≤ 2 := by
    rintro _ ⟨⟨⟨j, hj1, hj2⟩, (_ | _)⟩, rfl⟩ <;> dsimp only [partialPolPair]
    · split_ifs with hlt
      · exact (single_add_single_le_one (partialPol_xy_ne i n m j hj1 hj2 hlt) x₀).trans (by omega)
      · if hjm : j = m then subst hjm; simp [x₀]
        else simp [Finsupp.single_eq_of_ne (fun h ↦ hjm (by injection Subtype.ext_iff.mp h.symm) :
          x₀ ≠ ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩)]
    · exact (single_add_single_le_one (partialPol_xx_ne i n m j hj1 hj2) x₀).trans (by omega)
  have hpos (v : PartialPolVar i n m) : 0 < partialPolWeight i n m v := by
    rcases v with ⟨j | k, hv⟩ <;> simp only [partialPolWeight, PartVertex.part_x, PartVertex.part_y]
      <;> exact Nat.lt_of_lt_of_le (by omega) hv.1
  have hfin (b : ℕ) : {v : PartialPolVar i n m | partialPolWeight i n m v ≤ b}.Finite :=
    (part_finite_sublevel b).preimage Subtype.val_injective.injOn
  rw [hilbertPoincareSeries_polarize_step K R hpos hfin hx₀_le2,
    show partialPolWeight i n m x₀ = m from rfl]; congr 1; let e := partialPolStepEquiv hm1 hmn
  have he_wt : ∀ u, partialPolWeight i n (m + 1) (e u) =
      Option.elim' (partialPolWeight i n m x₀) (partialPolWeight i n m) u
    | none => rfl | some ⟨.x _, _⟩ => rfl | some ⟨.y _, _⟩ => rfl
  rw [← Set.image_image (g := fun β ↦ monomial β (1 : K)) (f := polarizeExpAt x₀)]
  refine hilbertPoincareSeries_span_monomial_equiv K R e he_wt ?_
  rw [← Set.range_comp, ← Set.range_comp]; congr 1; funext ⟨⟨j, hj1, hj2⟩, b⟩
  dsimp only [Function.comp_apply]; by_cases hpol : b = false ∧ j = m
  · rcases hpol with ⟨rfl, rfl⟩; dsimp only [partialPolPair]
    simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceDIte]
    rw [show (⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ : PartialPolVar i n j) = x₀ from rfl,
      polarizeExpAt_two_nsmul_single]; simp [Finsupp.mapDomain_add, e, partialPolStepEquiv, x₀]
  · have hne2 : partialPolPair i n m ⟨⟨j, hj1, hj2⟩, b⟩ x₀ ≠ 2 := by
      cases b <;> dsimp only [partialPolPair]
      · split_ifs with hlt
        · have := single_add_single_le_one (partialPol_xy_ne i n m j hj1 hj2 hlt) x₀; omega
        · have hxne : x₀ ≠ ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ := fun h ↦
            hpol ⟨rfl, by injection Subtype.ext_iff.mp h.symm⟩
          simp [Finsupp.single_eq_of_ne hxne]
      · have := single_add_single_le_one (partialPol_xx_ne i n m j hj1 hj2) x₀; omega
    rw [polarizeExpAt_of_ne_two hne2, ← Finsupp.mapDomain_comp]
    cases b <;> dsimp only [partialPolPair]
    · by_cases hlt : j < m
      · simp [hlt, Nat.lt_succ_of_lt hlt, Finsupp.mapDomain_add, e, partialPolStepEquiv]
      · have hlt' : ¬ j < m + 1 := fun h ↦ hpol ⟨rfl, by omega⟩
        simp [hlt, hlt', e, partialPolStepEquiv]
    · simp [Finsupp.mapDomain_add, e, partialPolStepEquiv]
/-- Finite polarization Hilbert-Poincare identity for $i \le 2$. -/
theorem hilbertPoincareSeries_truncUnpolarized_eq_mul_prod
    (K : Type*) [Field K] (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) (n : ℕ) :
    hilbertPoincareSeries K R (truncUnpolarizedGrading K i n) =
      hilbertPoincareSeries K R (truncPolarizedGrading K i n) *
        ∏ k ∈ Finset.Icc (3 - i) n, (1 - (PowerSeries.X : R⟦X⟧) ^ k) := by
  by_cases hn : 3 - i ≤ n + 1
  · have hind (m : ℕ) (hm0 : 3 - i ≤ m) : m ≤ n + 1 →
        hilbertPoincareSeries K R (partialPolGrading K i n (3 - i)) =
          hilbertPoincareSeries K R (partialPolGrading K i n m) *
            ∏ k ∈ Finset.Ico (3 - i) m, (1 - (PowerSeries.X : R⟦X⟧) ^ k) := by
      induction m, hm0 using Nat.le_induction with
      | base => intro _; simp
      | succ m hm1 ih =>
        intro hm_le; rw [ih (Nat.le_of_succ_le hm_le),
          hilbertPoincareSeries_partialPol_step K R hi hm1 (Nat.lt_succ_iff.mp hm_le)]
        have hins : Finset.Ico (3 - i) (m + 1) = insert m (Finset.Ico (3 - i) m) := by
          rw [Finset.insert_right_Ico hm1, ← Finset.Ico_succ_right_eq_Icc]; rfl
        rw [hins, Finset.prod_insert (by simp)]; ring
    have he0 : hilbertPoincareSeries K R (truncUnpolarizedGrading K i n) =
        hilbertPoincareSeries K R (partialPolGrading K i n (3 - i)) := by
      refine hilbertPoincareSeries_span_monomial_equiv K R (truncUnpolEquivPartialPolStart i n)
        (fun ⟨_, _⟩ ↦ rfl) ?_
      rw [truncUnpolarizedGenExps, ← Set.range_comp]; congr 1; funext ⟨⟨j, hj1, hj2⟩, b⟩; cases b
      · simp [partialPolPair, Nat.not_lt.mpr hj1, truncUnpolEquivPartialPolStart]
      · simp [partialPolPair, Finsupp.mapDomain_add, truncUnpolEquivPartialPolStart]
    have heN : hilbertPoincareSeries K R (partialPolGrading K i n (n + 1)) =
        hilbertPoincareSeries K R (truncPolarizedGrading K i n) := by
      refine hilbertPoincareSeries_span_monomial_equiv K R (partialPolSuccEquivTruncPol i n)
        (by rintro ⟨j | k, _⟩ <;> rfl) ?_
      rw [truncPolarizedGenExps, ← Set.range_comp]; congr 1; funext ⟨⟨j, hj1, hj2⟩, b⟩; cases b
      · simp [partialPolPair, Nat.lt_succ_of_le hj2, Finsupp.mapDomain_add,
          partialPolSuccEquivTruncPol]
      · simp [partialPolPair, Finsupp.mapDomain_add, partialPolSuccEquivTruncPol]
    rw [he0, hind (n + 1) hn le_rfl, heN,
      show Finset.Ico (3 - i) (n + 1) = Finset.Icc (3 - i) n from Finset.Ico_succ_right_eq_Icc _ _]
  · have : IsEmpty (TruncUnpolarizedVar i n) := ⟨fun ⟨_, h1, h2⟩ ↦ by omega⟩
    have : IsEmpty (TruncPolarizedVar i n) := ⟨by rintro ⟨j | k, h1, h2⟩ <;> omega⟩
    have : IsEmpty ({j : ℕ // 3 - i ≤ j ∧ j ≤ n} × Bool) := ⟨fun ⟨⟨_, h1, h2⟩, _⟩ ↦ by omega⟩
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
    exact hilbertPoincareSeries_span_monomial_equiv K R
      ((Equiv.equivEmpty _).trans (Equiv.equivEmpty _).symm) isEmptyElim
      (by rw [truncUnpolarizedGenExps, truncPolarizedGenExps, Set.range_eq_empty,
        Set.range_eq_empty, Set.image_empty])
/-- Degree-$\le n$ coefficient stabilization between $R_{i, n}$ and $R_i$. -/
theorem coeff_hilbertPoincareSeries_truncUnpolarized_eq_of_le
    (K : Type*) [Field K] (R : Type*) [CommRing R] (i : ℕ) {h n : ℕ} (hhn : h ≤ n) :
    PowerSeries.coeff h (hilbertPoincareSeries K R (truncUnpolarizedGrading K i n)) =
      PowerSeries.coeff h (hilbertPoincareSeries K R (unpolarizedGrading K i)) := by
  rw [coeff_hilbertPoincareSeries, coeff_hilbertPoincareSeries]; apply congrArg Nat.cast
  refine finrank_quotientPiece_eq_of_injective (fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ by cases heq; rfl)
    (rfl : unpolWeight i ∘ truncVarToInf n = truncUnpolWeight i n) ?_ hhn
    (fun v hv ↦ ⟨⟨v.1, v.2, Nat.le_succ_of_le hv⟩, rfl⟩) ?_
  · rintro _ ⟨_, ⟨⟨⟨j, hj1, _⟩, (_ | _)⟩, rfl⟩, rfl⟩
    · exact .inl ⟨⟨j, hj1⟩, by simp [truncVarToInf]⟩
    · exact .inr ⟨⟨j, hj1⟩, by simp [Finsupp.mapDomain_add, truncVarToInf, unpolSucc]⟩
  · rintro d hle_wt _ (⟨⟨j, hj1⟩, rfl⟩ | ⟨⟨j, hj1⟩, rfl⟩) hle
    · have hj_le : j ≤ n := hle_wt ⟨j, hj1⟩ (by have := hle ⟨j, hj1⟩; simp at this; omega)
      exact ⟨_, ⟨⟨⟨j, hj1, hj_le⟩, false⟩, rfl⟩, by simp [truncVarToInf]⟩
    · have hne : (⟨j, hj1⟩ : UnpolarizedVar i) ≠ unpolSucc ⟨j, hj1⟩ := fun heq ↦ by
        have := congrArg Subtype.val heq; simp at this
      have hj_le : j ≤ n := hle_wt ⟨j, hj1⟩
        (by simpa [Finsupp.single_eq_of_ne hne] using hle ⟨j, hj1⟩)
      exact ⟨_, ⟨⟨⟨j, hj1, hj_le⟩, true⟩, rfl⟩,
        by simp [Finsupp.mapDomain_add, truncVarToInf, unpolSucc]⟩
/-- Degree-$\le n$ coefficient stabilization between $\mathcal{P}_{i, n}$ and $\mathcal{P}_i$. -/
theorem coeff_hilbertPoincareSeries_truncPolarized_eq_of_le
    (K : Type*) [Field K] (R : Type*) [CommRing R] (i : ℕ) {h n : ℕ} (hhn : h ≤ n) :
    PowerSeries.coeff h (hilbertPoincareSeries K R (truncPolarizedGrading K i n)) =
      PowerSeries.coeff h (hilbertPoincareSeries K R (polarizedGrading K i)) := by
  have hId_eq : (infiniteNeighborlyGraph i).edgeIdeal K =
      Ideal.span ((fun β ↦ monomial β (1 : K)) '' edgeGenExps i) := by
    rw [edgeIdeal_infiniteNeighborlyGraph_eq_span_polarize,
      ← Set.image_image (g := fun β ↦ monomial β (1 : K)) (f := polarizeInfiniteExp i),
      image_polarizeInfiniteExp_unpolarizedGenExps]
  rw [coeff_hilbertPoincareSeries, coeff_hilbertPoincareSeries, polarizedGrading_def,
    finrank_quotientPiece_congr_ideal _ hId_eq]; apply congrArg Nat.cast
  let toInf : TruncPolarizedVar i n → InfiniteGraphVertex i
    | ⟨.x j, hj⟩ => ⟨.x j, hj.1⟩ | ⟨.y k, hk⟩ => ⟨.y k, hk.1⟩
  have hadd (u v : TruncPolarizedVar i n) (u' v' : InfiniteGraphVertex i)
      (hu : (toInf u).1 = u'.1) (hv : (toInf v).1 = v'.1) :
      (Finsupp.single u 1 + Finsupp.single v 1 : _ →₀ ℕ).mapDomain toInf =
        Finsupp.single u' 1 + Finsupp.single v' 1 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Subtype.ext hu, Subtype.ext hv]
  refine finrank_quotientPiece_eq_of_injective
    (by rintro ⟨j₁ | k₁, _⟩ ⟨j₂ | k₂, _⟩ h <;> cases h <;> rfl)
    (by ext ⟨j | k, _⟩ <;> rfl : vertWeight i ∘ toInf = truncPolWeight i n) ?_ hhn
    (by rintro ⟨j | k, hv_lb⟩ hv_le
        · exact ⟨⟨.x j, hv_lb, Nat.le_succ_of_le hv_le⟩, rfl⟩
        · exact ⟨⟨.y k, hv_lb, hv_le⟩, rfl⟩) ?_
  · rintro _ ⟨_, ⟨⟨⟨j, hj1, hj2⟩, (_ | _)⟩, rfl⟩, rfl⟩
    · exact .inl ⟨⟨j, hj1⟩, (hadd ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩ ⟨.y j, hj1, hj2⟩ _ _
        (xVert_val i j hj1).symm (yVert_val i j hj1).symm).symm⟩
    · exact .inr ⟨⟨j, hj1⟩, (hadd ⟨.x j, hj1, Nat.le_succ_of_le hj2⟩
        ⟨.x (j + 1), Nat.le_succ_of_le hj1, Nat.add_le_add_right hj2 1⟩ _ _
        (xVert_val i j hj1).symm (xVert_val i (j + 1) _).symm).symm⟩
  · rintro d hle_wt _ (⟨⟨j, hj1⟩, rfl⟩ | ⟨⟨j, hj1⟩, rfl⟩) hle
    · have hne : xVert i j hj1 ≠ yVert i j hj1 := fun heq ↦ by
        have := congrArg Subtype.val heq; simp at this
      have hj_le : j ≤ n := by
        simpa [vertWeight_xVert] using hle_wt (xVert i j hj1)
          (by simpa [Finsupp.single_eq_of_ne hne] using hle (xVert i j hj1))
      exact ⟨_, ⟨⟨⟨j, hj1, hj_le⟩, false⟩, rfl⟩,
        hadd _ _ _ _ (xVert_val i j hj1).symm (yVert_val i j hj1).symm⟩
    · have hne : xVert i j hj1 ≠ xVert i (j + 1) (Nat.le_succ_of_le hj1) := fun heq ↦ by
        have := congrArg (vertWeight i) heq; simp at this
      have hj_le : j ≤ n := by
        simpa [vertWeight_xVert] using hle_wt (xVert i j hj1)
          (by simpa [Finsupp.single_eq_of_ne hne] using hle (xVert i j hj1))
      exact ⟨_, ⟨⟨⟨j, hj1, hj_le⟩, true⟩, rfl⟩,
        hadd _ _ _ _ (xVert_val i j hj1).symm (xVert_val i (j + 1) _).symm⟩
/-- Modulo-$q^n$ stabilization: $X^n \mid \mathcal{HP}_{R_{i, n}}(X) - \mathcal{HP}_{R_i}(X)$. -/
theorem X_pow_dvd_hilbertPoincareSeries_truncUnpolarized_sub
    (K : Type*) [Field K] (R : Type*) [CommRing R] (i n : ℕ) : (PowerSeries.X : R⟦X⟧) ^ n ∣
      hilbertPoincareSeries K R (truncUnpolarizedGrading K i n) -
        hilbertPoincareSeries K R (unpolarizedGrading K i) :=
  PowerSeries.X_pow_dvd_iff.mpr fun _ hh ↦ by
    rw [map_sub, coeff_hilbertPoincareSeries_truncUnpolarized_eq_of_le K R i hh.le, sub_self]
/-- Modulo-$q^n$ stabilization for $\mathcal{P}_{i, n}$ vs $\mathcal{P}_i$. -/
theorem X_pow_dvd_hilbertPoincareSeries_truncPolarized_sub
    (K : Type*) [Field K] (R : Type*) [CommRing R] (i n : ℕ) : (PowerSeries.X : R⟦X⟧) ^ n ∣
      hilbertPoincareSeries K R (truncPolarizedGrading K i n) -
        hilbertPoincareSeries K R (polarizedGrading K i) :=
  PowerSeries.X_pow_dvd_iff.mpr fun _ hh ↦ by
    rw [map_sub, coeff_hilbertPoincareSeries_truncPolarized_eq_of_le K R i hh.le, sub_self]
/-- Convergence of $\mathcal{HP}_{R_{i, n}}$ to $\mathcal{HP}_{R_i}$ in `WithPiTopology`. -/
theorem tendsto_hilbertPoincareSeries_truncUnpolarized
    (K : Type*) [Field K] (R : Type*) [CommRing R] [TopologicalSpace R] (i : ℕ) :
    Filter.Tendsto (fun n ↦ hilbertPoincareSeries K R (truncUnpolarizedGrading K i n))
      Filter.atTop (nhds (hilbertPoincareSeries K R (unpolarizedGrading K i))) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro h
  exact tendsto_atTop_of_eventually_const fun _ hhn ↦
    coeff_hilbertPoincareSeries_truncUnpolarized_eq_of_le K R i hhn
/-- Convergence of $\mathcal{HP}_{\mathcal{P}_{i, n}}$ to $\mathcal{HP}_{\mathcal{P}_i}$. -/
theorem tendsto_hilbertPoincareSeries_truncPolarized
    (K : Type*) [Field K] (R : Type*) [CommRing R] [TopologicalSpace R] (i : ℕ) :
    Filter.Tendsto (fun n ↦ hilbertPoincareSeries K R (truncPolarizedGrading K i n))
      Filter.atTop (nhds (hilbertPoincareSeries K R (polarizedGrading K i))) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro h
  exact tendsto_atTop_of_eventually_const fun _ hhn ↦
    coeff_hilbertPoincareSeries_truncPolarized_eq_of_le K R i hhn
/-- Formal infinite product $\prod_{j \ge 0} (1 - X^{j + (3 - i)})$ over any `CommRing R`. -/
noncomputable def infiniteEulerFactor (R : Type*) [CommRing R] (i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun h ↦
    PowerSeries.coeff h (∏ j ∈ Finset.range (h + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))))
/-- `HasProd` convergence of $\prod_{j \ge 0} (1 - X^{j + (3 - i)})$ in `WithPiTopology`. -/
theorem hasProd_one_sub_X_pow_shift (R : Type*) [CommRing R] [TopologicalSpace R] (i : ℕ) :
    HasProd (fun j : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) (infiniteEulerFactor R i) :=
  PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun h ↦ Finset.range (h + 1))
    fun h j hj ↦ by simp only [Finset.mem_range, not_lt] at hj; rw [sub_sub_cancel_left]
                    exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
/-- Topology-free infinite polarization identity over any field `K` and `CommRing R` ($i \le 2$). -/
theorem hilbertPoincareSeries_polarized_mul_infiniteEulerFactor
    (K : Type*) [Field K] (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) * infiniteEulerFactor R i =
      hilbertPoincareSeries K R (unpolarizedGrading K i) := by
  ext h; let n := h + (3 - i); have hhn : h ≤ n := Nat.le_add_right h (3 - i)
  rw [← coeff_hilbertPoincareSeries_truncUnpolarized_eq_of_le K R i hhn,
    hilbertPoincareSeries_truncUnpolarized_eq_mul_prod K R hi n]
  have hprod_eq : (∏ k ∈ Finset.Icc (3 - i) n, (1 - (PowerSeries.X : R⟦X⟧) ^ k)) =
      ∏ j ∈ Finset.range (h + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) := by
    classical
    have hbij : Finset.Icc (3 - i) (h + (3 - i)) = (Finset.range (h + 1)).image (· + (3 - i)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨k - (3 - i), by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
    change (∏ k ∈ Finset.Icc (3 - i) (h + (3 - i)), _) = _
    rw [hbij, Finset.prod_image fun _ _ _ _ hab ↦ Nat.add_right_cancel hab]
  rw [hprod_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab_sum : ab.1 + ab.2 = h := Finset.mem_antidiagonal.mp hab
  rw [coeff_hilbertPoincareSeries_truncPolarized_eq_of_le K R i (by omega : ab.1 ≤ n),
    infiniteEulerFactor, PowerSeries.coeff_mk]
  congr 1; exact (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (Nat.add_le_add_right (by omega : ab.2 ≤ h) 1)) fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))).symm
/-- Multiplicative form of the infinite polarization Hilbert-Poincare identity ($i \le 2$). -/
theorem hilbertPoincareSeries_polarized_mul_tprod
    (K : Type*) [Field K] (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ}
    (hi : i ≤ 2) : hilbertPoincareSeries K R (polarizedGrading K i) *
      (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) =
      hilbertPoincareSeries K R (unpolarizedGrading K i) :=
  (hasProd_one_sub_X_pow_shift R i).tprod_eq ▸
    hilbertPoincareSeries_polarized_mul_infiniteEulerFactor K R hi
/-- Quotient (`PowerSeries.invOfUnit`) form of the infinite polarization identity ($i \le 2$). -/
theorem hilbertPoincareSeries_polarized_eq_mul_invOfUnit
    (K : Type*) [Field K] (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ}
    (hi : i ≤ 2) : hilbertPoincareSeries K R (polarizedGrading K i) =
      hilbertPoincareSeries K R (unpolarizedGrading K i) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) 1 := by
  set P : R⟦X⟧ := ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))
  have hconst : PowerSeries.constantCoeff P = ((1 : Rˣ) : R) := by
    rw [show P = infiniteEulerFactor R i from (hasProd_one_sub_X_pow_shift R i).tprod_eq,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, infiniteEulerFactor, PowerSeries.coeff_mk,
      Finset.range_one, Finset.prod_singleton, zero_add, PowerSeries.coeff_zero_eq_constantCoeff,
      map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero,
      Units.val_one]
  rw [← mul_one (hilbertPoincareSeries K R (polarizedGrading K i)),
    ← PowerSeries.mul_invOfUnit P 1 hconst, ← mul_assoc,
    hilbertPoincareSeries_polarized_mul_tprod K R hi]
end Papers.arxiv_2201_02481
end
