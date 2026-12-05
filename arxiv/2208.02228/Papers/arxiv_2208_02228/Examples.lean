module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Reem Mahmoud,
   "5‐Coloring reconfiguration of planar graphs with no short odd cycles", arXiv:2208.02228,
   https://arxiv.org/abs/2208.02228, DOI: https://doi.org/10.1002/jgt.23064. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02228.PlanarEquiv

/-!
# Intended-Domain Plane Graph Witnesses (Cube and Subdivided Cube)

Constructs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) non-degenerate
finite plane graphs jointly satisfying all hypotheses of every theorem, lemma, and claim in
Cranston and Mahmoud (`arXiv:2208.02228`):

1. **Type 1 / Corollary 2 / Main Theorem witness** (`cubeGraph`, `cubeRotationScheme` on `Fin 8`):
   the `8`-vertex `3`-cube embedded with six `4`-faces (`8 - 12 + 6 = 2`), satisfying `Connected`,
   `IsPlanarMap`, `IsTopologicallyPlanar`, `NoShortOddCycles`, `IsTypeOnePlaneGraph`, absence of
   separating `7`-cycles, and explicit `IsGoodNeighbor` / `IsGoodVertex` witnesses.
2. **Type 2 / Key Lemma / Claim 1 witness** (`subdividedCubeGraph`, `subdividedCubeRotationScheme`,
   `subdividedCubeOuterFace` on `Fin 11`): the `11`-vertex plane graph obtained by subdividing one
   cube edge into a `4`-edge path of three `2`-vertices (`11 - 15 + 6 = 2`), jointly satisfying
   `Connected`, `IsPlanarMap`, `NoShortOddCycles`, `IsTypeTwoPlaneGraph`, absence of separating
   `7`-cycles, Claim 1 (`W = [8, 9, 10]`), and an interior good-vertex witness (`2, 3 ∉ V(f₀)`).

## Source correspondence

Joint non-vacuity witnesses for the Main Theorem (`main7.tex` lines 161–165), the Key Lemma
(lines 227–232), Claim 1 (, lines 289–296), and Corollary 2
(, lines 452–461).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

section GeneralHelpers

private lemma adj_mod_seven_of_isClosedSeqWalk {V : Type*} {G : SimpleGraph V} {C : List V}
    (hcl : G.IsClosedSeqWalk C) (hnd : C.Nodup) (hlen : C.length = 7) (k : ℕ) :
    G.Adj (C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega)))
      (C[(k + 1) % 7]'(by rw [hlen]; exact Nat.mod_lt _ (by omega))) := by
  have hk : k % 7 < C.length := by rw [hlen]; exact Nat.mod_lt k (by omega)
  have hp : (C[k % 7], C[(k % 7 + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈
      cycleOrderedPairs C := ⟨k % 7, hk, rfl⟩
  have hadj : G.Adj C[k % 7] (C[(k % 7 + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
    cycleEdgeSet_subset_edgeSet hcl hnd (by omega) ⟨_, hp, rfl⟩
  have heq : C[(k % 7 + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
      C[(k + 1) % 7]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := by
    congr 1; rw [hlen, Nat.add_mod (k % 7) 1 7, Nat.mod_mod, ← Nat.add_mod]
  rwa [heq] at hadj

private lemma not_five_step_parity {V : Type*} (col : V → Bool) {v₀ v₁ v₂ v₃ v₄ : V}
    (p1 : col v₁ = !col v₀) (p2 : col v₂ = !col v₁) (p3 : col v₃ = !col v₂)
    (p4 : col v₄ = !col v₃) (p5 : col v₀ = !col v₄) : False := by
  rw [p4, p3, p2, p1] at p5; cases col v₀ <;> simp at p5

private lemma not_seven_step_parity {V : Type*} (col : V → Bool) (c : ℕ → V)
    (hc7 : c 7 = c 0) (hp : ∀ k : ℕ, col (c (k + 1)) = !col (c k)) : False := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  have h4 := hp 4; have h5 := hp 5; have h6 := hp 6
  rw [hc7, h5, h4, h3, h2, h1, h0] at h6; cases col (c 0) <;> simp at h6

private lemma ncard_neighborSet_eq_card_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = (G.neighborFinset v).card := by
  classical rw [Set.ncard_eq_toFinset_card']; exact congrArg Finset.card (by ext x; simp)

private lemma connected_of_parent_rank {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (par : Fin n → Fin n) (rk : Fin n → ℕ)
    (hpar : ∀ v : Fin n, v ≠ 0 → G.Adj (par v) v ∧ rk (par v) < rk v) : G.Connected := by
  have hr : ∀ k : ℕ, ∀ v : Fin n, rk v ≤ k → G.Reachable 0 v := fun k ↦ by
    induction k with
    | zero =>
      intro v hv; obtain rfl | h0 := eq_or_ne v 0
      · exact Reachable.refl 0
      · exact absurd (hpar v h0).2 (by omega)
    | succ k ih =>
      intro v hv; obtain rfl | h0 := eq_or_ne v 0
      · exact Reachable.refl 0
      · exact (ih (par v) (by have := (hpar v h0).2; omega)).trans (hpar v h0).1.reachable
  exact ⟨fun u v ↦ (hr (rk u) u le_rfl).symm.trans (hr (rk v) v le_rfl)⟩

private def mkFinRotationScheme {n : ℕ} {G : SimpleGraph (Fin n)}
    (next prev : Fin n → Fin n → Fin n) (base : Fin n → Fin n)
    (hnext : ∀ {u v}, G.Adj u v → G.Adj u (next u v))
    (hprev : ∀ {u v}, G.Adj u v → G.Adj u (prev u v))
    (hpn : ∀ {u v}, G.Adj u v → prev u (next u v) = v)
    (hnp : ∀ {u v}, G.Adj u v → next u (prev u v) = v)
    (hbase : ∀ u, G.Adj u (base u))
    (horb : ∀ {u v}, G.Adj u v → ∃ k : Fin 3, v = ((next u)^[k.1]) (base u)) :
    G.RotationScheme :=
  let rotPerm : Equiv.Perm G.Dart :=
    { toFun := fun d ↦ ⟨(d.fst, next d.fst d.snd), hnext d.adj⟩
      invFun := fun d ↦ ⟨(d.fst, prev d.fst d.snd), hprev d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (hpn d.adj))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (hnp d.adj)) }
  have hpow : ∀ (m : ℕ) (d : G.Dart),
      ((rotPerm ^ m) d).toProd = (d.fst, ((next d.fst)^[m]) d.snd) := fun m d ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      change (((rotPerm ^ m) d).fst, next ((rotPerm ^ m) d).fst ((rotPerm ^ m) d).snd) = _
      rw [show ((rotPerm ^ m) d).fst = Prod.fst ((rotPerm ^ m) d).toProd from rfl,
        show ((rotPerm ^ m) d).snd = Prod.snd ((rotPerm ^ m) d).toProd from rfl, ih]
  { rot := rotPerm, fst_rot := fun _ ↦ rfl
    sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
      have hc : ∀ d : G.Dart, rotPerm.SameCycle ⟨(d.fst, base d.fst), hbase d.fst⟩ d := fun d ↦ by
        obtain ⟨k, hk⟩ := horb d.adj
        exact ⟨(k.1 : ℤ), by
          rw [zpow_natCast]; exact Dart.ext _ _ ((hpow k.1 _).trans (Prod.ext rfl hk.symm))⟩
      have hb : (⟨(d₁.fst, base d₁.fst), hbase d₁.fst⟩ : G.Dart) =
          ⟨(d₂.fst, base d₂.fst), hbase d₂.fst⟩ :=
        Dart.ext _ _ (Prod.ext hfst (congrArg base hfst))
      exact (hc d₁).symm.trans (hb ▸ hc d₂) }

private lemma facePerm_toProd_pow {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (fnext : V × V → V × V) (hstep : ∀ d : G.Dart, (R.facePerm d).toProd = fnext d.toProd) :
    ∀ (k : ℕ) (d : G.Dart), ((R.facePerm ^ k) d).toProd = (fnext^[k]) d.toProd
  | 0, _ => rfl
  | k + 1, d => by
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', hstep]
    exact congrArg fnext (facePerm_toProd_pow R fnext hstep k d)

private lemma faceLen_eq_of_toProd_period {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (fnext : V × V → V × V)
    (hstep : ∀ d : G.Dart, (R.facePerm d).toProd = fnext d.toProd) (d : G.Dart) {m : ℕ}
    (hm : 0 < m) (hper : (fnext^[m]) d.toProd = d.toProd)
    (hmin : ∀ k : ℕ, 0 < k → k < m → (fnext^[k]) d.toProd ≠ d.toProd) : R.faceLen d = m := by
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  have hper' : (R.facePerm ^ m) d = d :=
    Dart.ext _ _ ((facePerm_toProd_pow R fnext hstep m d).trans hper)
  refine le_antisymm (by by_contra! hlt; exact R.pow_ne_self_of_lt_faceLen hfin hm hlt hper') ?_
  by_contra! hlt
  exact hmin _ (R.faceLen_pos hfin) hlt ((facePerm_toProd_pow R fnext hstep _ d).symm.trans
    (congrArg Dart.toProd (R.pow_faceLen_facePerm hfin)))

private lemma sameCycle_iff_faceId_eq {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (fnext : V × V → V × V) (hfp : ∀ d : G.Dart, (R.facePerm d).toProd = fnext d.toProd)
    {m B : ℕ} (faceId : V × V → Fin m) (rep : Fin m → G.Dart)
    (hstep : ∀ d : G.Dart, faceId (fnext d.toProd) = faceId d.toProd)
    (horb : ∀ d : G.Dart, ∃ k : Fin B, d.toProd = (fnext^[k.1]) (rep (faceId d.toProd)).toProd)
    (d₁ d₂ : G.Dart) :
    R.facePerm.SameCycle d₁ d₂ ↔ faceId d₁.toProd = faceId d₂.toProd := by
  have hc : ∀ d : G.Dart, R.facePerm.SameCycle (rep (faceId d.toProd)) d := fun d ↦ by
    obtain ⟨k, hk⟩ := horb d
    exact ⟨(k.1 : ℤ), by
      rw [zpow_natCast]; exact Dart.ext _ _ ((facePerm_toProd_pow R fnext hfp k.1 _).trans hk.symm)⟩
  refine ⟨?_, fun heq ↦ (hc d₁).symm.trans (heq ▸ hc d₂)⟩
  rintro ⟨k, rfl⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hfp, hstep, ih]
  | pred i ih =>
    let d' := (R.facePerm ^ (-↑i - 1 : ℤ)) d₁
    rwa [← hstep d', ← hfp d', ← Equiv.Perm.mul_apply, ← zpow_one_add,
      show (1 : ℤ) + (-↑i - 1) = -↑i by omega]

private lemma isPlanarMap_of_fin_data {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (R : G.RotationScheme) (hc : G.Connected) (base : Fin n → Fin n)
    (hbase : ∀ v, G.Adj v (base v)) (faceId : Fin n × Fin n → Fin m) (rep : Fin m → G.Dart)
    (hiff : ∀ d₁ d₂ : G.Dart, R.facePerm.SameCycle d₁ d₂ ↔ faceId d₁.toProd = faceId d₂.toProd)
    (hrep : ∀ k : Fin m, faceId (rep k).toProd = k)
    (heuler : (n : ℤ) - (G.edgeFinset.card : ℤ) + (m : ℤ) = 2) : IsPlanarMap R := by
  rw [isPlanarMap_iff]
  let qMap : Face R → Fin m :=
    Quotient.lift (fun d ↦ faceId d.toProd) fun d₁ d₂ hsc ↦ (hiff d₁ d₂).mp hsc
  have hbij : Function.Bijective qMap :=
    ⟨Quotient.ind₂ fun d₁ d₂ hq ↦ Quotient.sound ((hiff d₁ d₂).mpr hq), fun k ↦ ⟨⟦rep k⟧, hrep k⟩⟩
  have hF : permOrbitCount R.facePerm = m :=
    (Nat.card_congr (Equiv.ofBijective qMap hbij)).trans (Nat.card_fin m)
  have hE : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']; exact congrArg Finset.card (by ext; simp)
  have hiso : isoCount G = 0 := by
    have _ : IsEmpty {v : Fin n // ∀ w, ¬ G.Adj v w} := ⟨fun ⟨v, hv⟩ ↦ hv (base v) (hbase v)⟩
    exact Nat.card_of_isEmpty
  have hcomp : compCount G = 1 := by
    have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hc.nonempty.some⟩
    have _ : Subsingleton G.ConnectedComponent :=
      ⟨fun a b ↦ a.ind fun u ↦ b.ind fun v ↦ ConnectedComponent.eq.mpr (hc u v)⟩
    exact Nat.card_unique
  change ((Nat.card (Fin n) : ℤ) - (Nat.card G.edgeSet : ℤ) +
    ((permOrbitCount R.facePerm + isoCount G : ℕ) : ℤ)) = 2 * (compCount G : ℤ)
  rw [Nat.card_fin n, hE, hF, hiso, hcomp]; omega

private lemma isGoodNeighbor_of_fin_data {n m : ℕ} {G : SimpleGraph (Fin n)} (R : G.RotationScheme)
    (fnext : Fin n × Fin n → Fin n × Fin n)
    (hfp : ∀ d : G.Dart, (R.facePerm d).toProd = fnext d.toProd) (faceId : Fin n × Fin n → Fin m)
    (hiff : ∀ d₁ d₂ : G.Dart, R.facePerm.SameCycle d₁ d₂ ↔ faceId d₁.toProd = faceId d₂.toProd)
    (T : Set (Fin n)) (v w : Fin n) (hadj : G.Adj v w) (d_opp : G.Dart)
    (hopp : R.rot (R.rot ⟨(v, w), hadj⟩) = d_opp)
    (hdeg_v : (G.neighborSet v).ncard = 3) (hwT : w ∉ T) (hdeg_w : (G.neighborSet w).ncard ≤ 3)
    (hdist : ∀ w₁ w₂ : Fin n, G.Adj v w₁ → G.Adj v w₂ → faceId (v, w₁) = faceId (v, w₂) → w₁ = w₂)
    (hper : (fnext^[4]) d_opp.toProd = d_opp.toProd)
    (hmin : ∀ k : ℕ, 0 < k → k < 4 → (fnext^[k]) d_opp.toProd ≠ d_opp.toProd) :
    IsGoodNeighbor R T v w := by
  rw [isGoodNeighbor_iff]
  refine ⟨hdeg_v, (hasThreeDistinctFaces_iff R v).mpr fun ⟨⟨u₁, w₁⟩, h₁⟩ ⟨⟨u₂, w₂⟩, h₂⟩ hd₁ hd₂
      hsc ↦ ?_, hadj, (mem_levelLeTwoSet_iff G T w).mpr
    (Or.inl ((mem_levelOneSet_iff G T w).mpr ⟨hwT, hdeg_w⟩)), ?_⟩
  · have hid := (hiff _ _).mp hsc
    dsimp only at hd₁ hd₂ hid; subst hd₁; subst hd₂
    exact Dart.ext _ _ (Prod.ext rfl (hdist w₁ w₂ h₁ h₂ hid))
  · rw [oppositeFace_def, hopp, faceLength_mk]
    exact faceLen_eq_of_toProd_period R fnext hfp d_opp (by omega) hper hmin

end GeneralHelpers

/-! ### 1. Type 1 Witness: The 3-Cube Plane Graph on `Fin 8` -/

section CubeWitness

/-- The `3`-dimensional hypercube graph $Q_3$ on `Fin 8`. -/
@[expose] def cubeGraph : SimpleGraph (Fin 8) where
  Adj u v := u.1 ^^^ v.1 = 1 ∨ u.1 ^^^ v.1 = 2 ∨ u.1 ^^^ v.1 = 4
  symm := ⟨fun u v h ↦ by rwa [Nat.xor_comm v.1 u.1]⟩
  loopless := ⟨fun u h ↦ by rw [Nat.xor_self] at h; omega⟩

/-- Decidability of adjacency in `cubeGraph`. -/
instance instDecidableRelCubeGraphAdj : DecidableRel cubeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ^^^ v.1 = 1 ∨ u.1 ^^^ v.1 = 2 ∨ u.1 ^^^ v.1 = 4))

/-- Non-degeneracy of the vertex type `Fin 8` of `cubeGraph`. -/
theorem nontrivial_cubeGraph_verts : Nontrivial (Fin 8) := inferInstance

private lemma ncard_neighborSet_cubeGraph (v : Fin 8) : (cubeGraph.neighborSet v).ncard = 3 := by
  rw [ncard_neighborSet_eq_card_neighborFinset]; revert v; decide

/-- Minimum degree of `cubeGraph` is at least `3`. -/
theorem three_le_minDeg_cubeGraph : 3 ≤ minDeg cubeGraph :=
  (le_minDeg_iff cubeGraph 3).mpr fun v ↦ (ncard_neighborSet_cubeGraph v).ge

/-- The `3`-cube graph `cubeGraph` is connected. -/
theorem connected_cubeGraph : cubeGraph.Connected :=
  connected_of_parent_rank
    (fun v ↦ match v.1 with | 3 => 1 | 5 => 1 | 6 => 2 | 7 => 3 | _ => 0) Fin.val
    (by intro v hv; revert v hv; decide)

private def cubeParity (u : Fin 8) : Bool := match u.1 with | 0 | 3 | 5 | 6 => false | _ => true

private lemma cubeParity_adj {u v : Fin 8} (h : cubeGraph.Adj u v) :
    cubeParity v = !cubeParity u := by revert u v h; decide

/-- `cubeGraph` has no `3`-cycles and no `5`-cycles. -/
theorem noShortOddCycles_cubeGraph : NoShortOddCycles cubeGraph := by
  rw [noShortOddCycles_iff, noThreeCycle_iff_not_exists_adj, noFiveCycle_iff_not_exists_vertices]
  refine ⟨fun ⟨a, b, c, hab, hbc, hac⟩ ↦ ?_,
    fun ⟨v₀, v₁, v₂, v₃, v₄, _, h01, h12, h23, h34, h40⟩ ↦
      not_five_step_parity cubeParity (cubeParity_adj h01) (cubeParity_adj h12)
        (cubeParity_adj h23) (cubeParity_adj h34) (cubeParity_adj h40)⟩
  have h1 := cubeParity_adj hab; have h2 := cubeParity_adj hbc; have h3 := cubeParity_adj hac
  rw [h1, Bool.not_not] at h2; rw [h2] at h3; cases cubeParity a <;> simp at h3

/-- `cubeGraph` contains no separating `7`-cycles. -/
theorem not_exists_separatingSevenCycle_cubeGraph :
    ¬ ∃ C : List (Fin 8), C.length = 7 ∧ IsSeparatingCycle cubeGraph C := fun ⟨C, hlen, hsep⟩ ↦ by
  rcases (isSeparatingCycle_iff.mp hsep) with ⟨hcl, hnd, _, _⟩
  exact not_seven_step_parity cubeParity
    (fun k ↦ C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega))) (by simp)
    (fun k ↦ cubeParity_adj (adj_mod_seven_of_isClosedSeqWalk hcl hnd hlen k))

/-- Cyclic neighbor successor table for the planar embedding of `cubeGraph`. -/
@[expose] def cubeNext (u v : Fin 8) : Fin 8 :=
  match u.1, v.1 with
  | 0, 1 => 2 | 0, 2 => 4 | 0, 4 => 1 | 1, 3 => 0 | 1, 0 => 5 | 1, 5 => 3
  | 2, 0 => 3 | 2, 3 => 6 | 2, 6 => 0 | 3, 2 => 1 | 3, 1 => 7 | 3, 7 => 2
  | 4, 5 => 0 | 4, 0 => 6 | 4, 6 => 5 | 5, 7 => 1 | 5, 1 => 4 | 5, 4 => 7
  | 6, 4 => 2 | 6, 2 => 7 | 6, 7 => 4 | 7, 6 => 3 | 7, 3 => 5 | 7, 5 => 6
  | _, _ => v

private def cubeBaseNbr (u : Fin 8) : Fin 8 :=
  match u.1 with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | 4 => 5 | 5 => 7 | 6 => 4 | _ => 6

/-- Planar rotation system for `cubeGraph` whose `6` faces are all `4`-faces. -/
def cubeRotationScheme : cubeGraph.RotationScheme :=
  mkFinRotationScheme cubeNext (fun u v ↦ cubeNext u (cubeNext u v)) cubeBaseNbr
    (by intro u v h; revert u v h; decide) (by intro u v h; revert u v h; decide)
    (by intro u v h; revert u v h; decide) (by intro u v h; revert u v h; decide)
    (by intro u; revert u; decide) (by intro u v h; revert u v h; decide)

private def cubeFaceId (p : Fin 8 × Fin 8) : Fin 6 :=
  match p.1.1, p.2.1 with
  | 0, 1 | 1, 5 | 5, 4 | 4, 0 => 0 | 1, 0 | 0, 2 | 2, 3 | 3, 1 => 1
  | 1, 3 | 3, 7 | 7, 5 | 5, 1 => 2 | 3, 2 | 2, 6 | 6, 7 | 7, 3 => 3
  | 2, 0 | 0, 4 | 4, 6 | 6, 2 => 4 | _, _ => 5

private def cubeFaceNextProd (p : Fin 8 × Fin 8) : Fin 8 × Fin 8 := (p.2, cubeNext p.2 p.1)

private def cubeFaceRep (k : Fin 6) : cubeGraph.Dart :=
  ⟨match k.1 with
    | 0 => (0, 1) | 1 => (1, 0) | 2 => (1, 3) | 3 => (3, 2) | 4 => (2, 0) | _ => (4, 5),
   by revert k; decide⟩

private lemma cubeFaceId_sameCycle_iff (d₁ d₂ : cubeGraph.Dart) :
    cubeRotationScheme.facePerm.SameCycle d₁ d₂ ↔ cubeFaceId d₁.toProd = cubeFaceId d₂.toProd :=
  sameCycle_iff_faceId_eq cubeRotationScheme cubeFaceNextProd (fun _ ↦ rfl) (B := 4)
    cubeFaceId cubeFaceRep
    (fun ⟨⟨u, v⟩, h⟩ ↦ by change cubeFaceId (cubeFaceNextProd (u, v)) = _; revert u v h; decide)
    (fun ⟨⟨u, v⟩, h⟩ ↦ by
      change ∃ k : Fin 4, (u, v) = (cubeFaceNextProd^[k.1]) (cubeFaceRep (cubeFaceId (u, v))).toProd
      revert u v h; decide) d₁ d₂

/-- `cubeRotationScheme` is a genus-`0` planar map (`8 - 12 + 6 = 2`). -/
theorem isPlanarMap_cubeRotationScheme : IsPlanarMap cubeRotationScheme :=
  isPlanarMap_of_fin_data cubeRotationScheme connected_cubeGraph cubeBaseNbr
    (fun v ↦ by revert v; decide) cubeFaceId cubeFaceRep cubeFaceId_sameCycle_iff
    (fun k ↦ by revert k; decide) (by decide)

/-- `cubeGraph` is topologically planar. -/
theorem isTopologicallyPlanar_cubeGraph : cubeGraph.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_exists_isPlanarMap cubeGraph).mpr
    ⟨cubeRotationScheme, isPlanarMap_cubeRotationScheme⟩

/-- `(cubeGraph, cubeRotationScheme)` is a Type 1 plane graph. -/
theorem isTypeOnePlaneGraph_cubeRotationScheme : IsTypeOnePlaneGraph cubeRotationScheme :=
  (isTypeOnePlaneGraph_iff cubeRotationScheme).mpr
    ⟨isPlanarMap_cubeRotationScheme, three_le_minDeg_cubeGraph⟩

/-- Vertex `0` has good neighbor `1` in `(cubeGraph, cubeRotationScheme)` with $T = \emptyset$. -/
theorem isGoodNeighbor_cubeRotationScheme_zero_one : IsGoodNeighbor cubeRotationScheme ∅ 0 1 :=
  isGoodNeighbor_of_fin_data cubeRotationScheme cubeFaceNextProd (fun _ ↦ rfl) cubeFaceId
    cubeFaceId_sameCycle_iff ∅ 0 1 (by decide) ⟨(0, 4), by decide⟩ (Dart.ext _ _ rfl)
    (ncard_neighborSet_cubeGraph 0) (by simp) (ncard_neighborSet_cubeGraph 1).le
    (by intro w₁ w₂ h₁ h₂ hid; revert w₁ w₂ h₁ h₂ hid; decide) (by decide)
    (fun k hk0 hk4 hp ↦ by interval_cases k <;> revert hp <;> decide)

/-- Vertex `0` is a good vertex of `(cubeGraph, cubeRotationScheme)` with $T = \emptyset$. -/
theorem isGoodVertex_cubeRotationScheme_zero : IsGoodVertex cubeRotationScheme ∅ 0 :=
  (isGoodVertex_iff cubeRotationScheme ∅ 0).mpr ⟨1, isGoodNeighbor_cubeRotationScheme_zero_one⟩

end CubeWitness

/-! ### 2. Type 2 & Claim 1 Witness: The 11-Vertex Subdivided Cube on `Fin 11` -/

section SubdividedCubeWitness

/-- Adjacency predicate for the `11`-vertex subdivided cube graph on `Fin 11`. -/
@[expose] def subCubeAdjBool (u v : Fin 11) : Bool :=
  match u.1, v.1 with
  | 0, 2 | 2, 0 | 0, 4 | 4, 0 | 0, 8 | 8, 0 | 1, 3 | 3, 1 | 1, 5 | 5, 1 | 1, 10 | 10, 1
  | 2, 3 | 3, 2 | 2, 6 | 6, 2 | 3, 7 | 7, 3 | 4, 5 | 5, 4 | 4, 6 | 6, 4
  | 5, 7 | 7, 5 | 6, 7 | 7, 6 | 8, 9 | 9, 8 | 9, 10 | 10, 9 => true
  | _, _ => false

/-- The `11`-vertex subdivided cube graph obtained from `cubeGraph` by replacing edge `0 -- 1` with
the `4`-edge path `0 -- 8 -- 9 -- 10 -- 1`. -/
@[expose] def subdividedCubeGraph : SimpleGraph (Fin 11) where
  Adj u v := subCubeAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Decidability of adjacency in `subdividedCubeGraph`. -/
instance instDecidableRelSubdividedCubeGraphAdj : DecidableRel subdividedCubeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (subCubeAdjBool u v = true))

/-- Non-degeneracy of the vertex type `Fin 11` of `subdividedCubeGraph`. -/
theorem nontrivial_subdividedCubeGraph_verts : Nontrivial (Fin 11) := inferInstance

private lemma ncard_neighborSet_subdividedCubeGraph (v : Fin 11) :
    (subdividedCubeGraph.neighborSet v).ncard = if v.1 < 8 then 3 else 2 := by
  rw [ncard_neighborSet_eq_card_neighborFinset]; revert v; decide

/-- Minimum degree of `subdividedCubeGraph` is at least `2`. -/
theorem two_le_minDeg_subdividedCubeGraph : 2 ≤ minDeg subdividedCubeGraph := by
  rw [le_minDeg_iff subdividedCubeGraph 2]
  intro v; rw [ncard_neighborSet_subdividedCubeGraph v]; split_ifs <;> omega

/-- `subdividedCubeGraph` is connected. -/
theorem connected_subdividedCubeGraph : subdividedCubeGraph.Connected :=
  connected_of_parent_rank
    (fun v ↦ match v.1 with
      | 1 => 3 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 4
      | 6 => 2 | 7 => 3 | 8 => 0 | 9 => 8 | 10 => 9 | _ => 0)
    (fun v ↦ if v.1 = 1 then 4 else v.1) (by intro v hv; revert v hv; decide)

private def subParity (u : Fin 11) : Bool := match u.1 with | 0 | 3 | 5 | 6 => false | _ => true

private lemma subParity_adj_of_lt_eight {u v : Fin 11} (hu : u.1 < 8) (hv : v.1 < 8)
    (h : subdividedCubeGraph.Adj u v) : subParity v = !subParity u := by revert u v hu hv h; decide

private lemma two_step_from_nine {x y : Fin 11} (h9x : subdividedCubeGraph.Adj 9 x)
    (hxy : subdividedCubeGraph.Adj x y) (hy9 : y ≠ 9) :
    (x = 8 ∧ y = 0) ∨ (x = 10 ∧ y = 1) := by revert x y h9x hxy hy9; decide

private lemma bridge_one_zero {x y : Fin 11} (h1x : subdividedCubeGraph.Adj 1 x) (hx10 : x ≠ 10)
    (hxy : subdividedCubeGraph.Adj x y) (hy0 : subdividedCubeGraph.Adj y 0) (hy8 : y ≠ 8) :
    (x = 5 ∧ y = 4) ∨ (x = 3 ∧ y = 2) := by revert x y h1x hx10 hxy hy0 hy8; decide

private lemma mem_nine_of_degree_two_neighbors {x y z : Fin 11} (hx : 8 ≤ x.1) (hyz : y ≠ z)
    (hxy : subdividedCubeGraph.Adj x y) (hxz : subdividedCubeGraph.Adj x z) :
    x = 9 ∨ y = 9 ∨ z = 9 := by
  rcases (show x = 8 ∨ x = 9 ∨ x = 10 by fin_cases x <;> simp_all) with rfl | rfl | rfl
  · revert y z hyz hxy hxz; decide
  · exact Or.inl rfl
  · revert y z hyz hxy hxz; decide

private lemma not_fiveCycle_head_nine {v₁ v₂ v₃ v₄ : Fin 11}
    (hnd : ([9, v₁, v₂, v₃, v₄] : List (Fin 11)).Nodup)
    (h01 : subdividedCubeGraph.Adj 9 v₁) (h12 : subdividedCubeGraph.Adj v₁ v₂)
    (h23 : subdividedCubeGraph.Adj v₂ v₃) (h34 : subdividedCubeGraph.Adj v₃ v₄)
    (h40 : subdividedCubeGraph.Adj v₄ 9) : False := by
  rcases two_step_from_nine h01 h12 (fun h ↦ by subst h; simp at hnd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases two_step_from_nine h40.symm h34.symm (fun h ↦ by subst h; simp at hnd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | (simp at hnd; done) | exact absurd h23 (by decide)

/-- `subdividedCubeGraph` has no `3`-cycles and no `5`-cycles. -/
theorem noShortOddCycles_subdividedCubeGraph : NoShortOddCycles subdividedCubeGraph := by
  rw [noShortOddCycles_iff, noThreeCycle_iff_not_exists_adj, noFiveCycle_iff_not_exists_vertices]
  refine ⟨fun ⟨a, b, c, hab, hbc, hac⟩ ↦ ?_,
    fun ⟨v₀, v₁, v₂, v₃, v₄, hnd, h01, h12, h23, h34, h40⟩ ↦ ?_⟩
  · have hdeg2 : ∀ {x y z : Fin 11}, 8 ≤ x.1 → subdividedCubeGraph.Adj x y →
        subdividedCubeGraph.Adj x z → subdividedCubeGraph.Adj y z → False :=
      fun {x y z} hx h1 h2 h3 ↦ by
        rcases (show x = 8 ∨ x = 9 ∨ x = 10 by fin_cases x <;> simp_all) with rfl | rfl | rfl <;>
          { revert y z h1 h2 h3; decide }
    by_cases hlt : a.1 < 8 ∧ b.1 < 8 ∧ c.1 < 8
    · have h1 := subParity_adj_of_lt_eight hlt.1 hlt.2.1 hab
      have h2 := subParity_adj_of_lt_eight hlt.2.1 hlt.2.2 hbc
      have h3 := subParity_adj_of_lt_eight hlt.1 hlt.2.2 hac
      rw [h1, Bool.not_not] at h2; rw [h2] at h3; cases subParity a <;> simp at h3
    · rcases (show 8 ≤ a.1 ∨ 8 ≤ b.1 ∨ 8 ≤ c.1 by omega) with h | h | h
      · exact hdeg2 h hab hac hbc
      · exact hdeg2 h hab.symm hbc hac
      · exact hdeg2 h hac.symm hbc.symm hab
  · have hrot : ∀ {a b c d e : Fin 11}, [a, b, c, d, e].Nodup → [b, c, d, e, a].Nodup :=
      fun {a b c d e} h ↦
        (List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d, e])).symm.nodup_iff.mpr h
    have hhead : ∀ {a b c d e : Fin 11}, 8 ≤ a.1 → [a, b, c, d, e].Nodup →
        subdividedCubeGraph.Adj a b → subdividedCubeGraph.Adj b c → subdividedCubeGraph.Adj c d →
        subdividedCubeGraph.Adj d e → subdividedCubeGraph.Adj e a → False := by
      intro a b c d e ha hnd' hab hbc hcd hde hea
      rcases mem_nine_of_degree_two_neighbors ha (by intro h; subst h; simp at hnd') hab hea.symm
        with rfl | rfl | rfl
      · exact not_fiveCycle_head_nine hnd' hab hbc hcd hde hea
      · exact not_fiveCycle_head_nine (hrot hnd') hbc hcd hde hea hab
      · exact not_fiveCycle_head_nine (hrot (hrot (hrot (hrot hnd')))) hea hab hbc hcd hde
    by_cases hlt : v₀.1 < 8 ∧ v₁.1 < 8 ∧ v₂.1 < 8 ∧ v₃.1 < 8 ∧ v₄.1 < 8
    · exact not_five_step_parity subParity
        (subParity_adj_of_lt_eight (by omega) (by omega) h01)
        (subParity_adj_of_lt_eight (by omega) (by omega) h12)
        (subParity_adj_of_lt_eight (by omega) (by omega) h23)
        (subParity_adj_of_lt_eight (by omega) (by omega) h34)
        (subParity_adj_of_lt_eight (by omega) (by omega) h40)
    · rcases (show 8 ≤ v₀.1 ∨ 8 ≤ v₁.1 ∨ 8 ≤ v₂.1 ∨ 8 ≤ v₃.1 ∨ 8 ≤ v₄.1 by omega) with
        h | h | h | h | h
      · exact hhead h hnd h01 h12 h23 h34 h40
      · exact hhead h (hrot hnd) h12 h23 h34 h40 h01
      · exact hhead h (hrot (hrot hnd)) h23 h34 h40 h01 h12
      · exact hhead h (hrot (hrot (hrot hnd))) h34 h40 h01 h12 h23
      · exact hhead h (hrot (hrot (hrot (hrot hnd)))) h40 h01 h12 h23 h34

private def sevenFaceList (b : Bool) : List (Fin 11) :=
  if b then [9, 10, 1, 5, 4, 0, 8] else [9, 10, 1, 3, 2, 0, 8]

private lemma preconnected_compl_sevenFace (b : Bool) :
    (subdividedCubeGraph.induce {v : Fin 11 | v ∉ sevenFaceList b}).Preconnected := by
  have hstep : ∀ u : Fin 11, u ∉ sevenFaceList b →
      u = 6 ∨ subdividedCubeGraph.Adj 6 u ∨ subdividedCubeGraph.Adj 7 u := by revert b; decide
  have h6 : (6 : Fin 11) ∉ sevenFaceList b := by revert b; decide
  have h7 : (7 : Fin 11) ∉ sevenFaceList b := by revert b; decide
  let S : Set (Fin 11) := {v : Fin 11 | v ∉ sevenFaceList b}
  let x6 : S := ⟨6, h6⟩; let x7 : S := ⟨7, h7⟩
  have h67 : (subdividedCubeGraph.induce S).Reachable x6 x7 :=
    Adj.reachable (G := subdividedCubeGraph.induce S) (u := x6) (v := x7)
      (by decide : subdividedCubeGraph.Adj 6 7)
  have hr : ∀ u : S, (subdividedCubeGraph.induce S).Reachable x6 u := by
    rintro ⟨u, hu⟩; rcases hstep u hu with rfl | h6u | h7u
    · exact Reachable.refl x6
    · exact Adj.reachable (G := subdividedCubeGraph.induce S) (u := x6) (v := ⟨u, hu⟩) h6u
    · exact h67.trans
        (Adj.reachable (G := subdividedCubeGraph.induce S) (u := x7) (v := ⟨u, hu⟩) h7u)
  exact fun u w ↦ (hr u).symm.trans (hr w)

private lemma sevenCycle_vertexSet_eq_of_head_nine {v₁ v₂ v₃ v₄ v₅ v₆ : Fin 11}
    (hnd : ([9, v₁, v₂, v₃, v₄, v₅, v₆] : List (Fin 11)).Nodup)
    (h01 : subdividedCubeGraph.Adj 9 v₁) (h12 : subdividedCubeGraph.Adj v₁ v₂)
    (h23 : subdividedCubeGraph.Adj v₂ v₃) (h34 : subdividedCubeGraph.Adj v₃ v₄)
    (h45 : subdividedCubeGraph.Adj v₄ v₅) (h56 : subdividedCubeGraph.Adj v₅ v₆)
    (h60 : subdividedCubeGraph.Adj v₆ 9) :
    ∃ b : Bool, ∀ u : Fin 11, u ∈ ([9, v₁, v₂, v₃, v₄, v₅, v₆] : List (Fin 11)) ↔
      u ∈ sevenFaceList b := by
  rcases two_step_from_nine h01 h12 (fun h ↦ by subst h; simp at hnd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases two_step_from_nine h60.symm h56.symm (fun h ↦ by subst h; simp at hnd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp at hnd
  · rcases bridge_one_zero h45.symm (fun h ↦ by subst h; simp at hnd) h34.symm h23.symm
      (fun h ↦ by subst h; simp at hnd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨true, by decide⟩
    · exact ⟨false, by decide⟩
  · rcases bridge_one_zero h23 (fun h ↦ by subst h; simp at hnd) h34 h45
      (fun h ↦ by subst h; simp at hnd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨true, fun _ ↦ Iff.rfl⟩
    · exact ⟨false, fun _ ↦ Iff.rfl⟩
  · simp at hnd

/-- `subdividedCubeGraph` contains no separating `7`-cycles. -/
theorem not_exists_separatingSevenCycle_subdividedCubeGraph :
    ¬ ∃ C : List (Fin 11), C.length = 7 ∧ IsSeparatingCycle subdividedCubeGraph C := by
  rintro ⟨C, hlen, hsep⟩
  rcases (isSeparatingCycle_iff.mp hsep) with ⟨hcl, hnd, _, hnot_pre⟩
  let c : ℕ → Fin 11 := fun k ↦ C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega))
  have hadj_c : ∀ k : ℕ, subdividedCubeGraph.Adj (c k) (c (k + 1)) :=
    adj_mod_seven_of_isClosedSeqWalk hcl hnd hlen
  have hge8_ex : ∃ i : ℕ, 8 ≤ (c i).1 := by
    by_contra! hlt8
    exact not_seven_step_parity subParity c (by simp [c])
      (fun k ↦ subParity_adj_of_lt_eight (hlt8 k) (hlt8 (k + 1)) (hadj_c k))
  have h9_ex : ∃ m : ℕ, c m = 9 := by
    obtain ⟨i, hi⟩ := hge8_ex
    have hper : c (i + 6 + 1) = c i := by
      rw [show i + 6 + 1 = i + 7 by omega]; simp [c, Nat.add_mod_right]
    have hne : c (i + 1) ≠ c (i + 6) := fun heq ↦ by
      have := hnd.getElem_inj_iff.mp heq; omega
    rcases mem_nine_of_degree_two_neighbors hi hne (hadj_c i) (hper ▸ hadj_c (i + 6)).symm with
      h9 | h9 | h9
    · exact ⟨i, h9⟩
    · exact ⟨i + 1, h9⟩
    · exact ⟨i + 6, h9⟩
  obtain ⟨m, hm9⟩ := h9_ex
  let L : List (Fin 11) := [c m, c (m + 1), c (m + 2), c (m + 3), c (m + 4), c (m + 5), c (m + 6)]
  have hL_nd : L.Nodup := by
    have hinj : ∀ {a b : ℕ}, a % 7 ≠ b % 7 → c a ≠ c b := fun h heq ↦
      h (by simpa [hlen] using hnd.getElem_inj_iff.mp heq)
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true, not_or]
    exact ⟨⟨hinj (by omega), hinj (by omega), hinj (by omega), hinj (by omega),
        hinj (by omega), hinj (by omega)⟩,
      ⟨hinj (by omega), hinj (by omega), hinj (by omega), hinj (by omega), hinj (by omega)⟩,
      ⟨hinj (by omega), hinj (by omega), hinj (by omega), hinj (by omega)⟩,
      ⟨hinj (by omega), hinj (by omega), hinj (by omega)⟩,
      ⟨hinj (by omega), hinj (by omega)⟩, hinj (by omega)⟩
  have hmem_L : ∀ u : Fin 11, u ∈ C ↔ u ∈ L := fun u ↦
    ⟨fun hu ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      rw [show C[j] = c j by simp [c, Nat.mod_eq_of_lt (hlen ▸ hj : j < 7)]]
      have hk : (j + 7 - m % 7) % 7 < 7 := Nat.mod_lt _ (by omega)
      generalize hk_eq : (j + 7 - m % 7) % 7 = r at hk
      rw [show c j = c (m + r) by simp [c, show j % 7 = (m + r) % 7 by omega]]
      interval_cases r <;> simp [L],
     by simp only [L, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact List.getElem_mem _⟩
  have h60 : subdividedCubeGraph.Adj (c (m + 6)) 9 := by
    have h := hadj_c (m + 6)
    rwa [show m + 6 + 1 = m + 7 by omega, show c (m + 7) = c m by simp [c, Nat.add_mod_right],
      hm9] at h
  obtain ⟨b, heqb⟩ := sevenCycle_vertexSet_eq_of_head_nine (hm9 ▸ hL_nd) (hm9 ▸ hadj_c m)
    (hadj_c (m + 1)) (hadj_c (m + 2)) (hadj_c (m + 3)) (hadj_c (m + 4)) (hadj_c (m + 5)) h60
  have hset : {v : Fin 11 | v ∉ C} = {v : Fin 11 | v ∉ sevenFaceList b} := by
    ext v; simp only [Set.mem_ofPred_eq, hmem_L v, L, hm9, heqb v]
  exact hnot_pre (hset ▸ preconnected_compl_sevenFace b)

/-- Cyclic neighbor successor table for the planar embedding of `subdividedCubeGraph`. -/
@[expose] def subCubeNext (u v : Fin 11) : Fin 11 :=
  match u.1, v.1 with
  | 0, 8 => 2 | 0, 2 => 4 | 0, 4 => 8 | 1, 3 => 10 | 1, 10 => 5 | 1, 5 => 3
  | 2, 0 => 3 | 2, 3 => 6 | 2, 6 => 0 | 3, 2 => 1 | 3, 1 => 7 | 3, 7 => 2
  | 4, 5 => 0 | 4, 0 => 6 | 4, 6 => 5 | 5, 7 => 1 | 5, 1 => 4 | 5, 4 => 7
  | 6, 4 => 2 | 6, 2 => 7 | 6, 7 => 4 | 7, 6 => 3 | 7, 3 => 5 | 7, 5 => 6
  | 8, 0 => 9 | 8, 9 => 0 | 9, 8 => 10 | 9, 10 => 8 | 10, 9 => 1 | 10, 1 => 9
  | _, _ => v

private def subCubeBaseNbr (u : Fin 11) : Fin 11 :=
  match u.1 with
  | 0 => 8 | 1 => 3 | 2 => 0 | 3 => 2 | 4 => 5 | 5 => 7
  | 6 => 4 | 7 => 6 | 8 => 0 | 9 => 8 | _ => 9

/-- Planar rotation system for `subdividedCubeGraph` with four `4`-faces and two `7`-faces. -/
def subdividedCubeRotationScheme : subdividedCubeGraph.RotationScheme :=
  mkFinRotationScheme subCubeNext
    (fun u v ↦ if u.1 < 8 then subCubeNext u (subCubeNext u v) else subCubeNext u v)
    subCubeBaseNbr
    (by intro u v h; revert u v h; decide) (by intro u v h; revert u v h; decide)
    (by intro u v h; revert u v h; decide) (by intro u v h; revert u v h; decide)
    (by intro u; revert u; decide) (by intro u v h; revert u v h; decide)

private def subCubeFaceId (p : Fin 11 × Fin 11) : Fin 6 :=
  match p.1.1, p.2.1 with
  | 0, 8 | 8, 9 | 9, 10 | 10, 1 | 1, 5 | 5, 4 | 4, 0 => 0
  | 1, 10 | 10, 9 | 9, 8 | 8, 0 | 0, 2 | 2, 3 | 3, 1 => 1
  | 1, 3 | 3, 7 | 7, 5 | 5, 1 => 2 | 3, 2 | 2, 6 | 6, 7 | 7, 3 => 3
  | 2, 0 | 0, 4 | 4, 6 | 6, 2 => 4 | _, _ => 5

private def subCubeFaceNextProd (p : Fin 11 × Fin 11) : Fin 11 × Fin 11 :=
  (p.2, subCubeNext p.2 p.1)

private def subCubeFaceRep (k : Fin 6) : subdividedCubeGraph.Dart :=
  ⟨match k.1 with
    | 0 => (0, 8) | 1 => (1, 10) | 2 => (1, 3) | 3 => (3, 2) | 4 => (2, 0) | _ => (4, 5),
   by revert k; decide⟩

private lemma subCubeFaceId_sameCycle_iff (d₁ d₂ : subdividedCubeGraph.Dart) :
    subdividedCubeRotationScheme.facePerm.SameCycle d₁ d₂ ↔
      subCubeFaceId d₁.toProd = subCubeFaceId d₂.toProd :=
  sameCycle_iff_faceId_eq subdividedCubeRotationScheme subCubeFaceNextProd (fun _ ↦ rfl) (B := 7)
    subCubeFaceId subCubeFaceRep
    (fun ⟨⟨u, v⟩, h⟩ ↦ by
      change subCubeFaceId (subCubeFaceNextProd (u, v)) = _; revert u v h; decide)
    (fun ⟨⟨u, v⟩, h⟩ ↦ by
      change ∃ k : Fin 7, (u, v) = (subCubeFaceNextProd^[k.1])
        (subCubeFaceRep (subCubeFaceId (u, v))).toProd
      revert u v h; decide) d₁ d₂

/-- `subdividedCubeRotationScheme` is a genus-`0` planar map (`11 - 15 + 6 = 2`). -/
theorem isPlanarMap_subdividedCubeRotationScheme : IsPlanarMap subdividedCubeRotationScheme :=
  isPlanarMap_of_fin_data subdividedCubeRotationScheme connected_subdividedCubeGraph subCubeBaseNbr
    (fun v ↦ by revert v; decide) subCubeFaceId subCubeFaceRep subCubeFaceId_sameCycle_iff
    (fun k ↦ by revert k; decide) (by decide)

/-- `subdividedCubeGraph` is topologically planar. -/
theorem isTopologicallyPlanar_subdividedCubeGraph : subdividedCubeGraph.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_exists_isPlanarMap subdividedCubeGraph).mpr
    ⟨subdividedCubeRotationScheme, isPlanarMap_subdividedCubeRotationScheme⟩

/-- Designated outer `7`-face $f_0 = [0, 8, 9, 10, 1, 5, 4]$ of `subdividedCubeRotationScheme`. -/
def subdividedCubeOuterFace : Face subdividedCubeRotationScheme := ⟦subCubeFaceRep 0⟧

private lemma faceLength_subdividedCubeOuterFace :
    faceLength subdividedCubeRotationScheme subdividedCubeOuterFace = 7 := by
  rw [show subdividedCubeOuterFace = ⟦subCubeFaceRep 0⟧ from rfl, faceLength_mk]
  exact faceLen_eq_of_toProd_period subdividedCubeRotationScheme subCubeFaceNextProd (fun _ ↦ rfl)
    (subCubeFaceRep 0) (by omega) (by decide)
    (fun k hk0 hk7 hp ↦ by interval_cases k <;> revert hp <;> decide)

private lemma mem_faceVertexSet_subdividedCubeOuterFace_iff (v : Fin 11) :
    v ∈ faceVertexSet subdividedCubeRotationScheme subdividedCubeOuterFace ↔
      v ∈ ([0, 8, 9, 10, 1, 5, 4] : List (Fin 11)) := by
  rw [mem_faceVertexSet_iff]
  refine ⟨fun ⟨⟨⟨u, w⟩, h⟩, hd, hfst⟩ ↦ ?_, fun hv ↦ ?_⟩
  · have hfst' : u = v := hfst
    have hid : subCubeFaceId (u, w) = 0 :=
      (subCubeFaceId_sameCycle_iff ⟨(u, w), h⟩ (subCubeFaceRep 0)).mp (Quotient.exact hd)
    have hdec : ∀ x y : Fin 11, subdividedCubeGraph.Adj x y → subCubeFaceId (x, y) = 0 →
        x ∈ ([0, 8, 9, 10, 1, 5, 4] : List (Fin 11)) := by decide
    exact hfst' ▸ hdec u w h hid
  · have hex : ∀ x : Fin 11, x ∈ ([0, 8, 9, 10, 1, 5, 4] : List (Fin 11)) →
        ∃ w : Fin 11, subdividedCubeGraph.Adj x w ∧ subCubeFaceId (x, w) = 0 := by decide
    obtain ⟨w, hw, hid⟩ := hex v hv
    exact ⟨⟨(v, w), hw⟩, Quotient.sound ((subCubeFaceId_sameCycle_iff _ _).mpr hid), rfl⟩

/-- `(subdividedCubeGraph, subdividedCubeRotationScheme, subdividedCubeOuterFace)` is a Type 2
plane graph. -/
theorem isTypeTwoPlaneGraph_subdividedCubeRotationScheme :
    IsTypeTwoPlaneGraph subdividedCubeRotationScheme subdividedCubeOuterFace := by
  rw [isTypeTwoPlaneGraph_iff]
  refine ⟨isPlanarMap_subdividedCubeRotationScheme, two_le_minDeg_subdividedCubeGraph,
    faceLength_subdividedCubeOuterFace, Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _,
      fun heq ↦ ?_⟩, fun v hv ↦ ?_⟩
  · have h2' := (mem_faceVertexSet_subdividedCubeOuterFace_iff 2).mp (heq.symm ▸ Set.mem_univ 2)
    revert h2'; decide
  · rw [ncard_neighborSet_subdividedCubeGraph v] at hv
    rw [mem_faceVertexSet_subdividedCubeOuterFace_iff]; revert v hv; decide

/-- The consecutive `2`-vertex path `W = [8, 9, 10]` on `subdividedCubeOuterFace` jointly witnesses
all hypotheses of Claim 1. -/
theorem claimOne_witness_subdividedCube :
    let W : List (Fin 11) := [8, 9, 10]
    2 ≤ W.length ∧ W.Nodup ∧ W.IsChain subdividedCubeGraph.Adj ∧
      ∀ w ∈ W, (subdividedCubeGraph.neighborSet w).ncard = 2 ∧
        w ∈ faceVertexSet subdividedCubeRotationScheme subdividedCubeOuterFace := by
  refine ⟨by decide, by decide, by simp [show subdividedCubeGraph.Adj 8 9 by decide,
    show subdividedCubeGraph.Adj 9 10 by decide], fun w hw ↦ ?_⟩
  rw [ncard_neighborSet_subdividedCubeGraph w, mem_faceVertexSet_subdividedCubeOuterFace_iff]
  revert w hw; decide

/-- Interior vertex `2` has good neighbor `3` away from `subdividedCubeOuterFace`. -/
theorem isGoodNeighbor_subdividedCube_two_three :
    let T := faceVertexSet subdividedCubeRotationScheme subdividedCubeOuterFace
    (2 : Fin 11) ∉ T ∧ (3 : Fin 11) ∉ T ∧
      IsGoodNeighbor subdividedCubeRotationScheme T 2 3 := by
  intro T
  have h2T : (2 : Fin 11) ∉ T := by
    dsimp [T]; rw [mem_faceVertexSet_subdividedCubeOuterFace_iff]; decide
  have h3T : (3 : Fin 11) ∉ T := by
    dsimp [T]; rw [mem_faceVertexSet_subdividedCubeOuterFace_iff]; decide
  exact ⟨h2T, h3T, isGoodNeighbor_of_fin_data subdividedCubeRotationScheme subCubeFaceNextProd
    (fun _ ↦ rfl) subCubeFaceId subCubeFaceId_sameCycle_iff T 2 3 (by decide) ⟨(2, 0), by decide⟩
    (Dart.ext _ _ rfl) (by rw [ncard_neighborSet_subdividedCubeGraph 2]; decide) h3T
    (by rw [ncard_neighborSet_subdividedCubeGraph 3]; decide)
    (by intro w₁ w₂ h₁ h₂ hid; revert w₁ w₂ h₁ h₂ hid; decide) (by decide)
    (fun k hk0 hk4 hp ↦ by interval_cases k <;> revert hp <;> decide)⟩

end SubdividedCubeWitness

end Papers.arxiv_2208_02228
