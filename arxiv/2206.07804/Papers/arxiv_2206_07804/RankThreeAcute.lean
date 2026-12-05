module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07804.Defs

import Papers.arxiv_2206_07804.DihedralConjugacy
import Papers.arxiv_2206_07804.RankThreeSeparation

/-!
# Rank-3 Key Separation Lemma for Sharp-Angled Reflections

This module reduces the rank-3 sharp-angled case of Lemma 3.2 of Damian Osajda
and Piotr Przytycki, *"Coxeter groups are biautomatic"* (`arXiv:2206.07804`), to the oriented
standard-generator case proved in `Papers.arxiv_2206_07804.RankThreeSeparation`.
-/

public section

namespace Papers.arxiv_2206_07804

section RankThreeAcute

private lemma not_wallSeparatesFromWall_of_wallsIntersect {B₃ W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix B₃} (cs₃ : CoxeterSystem M₃ W₃) {u g r : W₃}
    (hint : cs₃.WallsIntersect u r) : ¬ cs₃.WallSeparatesFromWall u g r := by
  intro hsep
  have hint' := cs₃.wallsIntersect_iff.mp (cs₃.wallsIntersect_symm.mp hint)
  obtain ⟨_, _, hall⟩ := cs₃.wallSeparatesFromWall_iff.mp hsep
  obtain ⟨⟨e₁, he₁, hn₁⟩, ⟨e₂, he₂, hn₂⟩⟩ := hint'.2.2.2
  have h1 := hall e₁ he₁
  have h2 := hall e₂ he₂
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have ha₁ := h1 a₁ (Sym2.mem_mk_left a₁ b₁)
      have ha₂ := h2 a₂ (Sym2.mem_mk_left a₂ b₂)
      have hna₁ := hn₁ a₁ (Sym2.mem_mk_left a₁ b₁)
      have hna₂ := hn₂ a₂ (Sym2.mem_mk_left a₂ b₂)
      rw [cs₃.wallSeparatesVertices_iff] at ha₁ ha₂
      by_cases hug : u ∈ cs₃.leftInversions g
      · exact (ha₂.2.mp hug) hna₂
      · exact hug (ha₁.2.mpr hna₁)

private lemma reindex_isReflection_iff {B B' G : Type*} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (e : B ≃ B') (t : G) :
    (cs.reindex e).IsReflection t ↔ cs.IsReflection t :=
  ⟨fun ⟨w, i, hi⟩ ↦ ⟨w, e.symm i, by simpa using hi⟩,
   fun ⟨w, i, hi⟩ ↦ ⟨w, e i, by simpa using hi⟩⟩

private lemma reindex_wallSeparatesFromWall_iff {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {B' : Type*} (e : B ≃ B') :
    (∀ x : W, (cs.reindex e).length x = cs.length x) ∧
    (∀ t x : W, t ∈ (cs.reindex e).leftInversions x ↔ t ∈ cs.leftInversions x) ∧
    (∀ u x w : W,
      (cs.reindex e).WallSeparatesFromWall u x w ↔ cs.WallSeparatesFromWall u x w) := by
  have hlen : ∀ x : W, (cs.reindex e).length x = cs.length x := by
    intro x; apply le_antisymm
    · obtain ⟨ω, hω, hx⟩ := cs.exists_isReduced x; subst hx
      have hprod : (cs.reindex e).wordProd (ω.map e) = cs.wordProd ω := by
        clear hω; induction ω with | nil => simp | cons b l ih =>
          simp [CoxeterSystem.wordProd_cons, ih]
      rw [hω.eq, ← List.length_map e, ← hprod]; exact (cs.reindex e).length_wordProd_le _
    · obtain ⟨ω, hω, hx⟩ := (cs.reindex e).exists_isReduced x; subst hx
      have hprod : cs.wordProd (ω.map e.symm) = (cs.reindex e).wordProd ω := by
        clear hω; induction ω with | nil => simp | cons b l ih =>
          simp [CoxeterSystem.wordProd_cons, ih]
      rw [hω.eq, ← List.length_map e.symm, ← hprod]; exact cs.length_wordProd_le _
  have hinv : ∀ t x : W, t ∈ (cs.reindex e).leftInversions x ↔ t ∈ cs.leftInversions x := by
    intro t x
    rw [CoxeterSystem.mem_leftInversions, CoxeterSystem.mem_leftInversions]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(reindex_isReflection_iff cs e t).mp h1, ?_⟩,
            fun ⟨h1, h2⟩ ↦ ⟨(reindex_isReflection_iff cs e t).mpr h1, ?_⟩⟩
    · simp only [hlen] at h2 ⊢; exact h2
    · simp only [hlen] at h2 ⊢; exact h2
  refine ⟨hlen, hinv, fun u x w ↦ ?_⟩
  simp only [CoxeterSystem.wallSeparatesFromWall_iff,
    CoxeterSystem.wallSeparatesVertices_iff, reindex_isReflection_iff, hinv]
  constructor
  · rintro ⟨hu, hwr, hall⟩
    refine ⟨hu, hwr, fun a ha y hy ↦ ?_⟩
    induction a using Sym2.ind with | _ a₁ a₂ =>
    obtain ⟨_, j, rfl, rfl⟩ := cs.pair_mem_wallEdges_iff.mp ha
    refine hall s(a₁, a₁ * (cs.reindex e).simple (e j))
      ((cs.reindex e).pair_mem_wallEdges_iff.mpr
        ⟨(reindex_isReflection_iff cs e _).mpr ⟨a₁, j, rfl⟩, e j, rfl, by simp⟩) y ?_
    simpa using hy
  · rintro ⟨hu, hwr, hall⟩
    refine ⟨hu, hwr, fun a ha y hy ↦ ?_⟩
    induction a using Sym2.ind with | _ a₁ a₂ =>
    obtain ⟨_, j, rfl, rfl⟩ := (cs.reindex e).pair_mem_wallEdges_iff.mp ha
    refine hall s(a₁, a₁ * cs.simple (e.symm j))
      (cs.pair_mem_wallEdges_iff.mpr
        ⟨(reindex_isReflection_iff cs e _).mp ⟨a₁, j, rfl⟩, e.symm j, rfl, by simp⟩) y ?_
    simpa using hy

private lemma comm_simple_of_M_eq_two {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : M i j = 2) :
    cs.simple i * cs.simple j = cs.simple j * cs.simple i := by
  have hord : orderOf (cs.simple i * cs.simple j) = 2 := by
    rw [cs.orderOf_simple_mul_simple, hij]
  have hsq : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    simpa [hord] using pow_orderOf_eq_one (cs.simple i * cs.simple j)
  have h1 : (cs.simple i * cs.simple j) * (cs.simple i * cs.simple j) = 1 := by
    simpa [sq] using hsq
  calc
    cs.simple i * cs.simple j =
        cs.simple i * ((cs.simple i * cs.simple j) * (cs.simple i * cs.simple j)) *
          cs.simple j := by
      rw [h1, mul_one]
    _ = ((cs.simple i * cs.simple i) * (cs.simple j * cs.simple i)) *
          (cs.simple j * cs.simple j) := by
      simp [mul_assoc]
    _ = cs.simple j * cs.simple i := by
      simp [cs.simple_mul_simple_self]

private lemma not_infinite_of_M20_eq_two_of_M21_eq_two {W₃ : Type*} [Group W₃]
    {M₃' : CoxeterMatrix (Fin 3)} (cs₃' : CoxeterSystem M₃' W₃)
    (hP01_fin : ((cs₃'.parabolic ({0, 1} : Set (Fin 3)) : Subgroup W₃) : Set W₃).Finite)
    (hm20 : M₃' 2 0 = 2) (hm21 : M₃' 2 1 = 2) : ¬ Infinite W₃ := by
  intro hinf3
  let P01 := cs₃'.parabolic ({0, 1} : Set (Fin 3))
  have hcomm2 : ∀ k : Fin 3, cs₃'.simple 2 * cs₃'.simple k = cs₃'.simple k * cs₃'.simple 2 := by
    intro k
    rcases fin3_eq k with rfl | rfl | rfl
    · exact comm_simple_of_M_eq_two cs₃' hm20
    · exact comm_simple_of_M_eq_two cs₃' hm21
    · rfl
  have hcomm_P01 : ∀ y ∈ P01, cs₃'.simple 2 * y = y * cs₃'.simple 2 := by
    intro y hy
    obtain ⟨ω', hω', rfl⟩ := cs₃'.exists_wordProd_eq_of_mem_parabolic hy
    clear hy hω'
    induction ω' with
    | nil => simp
    | cons j l' ih' =>
      rw [cs₃'.wordProd_cons, ← mul_assoc, hcomm2, mul_assoc, ih', mul_assoc]
  have hall_mem : ∀ x : W₃,
      x ∈ (P01 : Set W₃) ∪ (fun y ↦ y * cs₃'.simple 2) '' (P01 : Set W₃) := by
    intro x
    obtain ⟨ω, hω, rfl⟩ := cs₃'.exists_isReduced x
    clear hω
    induction ω with
    | nil => left; exact P01.one_mem
    | cons k l ih =>
      rw [cs₃'.wordProd_cons]
      rcases fin3_eq k with rfl | rfl | rfl
      · rcases ih with hP | ⟨y, hy, hy_eq⟩
        · left; exact P01.mul_mem (cs₃'.simple_mem_parabolic (by simp)) hP
        · right; refine ⟨cs₃'.simple 0 * y,
            P01.mul_mem (cs₃'.simple_mem_parabolic (by simp)) hy, ?_⟩
          dsimp only; rw [← hy_eq, mul_assoc]
      · rcases ih with hP | ⟨y, hy, hy_eq⟩
        · left; exact P01.mul_mem (cs₃'.simple_mem_parabolic (by simp)) hP
        · right; refine ⟨cs₃'.simple 1 * y,
            P01.mul_mem (cs₃'.simple_mem_parabolic (by simp)) hy, ?_⟩
          dsimp only; rw [← hy_eq, mul_assoc]
      · rcases ih with hP | ⟨y, hy, hy_eq⟩
        · right; refine ⟨cs₃'.wordProd l, hP, ?_⟩
          exact (hcomm_P01 _ hP).symm
        · left
          rw [← hy_eq]
          dsimp only
          have h2_eq : cs₃'.simple 2 * (y * cs₃'.simple 2) = y := by
            calc
              cs₃'.simple 2 * (y * cs₃'.simple 2) =
                  (cs₃'.simple 2 * y) * cs₃'.simple 2 := by rw [mul_assoc]
              _ = (y * cs₃'.simple 2) * cs₃'.simple 2 := by rw [hcomm_P01 y hy]
              _ = y * (cs₃'.simple 2 * cs₃'.simple 2) := by rw [mul_assoc]
              _ = y := by rw [cs₃'.simple_mul_simple_self, mul_one]
          rw [h2_eq]
          exact hy
  have huniv_fin : (Set.univ : Set W₃).Finite :=
    (hP01_fin.union (hP01_fin.image _)).subset fun x _ ↦ hall_mem x
  let _ : Finite W₃ := Set.finite_univ_iff.mp huniv_fin
  exact not_finite W₃

private lemma conj_mem_closure_pair {G : Type*} [Group G] {a b a' b' c x : G}
    (ha : c * a * c⁻¹ = a') (hb : c * b * c⁻¹ = b')
    (hx : x ∈ Subgroup.closure ({a, b} : Set G)) :
    c * x * c⁻¹ ∈ Subgroup.closure ({a', b'} : Set G) := by
  refine Subgroup.closure_induction
    (p := fun y _ ↦ c * y * c⁻¹ ∈ Subgroup.closure ({a', b'} : Set G))
    (fun y hy ↦ ?_) (by simp) (fun x₁ x₂ _ _ hx₁ hx₂ ↦ ?_) (fun x₁ _ hx₁ ↦ ?_) hx
  · rcases hy with rfl | rfl
    · rw [ha]; exact Subgroup.subset_closure (by simp)
    · rw [hb]; exact Subgroup.subset_closure (by simp)
  · rw [show c * (x₁ * x₂) * c⁻¹ = (c * x₁ * c⁻¹) * (c * x₂ * c⁻¹) by group]
    exact Subgroup.mul_mem _ hx₁ hx₂
  · rw [show c * x₁⁻¹ * c⁻¹ = (c * x₁ * c⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ hx₁

private lemma closure_conj_pair_eq {W₃ : Type*} [Group W₃] {r q h₀ : W₃}
    (hh₀ : h₀ ∈ Subgroup.closure ({r, q} : Set W₃)) :
    Subgroup.closure ({h₀⁻¹ * r * h₀, h₀⁻¹ * q * h₀} : Set W₃) =
      Subgroup.closure ({r, q} : Set W₃) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;>
      exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀) (Subgroup.subset_closure (by simp))) hh₀
  · have hh₀' : h₀ ∈ Subgroup.closure ({h₀⁻¹ * r * h₀, h₀⁻¹ * q * h₀} : Set W₃) := by
      have hconj := conj_mem_closure_pair (c := h₀⁻¹)
        (a := r) (b := q) (a' := h₀⁻¹ * r * h₀) (b' := h₀⁻¹ * q * h₀)
        (by rw [inv_inv]) (by rw [inv_inv]) hh₀
      simpa [mul_assoc] using hconj
    rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · rw [hx]
      have hmem : h₀ * (h₀⁻¹ * r * h₀) * h₀⁻¹ ∈
          Subgroup.closure ({h₀⁻¹ * r * h₀, h₀⁻¹ * q * h₀} : Set W₃) :=
        Subgroup.mul_mem _
          (Subgroup.mul_mem _ hh₀' (Subgroup.subset_closure (by simp))) (Subgroup.inv_mem _ hh₀')
      simpa [mul_assoc] using hmem
    · rw [hx]
      have hmem : h₀ * (h₀⁻¹ * q * h₀) * h₀⁻¹ ∈
          Subgroup.closure ({h₀⁻¹ * r * h₀, h₀⁻¹ * q * h₀} : Set W₃) :=
        Subgroup.mul_mem _
          (Subgroup.mul_mem _ hh₀' (Subgroup.subset_closure (by simp))) (Subgroup.inv_mem _ hh₀')
      simpa [mul_assoc] using hmem

private lemma acute_m01_ge_three {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {r₀ q₀ a : W₃} {i₀ i₁ : Fin 3} (hi01 : i₀ ≠ i₁)
    (hfin_rq : (Subgroup.closure ({r₀, q₀} : Set W₃) : Set W₃).Finite)
    (hnc₀ : ¬ Commute r₀ q₀)
    (har₀ : a * r₀ * a⁻¹ = cs₃.simple i₀)
    (haq₀ : a * q₀ * a⁻¹ = cs₃.simple i₁) :
    3 ≤ M₃ i₀ i₁ := by
  have hne1 : M₃ i₀ i₁ ≠ 1 := M₃.off_diagonal i₀ i₁ hi01
  have hne0 : M₃ i₀ i₁ ≠ 0 := by
    intro h0
    let P := cs₃.parabolic ({i₀, i₁} : Set (Fin 3))
    have hinf_P : ¬ (P : Set W₃).Finite := by
      intro hfin
      have hwi' : cs₃.WallsIntersect (cs₃.simple i₀) (cs₃.simple i₁) := by
        rw [cs₃.wallsIntersect_iff_finite_closure (cs₃.isReflection_simple i₀)
          (cs₃.isReflection_simple i₁) (cs₃.simple_injective.ne hi01)]
        refine hfin.subset (SetLike.coe_subset_coe.mpr ?_)
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl) <;> exact cs₃.simple_mem_parabolic (by simp)
      rw [← cs₃.reflectionOfPosRoot_single i₀, ← cs₃.reflectionOfPosRoot_single i₁,
        cs₃.wallsIntersect_iff_abs_geometricForm_lt_one
          ⟨Finsupp.single i₀ 1, cs₃.single_mem_posGeometricRoots i₀⟩
          ⟨Finsupp.single i₁ 1, cs₃.single_mem_posGeometricRoots i₁⟩
          (fun h ↦ by
            have hval := congrArg (fun x : cs₃.posGeometricRoots ↦ x.1 i₀) h
            simp [hi01.symm] at hval)] at hwi'
      simp [CoxeterMatrix.geometricForm_single_single, h0] at hwi'
    apply hinf_P
    have hP_sub : (P : Set W₃) ⊆
        (fun x ↦ a * x * a⁻¹) '' (Subgroup.closure ({r₀, q₀} : Set W₃) : Set W₃) := by
      change (P : Set W₃) ⊆
        ((Subgroup.closure ({r₀, q₀} : Set W₃)).map (MulAut.conj a).toMonoidHom : Set W₃)
      rw [SetLike.coe_subset_coe, cs₃.parabolic_le_iff]
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨r₀, Subgroup.subset_closure (by simp), har₀⟩
      · exact ⟨q₀, Subgroup.subset_closure (by simp), haq₀⟩
    exact (hfin_rq.image _).subset hP_sub
  have hne2 : M₃ i₀ i₁ ≠ 2 := by
    intro h2; apply hnc₀
    have hcomm_s : cs₃.simple i₀ * cs₃.simple i₁ = cs₃.simple i₁ * cs₃.simple i₀ :=
      comm_simple_of_M_eq_two cs₃ h2
    have h1' : a * (r₀ * q₀) * a⁻¹ = a * (q₀ * r₀) * a⁻¹ := by
      calc
        a * (r₀ * q₀) * a⁻¹ = (a * r₀ * a⁻¹) * (a * q₀ * a⁻¹) := by group
        _ = cs₃.simple i₀ * cs₃.simple i₁ := by rw [har₀, haq₀]
        _ = cs₃.simple i₁ * cs₃.simple i₀ := hcomm_s
        _ = (a * q₀ * a⁻¹) * (a * r₀ * a⁻¹) := by rw [har₀, haq₀]
        _ = a * (q₀ * r₀) * a⁻¹ := by group
    have h1'' : a * ((r₀ * q₀) * a⁻¹) = a * ((q₀ * r₀) * a⁻¹) := by
      simpa [mul_assoc] using h1'
    exact mul_right_cancel (mul_left_cancel h1'')
  omega

private lemma geometricRep_inv_eq_of_not_mem_leftInversions {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {v s₀ : W}
    (hs₀ : cs.IsReflection s₀) (hvs₀ : cs.IsReflection (v * s₀ * v⁻¹))
    (hnot_inv : v * s₀ * v⁻¹ ∉ cs.leftInversions v) :
    let γ := cs.reflectionOfPosRoot.symm ⟨s₀, hs₀⟩
    let α := cs.reflectionOfPosRoot.symm ⟨v * s₀ * v⁻¹, hvs₀⟩
    cs.geometricRepresentation v⁻¹ α.1 = γ.1 := by
  intro γ α
  have hγ : (cs.reflectionOfPosRoot γ).1 = s₀ := by simp [γ]
  have hα : (cs.reflectionOfPosRoot α).1 = v * s₀ * v⁻¹ := by simp [α]
  have hpos : cs.geometricRepresentation v⁻¹ α.1 ∈ cs.posGeometricRoots := by
    rw [cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
      ((cs.geometricRepresentation_apply_mem_geometricRoots_iff v⁻¹).mpr
        (cs.mem_posGeometricRoots.mp α.2).1)]
    intro hneg
    apply hnot_inv
    rw [← hα, cs.mem_leftInversions_reflectionOfPosRoot_iff]
    exact cs.mem_rootInversions.mpr ⟨α.2, hneg⟩
  let η : cs.posGeometricRoots := ⟨cs.geometricRepresentation v⁻¹ α.1, hpos⟩
  have href : (cs.reflectionOfPosRoot η).1 = (cs.reflectionOfPosRoot γ).1 := by
    rw [reflectionOfPosRoot_conj_apply cs (γ := α) (η := η) (Or.inl rfl), hα, hγ]; group
  exact congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext href))

private lemma acute_minRightCosetRep_simple_pair {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {r₀ q₀ a : W₃} {i₀ i₁ : Fin 3}
    (hr₀_can : r₀ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r₀, q₀} : Set W₃)))
    (hq₀_can : q₀ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r₀, q₀} : Set W₃)))
    (hr₀_ne_q₀ : r₀ ≠ q₀) (hi01 : i₀ ≠ i₁) (hm01_ge3 : 3 ≤ M₃ i₀ i₁)
    (har₀ : a * r₀ * a⁻¹ = cs₃.simple i₀)
    (haq₀ : a * q₀ * a⁻¹ = cs₃.simple i₁) :
    ∃ v : W₃,
      ((v * r₀ * v⁻¹ = cs₃.simple i₀ ∧ v * q₀ * v⁻¹ = cs₃.simple i₁) ∨
       (v * r₀ * v⁻¹ = cs₃.simple i₁ ∧ v * q₀ * v⁻¹ = cs₃.simple i₀)) ∧
      v * r₀ * v⁻¹ ∉ cs₃.leftInversions v ∧
      v * q₀ * v⁻¹ ∉ cs₃.leftInversions v := by
  have hr₀_refl : cs₃.IsReflection r₀ := (cs₃.mem_canonicalGenerators.mp hr₀_can).1
  have hq₀_refl : cs₃.IsReflection q₀ := (cs₃.mem_canonicalGenerators.mp hq₀_can).1
  let P := cs₃.parabolic ({i₀, i₁} : Set (Fin 3))
  obtain ⟨⟨⟨p, hpP⟩, ⟨v, hv_min⟩⟩, hpv_eq, _⟩ :=
    cs₃.existsUnique_mul_mem_minRightCosetReps (cs₃.isReflectionSubgroup_parabolic _) a
  have ha_eq_pv : a = p * v := hpv_eq.symm
  have hvr₀_mem : v * r₀ * v⁻¹ ∈ P := by
    rw [show v * r₀ * v⁻¹ = p⁻¹ * cs₃.simple i₀ * p by rw [← har₀, ha_eq_pv]; group]
    exact P.mul_mem (P.mul_mem (P.inv_mem hpP) (cs₃.simple_mem_parabolic (by simp))) hpP
  have hvq₀_mem : v * q₀ * v⁻¹ ∈ P := by
    rw [show v * q₀ * v⁻¹ = p⁻¹ * cs₃.simple i₁ * p by rw [← haq₀, ha_eq_pv]; group]
    exact P.mul_mem (P.mul_mem (P.inv_mem hpP) (cs₃.simple_mem_parabolic (by simp))) hpP
  have hvr₀_refl : cs₃.IsReflection (v * r₀ * v⁻¹) := hr₀_refl.conj v
  have hvq₀_refl : cs₃.IsReflection (v * q₀ * v⁻¹) := hq₀_refl.conj v
  have hnot_v_min : ∀ {s : W₃}, s ∈ P → s ∉ cs₃.leftInversions v := by
    intro s hsP hs_in
    have hsub : s ∈ cs₃.subLeftInversions P v := cs₃.mem_subLeftInversions.mpr ⟨hs_in, hsP⟩
    rw [cs₃.mem_minRightCosetReps.mp hv_min] at hsub
    exact Set.notMem_empty s hsub
  have hH_sub_refl : cs₃.IsReflectionSubgroup (Subgroup.closure ({r₀, q₀} : Set W₃)) :=
    cs₃.isReflectionSubgroup_iff_exists_subset.mpr ⟨{r₀, q₀}, by
      rintro x (rfl | rfl) <;> assumption, rfl⟩
  have hord_r₀q₀ : orderOf (r₀ * q₀) = M₃ i₀ i₁ := by
    have h1 : MulAut.conj a (r₀ * q₀) = cs₃.simple i₀ * cs₃.simple i₁ := by
      simp only [MulAut.conj_apply]; rw [← har₀, ← haq₀]; group
    rw [← cs₃.orderOf_simple_mul_simple i₀ i₁, ← h1, (MulAut.conj a).orderOf_eq]
  let γ₁ := cs₃.reflectionOfPosRoot.symm ⟨r₀, hr₀_refl⟩
  let γ₂ := cs₃.reflectionOfPosRoot.symm ⟨q₀, hq₀_refl⟩
  have hform_γ : M₃.geometricForm γ₁.1 γ₂.1 = -Real.cos (Real.pi / (M₃ i₀ i₁ : ℝ)) := by
    rw [← hord_r₀q₀]
    exact geometricForm_canonicalGenerators_eq_neg_cos cs₃ hH_sub_refl hr₀_can hq₀_can hr₀_ne_q₀
      (hord_r₀q₀.symm ▸ hm01_ge3)
  let α₁ := cs₃.reflectionOfPosRoot.symm ⟨v * r₀ * v⁻¹, hvr₀_refl⟩
  let α₂ := cs₃.reflectionOfPosRoot.symm ⟨v * q₀ * v⁻¹, hvq₀_refl⟩
  have hα₁ : (cs₃.reflectionOfPosRoot α₁).1 = v * r₀ * v⁻¹ := by simp [α₁]
  have hα₂ : (cs₃.reflectionOfPosRoot α₂).1 = v * q₀ * v⁻¹ := by simp [α₂]
  have hpos_v1 := geometricRep_inv_eq_of_not_mem_leftInversions cs₃ hr₀_refl hvr₀_refl
    (hnot_v_min hvr₀_mem)
  have hpos_v2 := geometricRep_inv_eq_of_not_mem_leftInversions cs₃ hq₀_refl hvq₀_refl
    (hnot_v_min hvq₀_mem)
  have hform_α : M₃.geometricForm α₁.1 α₂.1 = -Real.cos (Real.pi / (M₃ i₀ i₁ : ℝ)) := by
    rw [← cs₃.geometricForm_geometricRepresentation v⁻¹ α₁.1 α₂.1, hpos_v1, hpos_v2, hform_γ]
  have hpair := dihed_pair_eq_simple_of_geometricForm_eq cs₃ hi01 hm01_ge3 hvr₀_mem hvq₀_mem
    hα₁ hα₂ hform_α
  exact ⟨v, hpair, hnot_v_min hvr₀_mem, hnot_v_min hvq₀_mem⟩

private lemma fin3_equiv_of_ne {j₀ j₁ : Fin 3} (hj01 : j₀ ≠ j₁) :
    ∃ σ : Fin 3 ≃ Fin 3, σ 0 = j₀ ∧ σ 1 = j₁ := by
  obtain ⟨j₂, hj2_0, hj2_1⟩ : ∃ j₂ : Fin 3, j₂ ≠ j₀ ∧ j₂ ≠ j₁ := by
    rcases fin3_eq j₀ with rfl | rfl | rfl <;> rcases fin3_eq j₁ with rfl | rfl | rfl
    · exact absurd rfl hj01
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl hj01
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl hj01
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := fun k ↦ if k = 0 then j₀ else if k = 1 then j₁ else j₂
      invFun := fun j ↦ if j = j₀ then 0 else if j = j₁ then 1 else 2
      left_inv := fun k ↦ by fin_cases k <;> simp [hj01.symm, hj2_0, hj2_1]
      right_inv := fun j ↦ by
        rcases eq_or_ne j j₀ with rfl | h0
        · simp
        · rcases eq_or_ne j j₁ with rfl | h1
          · simp [h0]
          · have h2 : j = j₂ := by
              have ha := j.isLt; have hb := j₀.isLt; have hc := j₁.isLt; have hd := j₂.isLt
              have hne01 : j₀.1 ≠ j₁.1 := Fin.val_ne_of_ne hj01
              have hne20 : j₂.1 ≠ j₀.1 := Fin.val_ne_of_ne hj2_0
              have hne21 : j₂.1 ≠ j₁.1 := Fin.val_ne_of_ne hj2_1
              have hne0 : j.1 ≠ j₀.1 := Fin.val_ne_of_ne h0
              have hne1 : j.1 ≠ j₁.1 := Fin.val_ne_of_ne h1
              exact Fin.ext (by omega)
            subst h2
            simp [hj2_0, hj2_1] }
  exact ⟨σ, by simp [σ], by simp [σ]⟩

private lemma acute_exists_reindex {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {r₀ q₀ a : W₃} {i₀ i₁ : Fin 3}
    (hr₀_can : r₀ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r₀, q₀} : Set W₃)))
    (hq₀_can : q₀ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r₀, q₀} : Set W₃)))
    (hr₀_ne_q₀ : r₀ ≠ q₀) (hi01 : i₀ ≠ i₁) (hm01_ge3 : 3 ≤ M₃ i₀ i₁)
    (har₀ : a * r₀ * a⁻¹ = cs₃.simple i₀)
    (haq₀ : a * q₀ * a⁻¹ = cs₃.simple i₁) :
    ∃ (v : W₃) (σ : Fin 3 ≃ Fin 3),
      v * r₀ * v⁻¹ = cs₃.simple (σ 0) ∧
      v * q₀ * v⁻¹ = cs₃.simple (σ 1) ∧
      v * r₀ * v⁻¹ ∉ cs₃.leftInversions v ∧
      v * q₀ * v⁻¹ ∉ cs₃.leftInversions v ∧
      3 ≤ M₃ (σ 0) (σ 1) := by
  obtain ⟨v, hpair, hv0, hv1⟩ := acute_minRightCosetRep_simple_pair cs₃ hr₀_can hq₀_can
    hr₀_ne_q₀ hi01 hm01_ge3 har₀ haq₀
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨σ, hσ0, hσ1⟩ := fin3_equiv_of_ne hi01
    exact ⟨v, σ, hσ0 ▸ h1, hσ1 ▸ h2, hv0, hv1, hσ0 ▸ hσ1 ▸ hm01_ge3⟩
  · obtain ⟨σ, hσ0, hσ1⟩ := fin3_equiv_of_ne hi01.symm
    exact ⟨v, σ, hσ0 ▸ h1, hσ1 ▸ h2, hv0, hv1, by rw [hσ0, hσ1, M₃.symmetric]; exact hm01_ge3⟩

private lemma acute_m20_eq_two_case {W₃ : Type*} [Group W₃]
    {M₃' : CoxeterMatrix (Fin 3)} (cs₃' : CoxeterSystem M₃' W₃)
    (hinf3 : Infinite W₃) (hm'_01 : 3 ≤ M₃' 0 1) (hm20 : M₃' 2 0 = 2)
    (hP01_fin : ((cs₃'.parabolic ({0, 1} : Set (Fin 3)) : Subgroup W₃) : Set W₃).Finite)
    {z' w₁' : W₃}
    (hz'_not0 : cs₃'.simple 0 ∉ cs₃'.leftInversions z')
    (hz'_not1 : cs₃'.simple 1 ∉ cs₃'.leftInversions z')
    (hsep_z' : ∃ t : W₃,
      cs₃'.WallSeparatesFromWall t z' (cs₃'.simple 0) ∨
      cs₃'.WallSeparatesFromWall t z' (cs₃'.simple 1))
    (hw₁'_refl : cs₃'.IsReflection w₁')
    (hne'_0 : w₁' ≠ cs₃'.simple 0) (hne'_1 : w₁' ≠ cs₃'.simple 1)
    (hconj' : ∃ x ∈ Subgroup.closure ({cs₃'.simple 0, cs₃'.simple 1} : Set W₃),
      w₁' = x * cs₃'.simple 0 * x⁻¹ ∨ w₁' = x * cs₃'.simple 1 * x⁻¹) :
    ∃ u' : W₃, cs₃'.WallSeparatesFromWall u' z' w₁' := by
  have hm21 : M₃' 2 1 ≠ 2 := fun hm21_eq ↦
    not_infinite_of_M20_eq_two_of_M21_eq_two cs₃' hP01_fin hm20 hm21_eq hinf3
  let τ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let cs₃'' := cs₃'.reindex τ
  obtain ⟨_, hinv_τ, hsep_τ⟩ := reindex_wallSeparatesFromWall_iff cs₃' τ
  have hM''01 : 3 ≤ (CoxeterMatrix.reindex τ M₃') 0 1 := by
    change 3 ≤ M₃' 1 0
    rw [M₃'.symmetric]
    exact hm'_01
  have hM''20 : (CoxeterMatrix.reindex τ M₃') 2 0 ≠ 2 := hm21
  have hs0 : cs₃''.simple 0 = cs₃'.simple 1 := rfl
  have hs1 : cs₃''.simple 1 = cs₃'.simple 0 := rfl
  have hnot0 : cs₃''.simple 0 ∉ cs₃''.leftInversions z' := by rw [hinv_τ, hs0]; exact hz'_not1
  have hnot1 : cs₃''.simple 1 ∉ cs₃''.leftInversions z' := by rw [hinv_τ, hs1]; exact hz'_not0
  have hsep'' : ∃ t, cs₃''.WallSeparatesFromWall t z' (cs₃''.simple 0) ∨
      cs₃''.WallSeparatesFromWall t z' (cs₃''.simple 1) := by
    obtain ⟨t, ht⟩ := hsep_z'
    refine ⟨t, ?_⟩
    rw [hsep_τ, hsep_τ, hs0, hs1]; exact ht.symm
  have hne''0 : w₁' ≠ cs₃''.simple 0 := by rw [hs0]; exact hne'_1
  have hne''1 : w₁' ≠ cs₃''.simple 1 := by rw [hs1]; exact hne'_0
  have hconj'' : ∃ x ∈ Subgroup.closure ({cs₃''.simple 0, cs₃''.simple 1} : Set W₃),
      w₁' = x * cs₃''.simple 0 * x⁻¹ ∨ w₁' = x * cs₃''.simple 1 * x⁻¹ := by
    obtain ⟨x, hx, hxw⟩ := hconj'
    rw [hs0, hs1, Set.pair_comm]
    exact ⟨x, hx, hxw.symm⟩
  have hw₁''_refl : cs₃''.IsReflection w₁' :=
    (reindex_isReflection_iff cs₃' τ w₁').mpr hw₁'_refl
  obtain ⟨u', hu'⟩ := key_lemma_rankThree_oriented cs₃'' hinf3
    hM''01 hM''20 hnot0 hnot1 hsep'' hw₁''_refl hne''0 hne''1 hconj''
  exact ⟨u', (hsep_τ u' z' w₁').mp hu'⟩

private lemma acute_of_reindex {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {r q h₀ g w' v : W₃} {σ : Fin 3 ≃ Fin 3}
    (hfin_rq : (Subgroup.closure ({h₀⁻¹ * r * h₀, h₀⁻¹ * q * h₀} : Set W₃) : Set W₃).Finite)
    (hr₀_not : h₀⁻¹ * r * h₀ ∉ cs₃.leftInversions (h₀⁻¹ * g))
    (hq₀_not : h₀⁻¹ * q * h₀ ∉ cs₃.leftInversions (h₀⁻¹ * g))
    (hsep : ∃ u : W₃, cs₃.WallSeparatesFromWall u g r ∨ cs₃.WallSeparatesFromWall u g q)
    (hw' : cs₃.IsReflection w') (hne_r : w' ≠ r) (hne_q : w' ≠ q)
    (hconj : ∃ x ∈ Subgroup.closure ({r, q} : Set W₃),
      w' = x * r * x⁻¹ ∨ w' = x * q * x⁻¹)
    (hvr₀ : v * (h₀⁻¹ * r * h₀) * v⁻¹ = cs₃.simple (σ 0))
    (hvq₀ : v * (h₀⁻¹ * q * h₀) * v⁻¹ = cs₃.simple (σ 1))
    (hv_not0 : v * (h₀⁻¹ * r * h₀) * v⁻¹ ∉ cs₃.leftInversions v)
    (hv_not1 : v * (h₀⁻¹ * q * h₀) * v⁻¹ ∉ cs₃.leftInversions v)
    (hm_ge3 : 3 ≤ M₃ (σ 0) (σ 1)) :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' g w' := by
  let cs₃' := cs₃.reindex σ.symm
  let M₃' := CoxeterMatrix.reindex σ.symm M₃
  obtain ⟨_, hinv_iff', hsep_iff'⟩ := reindex_wallSeparatesFromWall_iff cs₃ σ.symm
  set z' := (v * h₀⁻¹) * g
  set w₁' := (v * h₀⁻¹) * w' * (v * h₀⁻¹)⁻¹
  have hcs3'_0 : cs₃'.simple 0 = (v * h₀⁻¹) * r * (v * h₀⁻¹)⁻¹ := by
    simpa [cs₃', mul_assoc, mul_inv_rev] using hvr₀.symm
  have hcs3'_1 : cs₃'.simple 1 = (v * h₀⁻¹) * q * (v * h₀⁻¹)⁻¹ := by
    simpa [cs₃', mul_assoc, mul_inv_rev] using hvq₀.symm
  have hz'_not0 : cs₃'.simple 0 ∉ cs₃'.leftInversions z' := by
    rw [hinv_iff', hcs3'_0]; intro h_in; apply hr₀_not
    rw [← cs₃.wallSeparatesVertices_one_iff]
    refine (cs₃.wallSeparatesVertices_mul_left_iff v (h₀⁻¹ * r * h₀) 1 (h₀⁻¹ * g)).mp ?_
    rw [mul_one, cs₃.wallSeparatesVertices_iff]
    refine ⟨hvr₀ ▸ cs₃.isReflection_simple (σ 0), iff_of_false hv_not0 ?_⟩
    simpa [z', mul_assoc, mul_inv_rev] using h_in
  have hz'_not1 : cs₃'.simple 1 ∉ cs₃'.leftInversions z' := by
    rw [hinv_iff', hcs3'_1]; intro h_in; apply hq₀_not
    rw [← cs₃.wallSeparatesVertices_one_iff]
    refine (cs₃.wallSeparatesVertices_mul_left_iff v (h₀⁻¹ * q * h₀) 1 (h₀⁻¹ * g)).mp ?_
    rw [mul_one, cs₃.wallSeparatesVertices_iff]
    refine ⟨hvq₀ ▸ cs₃.isReflection_simple (σ 1), iff_of_false hv_not1 ?_⟩
    simpa [z', mul_assoc, mul_inv_rev] using h_in
  have hsep_z' : ∃ t : W₃,
      cs₃'.WallSeparatesFromWall t z' (cs₃'.simple 0) ∨
      cs₃'.WallSeparatesFromWall t z' (cs₃'.simple 1) := by
    obtain ⟨u, hu⟩ := hsep
    refine ⟨(v * h₀⁻¹) * u * (v * h₀⁻¹)⁻¹, ?_⟩
    rw [hsep_iff', hsep_iff', hcs3'_0, hcs3'_1,
      cs₃.wallSeparatesFromWall_mul_left_iff, cs₃.wallSeparatesFromWall_mul_left_iff]
    exact hu
  have hinf3 : Infinite W₃ := by
    refine ⟨fun hfin ↦ ?_⟩
    obtain ⟨t, ht⟩ := hsep_z'
    rcases ht with h0 | h1
    · exact not_wallSeparatesFromWall_of_wallsIntersect cs₃'
        ((cs₃'.wallsIntersect_iff_finite_closure h0.1 h0.2.1 (cs₃'.wallSeparatesFromWall_ne h0)).mpr
          (Set.toFinite _)) h0
    · exact not_wallSeparatesFromWall_of_wallsIntersect cs₃'
        ((cs₃'.wallsIntersect_iff_finite_closure h1.1 h1.2.1 (cs₃'.wallSeparatesFromWall_ne h1)).mpr
          (Set.toFinite _)) h1
  have hm'_01 : 3 ≤ M₃' 0 1 := by simpa [M₃', CoxeterMatrix.reindex_apply] using hm_ge3
  have hw₁'_refl : cs₃'.IsReflection w₁' :=
    (reindex_isReflection_iff cs₃ σ.symm w₁').mpr (hw'.conj (v * h₀⁻¹))
  have hne'_0 : w₁' ≠ cs₃'.simple 0 := fun h ↦ hne_r (by
    rw [hcs3'_0] at h
    exact mul_left_cancel (mul_right_cancel h))
  have hne'_1 : w₁' ≠ cs₃'.simple 1 := fun h ↦ hne_q (by
    rw [hcs3'_1] at h
    exact mul_left_cancel (mul_right_cancel h))
  have hconj' : ∃ x ∈ Subgroup.closure ({cs₃'.simple 0, cs₃'.simple 1} : Set W₃),
      w₁' = x * cs₃'.simple 0 * x⁻¹ ∨ w₁' = x * cs₃'.simple 1 * x⁻¹ := by
    obtain ⟨x, hx, hxw⟩ := hconj
    refine ⟨(v * h₀⁻¹) * x * (v * h₀⁻¹)⁻¹,
      conj_mem_closure_pair hcs3'_0.symm hcs3'_1.symm hx, ?_⟩
    rcases hxw with rfl | rfl
    · left; rw [hcs3'_0]; simp [w₁', mul_assoc, mul_inv_rev]
    · right; rw [hcs3'_1]; simp [w₁', mul_assoc, mul_inv_rev]
  have h_orient : ∃ u' : W₃, cs₃'.WallSeparatesFromWall u' z' w₁' := by
    by_cases hm20 : M₃' 2 0 ≠ 2
    · exact key_lemma_rankThree_oriented cs₃' hinf3 hm'_01 hm20 hz'_not0 hz'_not1
        hsep_z' hw₁'_refl hne'_0 hne'_1 hconj'
    · push Not at hm20
      have hP01_fin :
          ((cs₃'.parabolic ({0, 1} : Set (Fin 3)) : Subgroup W₃) : Set W₃).Finite := by
        have hP01_sub :
            ((cs₃'.parabolic ({0, 1} : Set (Fin 3)) : Subgroup W₃) : Set W₃) ⊆
              (fun x ↦ v * x * v⁻¹) ''
                (Subgroup.closure ({h₀⁻¹ * r * h₀, h₀⁻¹ * q * h₀} : Set W₃) : Set W₃) := by
          change ((cs₃'.parabolic ({0, 1} : Set (Fin 3)) : Subgroup W₃) : Set W₃) ⊆
            ((Subgroup.closure ({h₀⁻¹ * r * h₀, h₀⁻¹ * q * h₀} : Set W₃)).map
              (MulAut.conj v).toMonoidHom : Set W₃)
          rw [SetLike.coe_subset_coe, cs₃'.parabolic_le_iff]
          intro k hk
          rcases hk with rfl | rfl
          · exact ⟨h₀⁻¹ * r * h₀, Subgroup.subset_closure (by simp),
              by rw [hcs3'_0]; simp [mul_assoc, mul_inv_rev]⟩
          · exact ⟨h₀⁻¹ * q * h₀, Subgroup.subset_closure (by simp),
              by rw [hcs3'_1]; simp [mul_assoc, mul_inv_rev]⟩
        exact (hfin_rq.image _).subset hP01_sub
      exact acute_m20_eq_two_case cs₃' hinf3 hm'_01 hm20 hP01_fin hz'_not0 hz'_not1
        hsep_z' hw₁'_refl hne'_0 hne'_1 hconj'
  obtain ⟨u', hu'⟩ := h_orient
  rw [hsep_iff'] at hu'
  refine ⟨(h₀ * v⁻¹) * u' * (h₀ * v⁻¹)⁻¹, ?_⟩
  have hg_eq : g = (h₀ * v⁻¹) * z' := by simp [z', mul_assoc]
  have hw'_eq : w' = (h₀ * v⁻¹) * w₁' * (h₀ * v⁻¹)⁻¹ := by
    simp [w₁', mul_assoc, mul_inv_rev]
  rw [hg_eq, hw'_eq, cs₃.wallSeparatesFromWall_mul_left_iff]
  exact hu'

/-- Rank-3 case of Lemma 3.2: if `r, q : W₃` are sharp-angled reflections in a
rank-3 Coxeter system `(W₃, S₃)`, `h₀ ∈ ⟨r, q⟩` witnesses an acute chamber (`h₀⁻¹ r h₀` and
`h₀⁻¹ q h₀` are canonical generators of `⟨r, q⟩` outside `L(h₀⁻¹ g)`), some wall separates `g` from
`r` or `q`, and `w'` is a reflection distinct from `r, q` conjugate to `r` or `q` by an element of
`⟨r, q⟩`, then some wall separates `g` from `w'`. -/
lemma key_lemma_rankThree_of_acute {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {r q g w' : W₃}
    (hsharp : IsSharpAngled cs₃ r q)
    {h₀ : W₃} (hh₀_mem : h₀ ∈ Subgroup.closure ({r, q} : Set W₃))
    (hr₀_can : h₀⁻¹ * r * h₀ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r, q} : Set W₃)))
    (hq₀_can : h₀⁻¹ * q * h₀ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r, q} : Set W₃)))
    (hr₀_not : h₀⁻¹ * r * h₀ ∉ cs₃.leftInversions (h₀⁻¹ * g))
    (hq₀_not : h₀⁻¹ * q * h₀ ∉ cs₃.leftInversions (h₀⁻¹ * g))
    (hsep : ∃ u : W₃, cs₃.WallSeparatesFromWall u g r ∨ cs₃.WallSeparatesFromWall u g q)
    (hw' : cs₃.IsReflection w') (hne_r : w' ≠ r) (hne_q : w' ≠ q)
    (hconj : ∃ x ∈ Subgroup.closure ({r, q} : Set W₃),
      w' = x * r * x⁻¹ ∨ w' = x * q * x⁻¹) :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' g w' := by
  classical
  obtain ⟨hwi, hnc, a_conj, i₀, i₁, ha_r, ha_q⟩ := hsharp
  have hr : cs₃.IsReflection r := hwi.1
  have hq : cs₃.IsReflection q := hwi.2.1
  set r₀ := h₀⁻¹ * r * h₀
  set q₀ := h₀⁻¹ * q * h₀
  have hcl_eq : Subgroup.closure ({r₀, q₀} : Set W₃) = Subgroup.closure ({r, q} : Set W₃) :=
    closure_conj_pair_eq hh₀_mem
  have hr₀_ne_q₀ : r₀ ≠ q₀ := fun h ↦ hnc (by
    have h2 : r = q := by
      calc
        r = h₀ * r₀ * h₀⁻¹ := by simp [r₀, mul_assoc]
        _ = h₀ * q₀ * h₀⁻¹ := by rw [h]
        _ = q := by simp [q₀, mul_assoc]
    rw [h2])
  have hnc₀ : ¬ Commute r₀ q₀ := fun hc ↦ hnc (by
    change r * q = q * r
    have h1' : h₀⁻¹ * (r * q) * h₀ = h₀⁻¹ * (q * r) * h₀ := by
      calc
        h₀⁻¹ * (r * q) * h₀ = r₀ * q₀ := by simp [r₀, q₀, mul_assoc]
        _ = q₀ * r₀ := hc.eq
        _ = h₀⁻¹ * (q * r) * h₀ := by simp [r₀, q₀, mul_assoc]
    have h1'' : h₀⁻¹ * ((r * q) * h₀) = h₀⁻¹ * ((q * r) * h₀) := by
      simpa [mul_assoc] using h1'
    exact mul_right_cancel (mul_left_cancel h1''))
  let a := a_conj * h₀
  have har₀ : a * r₀ * a⁻¹ = cs₃.simple i₀ := by simpa [a, r₀, mul_assoc] using ha_r
  have haq₀ : a * q₀ * a⁻¹ = cs₃.simple i₁ := by simpa [a, q₀, mul_assoc] using ha_q
  have hi01 : i₀ ≠ i₁ := fun h ↦ hr₀_ne_q₀ (by
    have h1 : a * (r₀ * a⁻¹) = a * (q₀ * a⁻¹) := by
      simpa [mul_assoc] using (har₀.trans (congrArg cs₃.simple h) |>.trans haq₀.symm)
    exact mul_right_cancel (mul_left_cancel h1))
  have hfin_rq : (Subgroup.closure ({r₀, q₀} : Set W₃) : Set W₃).Finite := by
    rw [hcl_eq]
    exact (cs₃.wallsIntersect_iff_finite_closure hr hq
      (fun h ↦ hnc (h ▸ Commute.refl q))).mp hwi
  have hm01_ge3 : 3 ≤ M₃ i₀ i₁ := acute_m01_ge_three cs₃ hi01 hfin_rq hnc₀ har₀ haq₀
  obtain ⟨v, σ, hvr₀, hvq₀, hv_not0, hv_not1, hm_ge3⟩ :=
    acute_exists_reindex cs₃ (hcl_eq ▸ hr₀_can) (hcl_eq ▸ hq₀_can)
      hr₀_ne_q₀ hi01 hm01_ge3 har₀ haq₀
  exact acute_of_reindex cs₃ hfin_rq hr₀_not hq₀_not hsep hw' hne_r hne_q hconj
    hvr₀ hvq₀ hv_not0 hv_not1 hm_ge3

end RankThreeAcute

end Papers.arxiv_2206_07804
