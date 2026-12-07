module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Larki, "Exel-Pardo algebras of
   self-similar $k$-graphs", arXiv:2202.06906, https://arxiv.org/abs/2202.06906. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06906.SteinbergGroupoid
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Section 5 (Part 1b): Bisection Products and Ample Hausdorff Topology on $\mathcal{G}_{G, \Lambda}$

This module continues the formalization of Section 5 (`main.tex:433, 469-473, 498-506`) of
Hossein Larki, *Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v2`):

* Setwise bisection multiplication $BC$, the minimal-common-extension expansion of
  $Z(\mu, g, \nu) Z(\alpha, h, \beta)$, the generator factorization (`main.tex:503`), and the
  Exel-Pardo generator basic-set identities.
* The locally compact Hausdorff cylinder topology on $\Lambda^\infty$, with compactness of every
  cylinder $Z(\mu)$ proved via Tychonoff's theorem (`isCompact_univ_pi`).
* The ample Hausdorff topology on $\mathcal{G}_{G, \Lambda}$ (`[li19, Proposition 3.11]`,
  `main.tex:469-473`) when $(G, \Lambda)$ is pseudo-free: basic sets $Z(\mu, g, \nu)$ form a
  topological basis of compact open bisections, $r, s, (\cdot)^{-1}$ and the $\mathbb{Z}^k$-degree
  cocycle are continuous, $r$ and $s$ are open maps restricting to homeomorphisms on every compact
  open bisection, $\mathcal{G}_{G, \Lambda}$ is Hausdorff, the unit space
  $\mathcal{G}_{G, \Lambda}^{(0)}$ is clopen, and compact open bisections are closed under
  inversion, intersection, set difference, and bisection multiplication, with every compact open
  subset decomposing as a finite pairwise-disjoint union of basic sets.
-/

namespace Papers.arxiv_2202_06906

universe u v w

public section

/-! ## Setwise bisection multiplication and Exel-Pardo generator identities -/

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}
variable (S : SelfSimilarKGraph G Γ)

/-- Setwise product $BC := \{\alpha\beta : \alpha \in B, \beta \in C, s(\alpha) = r(\beta)\}$
of subsets of $\mathcal{G}_{G, \Lambda}$ (`main.tex:503`). -/
def bisectionMul (B C : Set (EPGroupoid S)) : Set (EPGroupoid S) :=
  { γ | ∃ α ∈ B, ∃ β ∈ C, ∃ h : α.s = β.r, EPGroupoid.comp α β h = γ }

theorem mem_bisectionMul_iff {B C : Set (EPGroupoid S)} {γ : EPGroupoid S} :
    γ ∈ S.bisectionMul B C ↔
      ∃ α ∈ B, ∃ β ∈ C, ∃ h : α.s = β.r, EPGroupoid.comp α β h = γ := by rfl

@[simp]
theorem bisectionMul_empty (B : Set (EPGroupoid S)) : S.bisectionMul B ∅ = ∅ := by
  ext γ; simp [bisectionMul]

@[simp]
theorem empty_bisectionMul (C : Set (EPGroupoid S)) : S.bisectionMul ∅ C = ∅ := by
  ext γ; simp [bisectionMul]

theorem bisectionMul_assoc (A B C : Set (EPGroupoid S)) :
    S.bisectionMul (S.bisectionMul A B) C = S.bisectionMul A (S.bisectionMul B C) := by
  ext δ
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, h₁, rfl⟩, γ, hγ, h₂, rfl⟩
    have h₂' : β.s = γ.r := by simpa using h₂
    exact ⟨α, hα, EPGroupoid.comp β γ h₂', ⟨β, hβ, γ, hγ, h₂', rfl⟩, by simpa using h₁,
      (EPGroupoid.comp_assoc α β γ h₁ h₂').symm⟩
  · rintro ⟨α, hα, _, ⟨β, hβ, γ, hγ, h₂, rfl⟩, h₁, rfl⟩
    have h₁' : α.s = β.r := by simpa using h₁
    exact ⟨EPGroupoid.comp α β h₁', ⟨α, hα, β, hβ, h₁', rfl⟩, γ, hγ, by simpa using h₂,
      EPGroupoid.comp_assoc α β γ h₁' h₂⟩

theorem inv_image_bisectionMul (B C : Set (EPGroupoid S)) :
    EPGroupoid.inv '' S.bisectionMul B C =
      S.bisectionMul (EPGroupoid.inv '' C) (EPGroupoid.inv '' B) := by
  ext γ
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, h, rfl⟩, rfl⟩
    exact ⟨β.inv, ⟨β, hβ, rfl⟩, α.inv, ⟨α, hα, rfl⟩, by simpa using h.symm,
      (EPGroupoid.inv_comp α β h).symm⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, _, ⟨α, hα, rfl⟩, h, rfl⟩
    have h' : α.s = β.r := by simpa using h.symm
    exact ⟨EPGroupoid.comp α β h', ⟨α, hα, β, hβ, h', rfl⟩, EPGroupoid.inv_comp α β h'⟩

theorem bisectionMul_biUnion_left {ι : Type*} (p : ι → Prop) (f : ι → Set (EPGroupoid S))
    (C : Set (EPGroupoid S)) :
    S.bisectionMul (⋃ i, ⋃ (_ : p i), f i) C = ⋃ i, ⋃ (_ : p i), S.bisectionMul (f i) C := by
  ext γ
  simp only [mem_bisectionMul_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨α, ⟨i, hi, hα⟩, β, hβ, h, rfl⟩
    exact ⟨i, hi, α, hα, β, hβ, h, rfl⟩
  · rintro ⟨i, hi, α, hα, β, hβ, h, rfl⟩
    exact ⟨α, ⟨i, hi, hα⟩, β, hβ, h, rfl⟩

theorem bisectionMul_biUnion_right {ι : Type*} (B : Set (EPGroupoid S))
    (p : ι → Prop) (f : ι → Set (EPGroupoid S)) :
    S.bisectionMul B (⋃ i, ⋃ (_ : p i), f i) = ⋃ i, ⋃ (_ : p i), S.bisectionMul B (f i) := by
  ext γ
  simp only [mem_bisectionMul_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨α, hα, β, ⟨i, hi, hβ⟩, h, rfl⟩
    exact ⟨i, hi, α, hα, β, hβ, h, rfl⟩
  · rintro ⟨i, hi, α, hα, β, hβ, h, rfl⟩
    exact ⟨α, hα, β, ⟨i, hi, hβ⟩, h, rfl⟩

/-- Product of two basic sets expands as a finite disjoint union indexed by minimal common
extensions $\Lambda^{\mathrm{min}}(\nu, \alpha)$:
$$Z(\mu, g, \nu) Z(\alpha, h, \beta) =
\bigsqcup_{(p_1, p_2) \in \Lambda^{\mathrm{min}}(\nu, \alpha)}
Z\big(\mu(g \cdot p_1),\, \varphi(g, p_1)\varphi(h^{-1}, p_2)^{-1},\,
\beta(h^{-1} \cdot p_2)\big).$$ -/
theorem basicSet_mul_basicSet {μ ν α β : Λ} {g h : G}
    (hμν : Γ.s μ = S.act g (Γ.s ν)) (hαβ : Γ.s α = S.act h (Γ.s β)) :
    S.bisectionMul (S.basicSet μ g ν) (S.basicSet α h β) =
      ⋃ p ∈ Γ.minExtFinset ν α,
        S.basicSet (Γ.comp μ (S.act g p.1))
          (S.phi g p.1 * (S.phi h⁻¹ p.2)⁻¹)
          (Γ.comp β (S.act h⁻¹ p.2)) := by
  ext γ
  constructor
  · rintro ⟨a, ha_mem, b, hb_mem, hab, rfl⟩
    rcases S.mem_basicSet_iff.mp ha_mem with ⟨_, x, hx, ha⟩
    rcases S.mem_basicSet_iff.mp hb_mem with ⟨_, y, hy, hb⟩
    have hab' : x.prepend ν hx =
        (S.actInfinitePath h y).prepend α (by rw [hαβ, hy, S.r_actInfinitePath]) := by
      rw [EPGroupoid.s_def, EPGroupoid.r_def, ha, hb] at hab
      simpa using hab
    let m : Fin k → ℕ := Γ.d ν ⊔ Γ.d α
    let m₁ : Fin k → ℕ := m - Γ.d ν
    let m₂ : Fin k → ℕ := m - Γ.d α
    have hm₁ : Γ.d ν + m₁ = m := by
      ext i; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d ν) (b := Γ.d α) i)
    have hm₂ : Γ.d α + m₂ = m := by
      ext i; exact Nat.add_sub_of_le (le_sup_right (a := Γ.d ν) (b := Γ.d α) i)
    let p₁ : Λ := x.seg 0 m₁
    let q : Λ := y.seg 0 m₂
    let p₂ : Λ := S.act h q
    have hνp₁ : Γ.s ν = Γ.r p₁ := by rw [hx, x.r_seg_zero]
    have hβq : Γ.s β = Γ.r q := by rw [hy, y.r_seg_zero]
    have hαp₂ : Γ.s α = Γ.r p₂ := by rw [S.r_act, ← hβq, hαβ]
    have hcomp_eq : Γ.comp ν p₁ = Γ.comp α p₂ := by
      have hseg := congrArg (fun u : Γ.InfinitePath ↦ u.seg 0 m) hab'
      have h1 : (x.prepend ν hx).seg 0 m = Γ.comp ν p₁ := by
        rw [← hm₁, x.prepend_seg_zero_add]
      have h2 : ((S.actInfinitePath h y).prepend α
          (by rw [hαβ, hy, S.r_actInfinitePath])).seg 0 m = Γ.comp α p₂ := by
        rw [← hm₂, KGraph.InfinitePath.prepend_seg_zero_add, S.actInfinitePath_seg_zero]
      rw [← h1, ← h2, hseg]
    have hp_mem : (p₁, p₂) ∈ Γ.minExtFinset ν α := by
      rw [Γ.mem_minExtFinset, Γ.mem_minExt]
      exact ⟨hνp₁, hαp₂, hcomp_eq, by rw [Γ.d_comp hνp₁, x.d_seg_zero, hm₁]⟩
    refine Set.mem_iUnion₂.mpr ⟨(p₁, p₂), hp_mem, ?_⟩
    have hq_eq : S.act h⁻¹ p₂ = q := S.act_inv_act h q
    have hphi_eq : (S.phi h⁻¹ p₂)⁻¹ = S.phi h q := by rw [S.phi_inv_act, inv_inv]
    rw [hq_eq, hphi_eq]
    have hz_eq : x.shift m₁ = S.actInfinitePath (S.phi h q) (y.shift m₂) := by
      have hsh := congrArg (fun u : Γ.InfinitePath ↦ u.shift m) hab'
      have h1 : (x.prepend ν hx).shift m = x.shift m₁ := by
        rw [← hm₁, ← KGraph.InfinitePath.shift_add, KGraph.InfinitePath.shift_prepend_d]
      have h2 : ((S.actInfinitePath h y).prepend α
          (by rw [hαβ, hy, S.r_actInfinitePath])).shift m =
          S.actInfinitePath (S.phi h q) (y.shift m₂) := by
        rw [← hm₂, ← KGraph.InfinitePath.shift_add, KGraph.InfinitePath.shift_prepend_d,
          S.shift_actInfinitePath]
      rw [← h1, ← h2, hsh]
    have hs₁ : Γ.s μ = Γ.r (S.act g p₁) := by rw [S.r_act, ← hνp₁, hμν]
    have hμ₁ : Γ.s (Γ.comp μ (S.act g p₁)) = S.act (S.phi g p₁) (Γ.s (Γ.comp ν p₁)) := by
      rw [Γ.s_comp hs₁, Γ.s_comp hνp₁, S.s_act, S.phi_act_s]
    have hη : Γ.s (Γ.comp ν p₁) = S.act (S.phi h q) (Γ.s (Γ.comp β q)) := by
      rw [hcomp_eq, Γ.s_comp hαp₂, Γ.s_comp hβq, S.s_act, S.phi_act_s]
    have hw : Γ.s (Γ.comp β q) = (y.shift m₂).r := by rw [Γ.s_comp hβq, y.r_shift]
    have ha_ref : a.val = S.epTriple (Γ.comp μ (S.act g p₁)) (Γ.comp ν p₁) (S.phi g p₁)
        (S.actInfinitePath (S.phi h q) (y.shift m₂)) hμ₁
        (by rw [hη, hw, S.r_actInfinitePath]) := by
      rw [ha]
      have htmp : S.epTriple μ ν g x hμν hx =
          S.epTriple μ ν g ((x.shift m₁).prepend p₁ (x.r_shift m₁).symm) hμν
            (by rw [KGraph.InfinitePath.r_prepend, hνp₁]) := by
        congr 1; exact (x.prepend_seg_zero_shift m₁).symm
      rw [htmp, S.epTriple_prepend μ ν p₁ g (x.shift m₁) hμν hνp₁ (x.r_shift m₁).symm]
      congr 1
    have hb_ref : b.val = S.epTriple (Γ.comp ν p₁) (Γ.comp β q) (S.phi h q) (y.shift m₂)
        hη hw := by
      rw [hb]
      have htmp : S.epTriple α β h y hαβ hy =
          S.epTriple α β h ((y.shift m₂).prepend q (y.r_shift m₂).symm) hαβ
            (by rw [KGraph.InfinitePath.r_prepend, hβq]) := by
        congr 1; exact (y.prepend_seg_zero_shift m₂).symm
      rw [htmp, S.epTriple_prepend α β q h (y.shift m₂) hαβ hβq (y.r_shift m₂).symm]
      congr 1; exact hcomp_eq.symm
    refine S.mem_basicSet_iff.mpr ⟨by rw [hμ₁, hη, S.mul_act], y.shift m₂, hw, ?_⟩
    have hmatch := S.epTriple_mul_matched
      (Γ.comp μ (S.act g p₁)) (Γ.comp ν p₁) (Γ.comp β q) (S.phi g p₁) (S.phi h q) (y.shift m₂)
      hμ₁ hη hw
    rw [EPGroupoid.val_comp, EPGroupoid.r_def, EPGroupoid.gammaCocycle_def,
      EPGroupoid.gammaCocycle_def, EPGroupoid.s_def, ha_ref, hb_ref]
    exact hmatch
  · intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨p, hp, hγ⟩
    rcases S.mem_basicSet_iff.mp hγ with ⟨_, w, hw, hval⟩
    rw [Γ.mem_minExtFinset, Γ.mem_minExt] at hp
    rcases hp with ⟨hνp₁, hαp₂, hcomp_eq, _⟩
    let q : Λ := S.act h⁻¹ p.2
    have hβq : Γ.s β = Γ.r q := by rw [S.r_act, ← hαp₂, hαβ, S.act_inv_act]
    have hqw : Γ.s q = w.r := by rw [← Γ.s_comp hβq, hw]
    have hphi_eq : S.phi h q = (S.phi h⁻¹ p.2)⁻¹ := S.phi_act_inv h p.2
    have hsp : Γ.s p.1 = Γ.s p.2 := by
      have := congrArg Γ.s hcomp_eq
      rwa [Γ.s_comp hνp₁, Γ.s_comp hαp₂] at this
    let y : Γ.InfinitePath := w.prepend q hqw
    have hy : Γ.s β = y.r := by rw [KGraph.InfinitePath.r_prepend, hβq]
    let z : Γ.InfinitePath := S.actInfinitePath (S.phi h q) w
    have hp₁z : Γ.s p.1 = z.r := by
      rw [S.r_actInfinitePath, ← hqw, S.phi_act_s, S.s_act, S.act_act_inv, hsp]
    let x : Γ.InfinitePath := z.prepend p.1 hp₁z
    have hx : Γ.s ν = x.r := by rw [KGraph.InfinitePath.r_prepend, hνp₁]
    let a := EPGroupoid.ofParams S μ ν g x hμν hx
    let b := EPGroupoid.ofParams S α β h y hαβ hy
    have hs₁ : Γ.s μ = Γ.r (S.act g p.1) := by rw [S.r_act, ← hνp₁, hμν]
    have hμ₁ : Γ.s (Γ.comp μ (S.act g p.1)) = S.act (S.phi g p.1) (Γ.s (Γ.comp ν p.1)) := by
      rw [Γ.s_comp hs₁, Γ.s_comp hνp₁, S.s_act, S.phi_act_s]
    have hη : Γ.s (Γ.comp ν p.1) = S.act (S.phi h q) (Γ.s (Γ.comp β q)) := by
      rw [hcomp_eq, Γ.s_comp hαp₂, Γ.s_comp hβq, S.phi_act_s, S.s_act, S.act_act_inv]
    have ha_ref : a.val = S.epTriple (Γ.comp μ (S.act g p.1)) (Γ.comp ν p.1) (S.phi g p.1) z
        hμ₁ (by rw [Γ.s_comp hνp₁, hp₁z]) := by
      rw [EPGroupoid.val_ofParams]
      exact S.epTriple_prepend μ ν p.1 g z hμν hνp₁ hp₁z
    have hb_ref : b.val = S.epTriple (Γ.comp ν p.1) (Γ.comp β q) (S.phi h q) w hη hw := by
      rw [EPGroupoid.val_ofParams]
      have h1 := S.epTriple_prepend α β q h w hαβ hβq hqw
      have h2 : Γ.comp α (S.act h q) = Γ.comp ν p.1 := by rw [S.act_act_inv, hcomp_eq]
      exact h1.trans (by congr 1)
    have hab : a.s = b.r := by
      rw [EPGroupoid.s_def, EPGroupoid.r_def, ha_ref, hb_ref]
      simp [z]
    refine ⟨a, S.ofParams_mem_basicSet μ ν g x hμν hx,
      b, S.ofParams_mem_basicSet α β h y hαβ hy, hab, ?_⟩
    apply EPGroupoid.ext
    rw [hval, EPGroupoid.val_comp, EPGroupoid.r_def, EPGroupoid.gammaCocycle_def,
      EPGroupoid.gammaCocycle_def, EPGroupoid.s_def, ha_ref, hb_ref]
    have hmatch := S.epTriple_mul_matched
      (Γ.comp μ (S.act g p.1)) (Γ.comp ν p.1) (Γ.comp β q) (S.phi g p.1) (S.phi h q) w
      hμ₁ hη hw
    simp_rw [← hphi_eq]
    exact hmatch

/-- The summands in `basicSet_mul_basicSet` indexed by $\Lambda^{\mathrm{min}}(\nu, \alpha)$
are pairwise disjoint. -/
theorem pairwiseDisjoint_basicSet_minExt {μ ν α β : Λ} {g h : G}
    (hμν : Γ.s μ = S.act g (Γ.s ν)) (hαβ : Γ.s α = S.act h (Γ.s β)) :
    (Γ.minExtFinset ν α : Set (Λ × Λ)).PairwiseDisjoint
      (fun p ↦ S.basicSet (Γ.comp μ (S.act g p.1))
        (S.phi g p.1 * (S.phi h⁻¹ p.2)⁻¹)
        (Γ.comp β (S.act h⁻¹ p.2))) := by
  intro p hp q hq hne
  rw [Finset.mem_coe, Γ.mem_minExtFinset] at hp hq
  have hp_mem := (Γ.mem_minExt).mp hp
  have hq_mem := (Γ.mem_minExt).mp hq
  have hdp₁ := Γ.d_fst_of_mem_minExt hp
  have hdp₂ := Γ.d_snd_of_mem_minExt hp
  have hdq₁ := Γ.d_fst_of_mem_minExt hq
  have hdq₂ := Γ.d_snd_of_mem_minExt hq
  have hs_p1 : Γ.s μ = Γ.r (S.act g p.1) := by rw [S.r_act, ← hp_mem.1, hμν]
  have hs_q1 : Γ.s μ = Γ.r (S.act g q.1) := by rw [S.r_act, ← hq_mem.1, hμν]
  have hs_p2 : Γ.s β = Γ.r (S.act h⁻¹ p.2) := by
    rw [S.r_act, ← hp_mem.2.1, hαβ, S.act_inv_act]
  have hs_q2 : Γ.s β = Γ.r (S.act h⁻¹ q.2) := by
    rw [S.r_act, ← hq_mem.2.1, hαβ, S.act_inv_act]
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro γ hγp hγq
  have hrp := S.r_seg_of_mem_basicSet hγp
  have hrq := S.r_seg_of_mem_basicSet hγq
  have hsp := S.s_seg_of_mem_basicSet hγp
  have hsq := S.s_seg_of_mem_basicSet hγq
  have hd_r : Γ.d (Γ.comp μ (S.act g p.1)) = Γ.d (Γ.comp μ (S.act g q.1)) := by
    rw [Γ.d_comp hs_p1, Γ.d_comp hs_q1, S.d_act, S.d_act, hdp₁, hdq₁]
  have hd_s : Γ.d (Γ.comp β (S.act h⁻¹ p.2)) = Γ.d (Γ.comp β (S.act h⁻¹ q.2)) := by
    rw [Γ.d_comp hs_p2, Γ.d_comp hs_q2, S.d_act, S.d_act, hdp₂, hdq₂]
  rw [hd_r] at hrp; rw [hd_s] at hsp
  have hpq1 : p.1 = q.1 :=
    S.act_injective g (Γ.comp_left_cancel hs_p1 hs_q1 (hrp.symm.trans hrq))
  have hpq2 : p.2 = q.2 :=
    S.act_injective h⁻¹ (Γ.comp_left_cancel hs_p2 hs_q2 (hsp.symm.trans hsq))
  exact hne (Prod.ext hpq1 hpq2)

private theorem minExtFinset_of_d_eq {μ ν : Λ} (hd : Γ.d μ = Γ.d ν) :
    Γ.minExtFinset μ ν = if μ = ν then {(Γ.s μ, Γ.s μ)} else ∅ := by
  ext p
  rw [Γ.mem_minExtFinset, Γ.mem_minExt]
  split_ifs with hμν
  · subst hμν
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hr1, hr2, hcomp, hdeg⟩
      rw [sup_idem, Γ.d_comp hr1] at hdeg
      have hd1 : Γ.d p.1 = 0 := by
        ext i; have hi := congrFun hdeg i
        change Γ.d μ i + Γ.d p.1 i = Γ.d μ i at hi
        change Γ.d p.1 i = 0; omega
      have hdeg2 := hdeg
      rw [← Γ.d_comp hr1, hcomp, Γ.d_comp hr2] at hdeg2
      have hd2 : Γ.d p.2 = 0 := by
        ext i; have hi := congrFun hdeg2 i
        change Γ.d μ i + Γ.d p.2 i = Γ.d μ i at hi
        change Γ.d p.2 i = 0; omega
      exact Prod.ext (by rw [← Γ.r_of_d_eq_zero hd1, hr1]) (by rw [← Γ.r_of_d_eq_zero hd2, hr2])
    · rintro rfl
      exact ⟨(Γ.r_s μ).symm, (Γ.r_s μ).symm, rfl, by rw [Γ.comp_s_self, sup_idem]⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hr1, hr2, hcomp, hdeg⟩
    rw [hd, sup_idem] at hdeg
    have hd1 : Γ.d p.1 = 0 := by
      rw [Γ.d_comp hr1, hd] at hdeg
      ext i; have hi := congrFun hdeg i
      change Γ.d ν i + Γ.d p.1 i = Γ.d ν i at hi; change Γ.d p.1 i = 0; omega
    have hd2 : Γ.d p.2 = 0 := by
      rw [hcomp, Γ.d_comp hr2] at hdeg
      ext i; have hi := congrFun hdeg i
      change Γ.d ν i + Γ.d p.2 i = Γ.d ν i at hi; change Γ.d p.2 i = 0; omega
    have hp1 : p.1 = Γ.s μ := by rw [← Γ.r_of_d_eq_zero hd1, hr1]
    have hp2 : p.2 = Γ.s ν := by rw [← Γ.r_of_d_eq_zero hd2, hr2]
    rw [hp1, hp2, Γ.comp_s_self, Γ.comp_s_self] at hcomp
    exact hμν hcomp

private theorem minExtFinset_vertex_left {v : Λ} (hv : Γ.d v = 0) (μ : Λ) :
    Γ.minExtFinset v μ = if v = Γ.r μ then {(μ, Γ.s μ)} else ∅ := by
  ext p
  rw [Γ.mem_minExtFinset, Γ.mem_minExt]
  have hsup : Γ.d v ⊔ Γ.d μ = Γ.d μ := by
    rw [hv]; ext i; exact Nat.zero_max (Γ.d μ i)
  split_ifs with hvr
  · simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hr1, hr2, hcomp, hdeg⟩
      rw [hsup, hcomp, Γ.d_comp hr2] at hdeg
      have hd2 : Γ.d p.2 = 0 := by
        ext i; have hi := congrFun hdeg i
        change Γ.d μ i + Γ.d p.2 i = Γ.d μ i at hi; change Γ.d p.2 i = 0; omega
      have hp2 : p.2 = Γ.s μ := by rw [← Γ.r_of_d_eq_zero hd2, hr2]
      have hp1 : p.1 = μ := by
        rw [hp2, Γ.comp_s_self] at hcomp
        rw [Γ.s_of_d_eq_zero hv] at hr1
        rw [hr1, Γ.r_comp_self] at hcomp
        exact hcomp
      exact Prod.ext hp1 hp2
    · rintro rfl
      refine ⟨by rw [Γ.s_of_d_eq_zero hv, hvr], (Γ.r_s μ).symm, ?_, ?_⟩
      · rw [hvr, Γ.r_comp_self, Γ.comp_s_self]
      · rw [hvr, Γ.r_comp_self, ← hvr, hsup]
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hr1, hr2, hcomp, _⟩
    have hr := congrArg Γ.r hcomp
    rw [Γ.r_comp hr1, Γ.r_comp hr2, Γ.r_of_d_eq_zero hv] at hr
    exact hvr hr

private theorem comp_s_s (μ : Λ) : Γ.comp (Γ.s μ) (Γ.s μ) = Γ.s μ := by
  have h := Γ.comp_s_self (Γ.s μ)
  rwa [Γ.s_s] at h

/-- Factorization of every basic set into generators (`main.tex:503`):
$$Z(\mu, g, \nu) = Z(\mu, e_G, s(\mu))\, Z(s(\mu), g, s(\nu))\, Z(\nu, e_G, s(\nu))^{-1}.$$ -/
theorem basicSet_mul_basicSet_factor {μ ν : Λ} {g : G} (hμν : Γ.s μ = S.act g (Γ.s ν)) :
    S.basicSet μ g ν =
      S.bisectionMul
        (S.bisectionMul (S.basicSet μ 1 (Γ.s μ)) (S.basicSet (Γ.s μ) g (Γ.s ν)))
        (EPGroupoid.inv '' S.basicSet ν 1 (Γ.s ν)) := by
  have h1 : S.bisectionMul (S.basicSet μ 1 (Γ.s μ)) (S.basicSet (Γ.s μ) g (Γ.s ν)) =
      S.basicSet μ g (Γ.s ν) := by
    rw [S.basicSet_mul_basicSet (by rw [Γ.s_s, S.one_act]) (by rw [Γ.s_s, Γ.s_s, hμν]),
      minExtFinset_of_d_eq rfl]
    simp only [↓reduceIte, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Γ.s_s]
    have hg1 : S.act g⁻¹ (Γ.s μ) = Γ.s ν := by rw [hμν, S.act_inv_act]
    rw [S.one_act, Γ.comp_s_self, S.phi_one, one_mul, S.phi_vertex g⁻¹ (Γ.d_s μ), inv_inv,
      hg1, comp_s_s]
  rw [h1, S.inv_image_basicSet, inv_one,
    S.basicSet_mul_basicSet (by rw [Γ.s_s, hμν]) (by rw [Γ.s_s, S.one_act]),
    minExtFinset_of_d_eq rfl]
  simp only [↓reduceIte, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Γ.s_s]
  rw [← hμν, Γ.comp_s_self, S.phi_vertex g (Γ.d_s ν), S.phi_vertex 1⁻¹ (Γ.d_s ν), inv_one,
    inv_one, mul_one, S.one_act, Γ.comp_s_self]

/-- Generator product identity (CK1): for vertices $v, w \in \Lambda^0$,
$Z(v, 1, v) Z(w, 1, w) = \delta_{v, w} Z(v, 1, v)$. -/
theorem basicSet_vertex_mul_vertex {v w : Λ} (hv : Γ.d v = 0) (hw : Γ.d w = 0) :
    S.bisectionMul (S.basicSet v 1 v) (S.basicSet w 1 w) =
      if v = w then S.basicSet v 1 v else ∅ := by
  rw [S.basicSet_mul_basicSet (by rw [S.one_act]) (by rw [S.one_act]),
    minExtFinset_of_d_eq (hv.trans hw.symm)]
  split_ifs with hvw
  · subst hvw
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    rw [S.one_act, Γ.comp_s_self, S.phi_one, one_mul, S.phi_vertex 1⁻¹ (Γ.d_s v), inv_one,
      inv_one, S.one_act, Γ.comp_s_self]
  · simp

/-- Generator product identity (CK2): for $\mu, \nu \in \Lambda$,
$Z(\mu, 1, s(\mu)) Z(\nu, 1, s(\nu)) = \delta_{s(\mu), r(\nu)} Z(\mu\nu, 1, s(\nu))$. -/
theorem basicSet_path_mul_path (μ ν : Λ) :
    S.bisectionMul (S.basicSet μ 1 (Γ.s μ)) (S.basicSet ν 1 (Γ.s ν)) =
      if Γ.s μ = Γ.r ν then S.basicSet (Γ.comp μ ν) 1 (Γ.s ν) else ∅ := by
  rw [S.basicSet_mul_basicSet (by rw [Γ.s_s, S.one_act]) (by rw [Γ.s_s, S.one_act]),
    minExtFinset_vertex_left (Γ.d_s μ) ν]
  split_ifs with hsr
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    rw [S.one_act, S.phi_one, one_mul, S.phi_vertex 1⁻¹ (Γ.d_s ν), inv_one, inv_one,
      S.one_act, comp_s_s]
  · simp

/-- Generator product identity (CK3a):
$Z(s(\mu), 1, \mu) Z(\mu, 1, s(\mu)) = Z(s(\mu), 1, s(\mu))$. -/
theorem basicSet_star_path_mul_path_self (μ : Λ) :
    S.bisectionMul (S.basicSet (Γ.s μ) 1 μ) (S.basicSet μ 1 (Γ.s μ)) =
      S.basicSet (Γ.s μ) 1 (Γ.s μ) := by
  rw [S.basicSet_mul_basicSet (by rw [Γ.s_s, S.one_act]) (by rw [Γ.s_s, S.one_act]),
    minExtFinset_of_d_eq rfl]
  simp only [↓reduceIte, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  rw [S.one_act, comp_s_s, S.phi_one, one_mul, S.phi_vertex 1⁻¹ (Γ.d_s μ), inv_one,
    inv_one, S.one_act, comp_s_s]

/-- Generator product identity (CK3b): for distinct paths $\mu \neq \nu$ of equal degree
$d(\mu) = d(\nu)$, $Z(s(\mu), 1, \mu) Z(\nu, 1, s(\nu)) = \emptyset$. -/
theorem basicSet_star_path_mul_path_of_d_eq_of_ne {μ ν : Λ}
    (hd : Γ.d μ = Γ.d ν) (hne : μ ≠ ν) :
    S.bisectionMul (S.basicSet (Γ.s μ) 1 μ) (S.basicSet ν 1 (Γ.s ν)) = ∅ := by
  rw [S.basicSet_mul_basicSet (by rw [Γ.s_s, S.one_act]) (by rw [Γ.s_s, S.one_act]),
    minExtFinset_of_d_eq hd]
  simp [hne]

/-- Range projection basic-set identity:
$Z(\mu, 1, s(\mu)) Z(s(\mu), 1, \mu) = Z(\mu, 1, \mu)$. -/
theorem basicSet_path_mul_star_path (μ : Λ) :
    S.bisectionMul (S.basicSet μ 1 (Γ.s μ)) (S.basicSet (Γ.s μ) 1 μ) =
      S.basicSet μ 1 μ := by
  rw [S.basicSet_mul_basicSet (by rw [Γ.s_s, S.one_act]) (by rw [Γ.s_s, S.one_act]),
    minExtFinset_of_d_eq rfl]
  simp only [↓reduceIte, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Γ.s_s]
  rw [S.one_act, Γ.comp_s_self, S.phi_one, one_mul, S.phi_vertex 1⁻¹ (Γ.d_s μ), inv_one,
    inv_one, S.one_act, Γ.comp_s_self]

/-- Generator decomposition identity (CK4): for every $v \in \Lambda^0$ and $n \in \mathbb{N}^k$,
$Z(v, 1, v) = \bigsqcup_{\mu \in v\Lambda^n} Z(\mu, 1, \mu)$. -/
theorem basicSet_vertex_eq_biUnion_rowSlice {v : Λ} (hv : Γ.d v = 0) (n : Fin k → ℕ) :
    S.basicSet v 1 v = ⋃ μ ∈ Γ.rowSlice v n, S.basicSet μ 1 μ := by
  have href := S.basicSet_eq_biUnion_rowSlice (μ := v) (ν := v) (g := 1) (by rw [S.one_act]) n
  rw [Γ.s_of_d_eq_zero hv] at href
  rw [href]
  refine Set.iUnion₂_congr fun μ hμ ↦ ?_
  rw [Γ.mem_rowSlice] at hμ
  rw [S.one_act, S.phi_one, ← hμ.2.1, Γ.r_comp_self]

/-- The summands $Z(\mu, 1, \mu)$ ($\mu \in v\Lambda^n$) in (CK4) are pairwise disjoint. -/
theorem pairwiseDisjoint_basicSet_vertex_rowSlice {v : Λ} (hv : Γ.d v = 0) (n : Fin k → ℕ) :
    (Γ.rowSlice v n : Set Λ).PairwiseDisjoint (fun μ ↦ S.basicSet μ 1 μ) := by
  have hpd := S.pairwiseDisjoint_basicSet_rowSlice v v 1 n
  rw [Γ.s_of_d_eq_zero hv] at hpd
  intro μ₁ hμ₁ μ₂ hμ₂ hne
  have h1 : Disjoint (S.basicSet (Γ.comp v (S.act 1 μ₁)) (S.phi 1 μ₁) (Γ.comp v μ₁))
      (S.basicSet (Γ.comp v (S.act 1 μ₂)) (S.phi 1 μ₂) (Γ.comp v μ₂)) := hpd hμ₁ hμ₂ hne
  have hr₁ := (Γ.mem_rowSlice).mp (Finset.mem_coe.mp hμ₁)
  have hr₂ := (Γ.mem_rowSlice).mp (Finset.mem_coe.mp hμ₂)
  have h1a : Γ.comp v μ₁ = μ₁ := by rw [← hr₁.2.1, Γ.r_comp_self]
  have h1b : Γ.comp v μ₂ = μ₂ := by rw [← hr₂.2.1, Γ.r_comp_self]
  rw [S.one_act, S.one_act, S.phi_one, S.phi_one, h1a, h1b] at h1
  exact h1

/-- Generator identity (EP3): $Z(v, g, g^{-1} \cdot v)^{-1} = Z(g^{-1} \cdot v, g^{-1}, v)$. -/
theorem inv_image_basicSet_u (v : Λ) (g : G) :
    EPGroupoid.inv '' S.basicSet v g (S.act g⁻¹ v) = S.basicSet (S.act g⁻¹ v) g⁻¹ v :=
  S.inv_image_basicSet v g (S.act g⁻¹ v)

/-- Generator product identity (EP4): for $v \in \Lambda^0$, $g \in G$, $\mu \in \Lambda$,
$$Z(v, g, g^{-1} \cdot v) Z(\mu, 1, s(\mu)) =
\delta_{v, g \cdot r(\mu)}\, Z(g \cdot \mu, 1, s(g \cdot \mu))\,
Z(g \cdot s(\mu), \varphi(g, \mu), \varphi(g, \mu)^{-1} \cdot (g \cdot s(\mu))).$$ -/
theorem basicSet_u_mul_path {v : Λ} (hv : Γ.d v = 0) (g : G) (μ : Λ) :
    S.bisectionMul (S.basicSet v g (S.act g⁻¹ v)) (S.basicSet μ 1 (Γ.s μ)) =
      if v = S.act g (Γ.r μ) then
        S.bisectionMul
          (S.basicSet (S.act g μ) 1 (Γ.s (S.act g μ)))
          (S.basicSet (S.act g (Γ.s μ)) (S.phi g μ)
            (S.act (S.phi g μ)⁻¹ (S.act g (Γ.s μ))))
      else ∅ := by
  have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act, hv]
  have h1 : Γ.s v = S.act g (Γ.s (S.act g⁻¹ v)) := by
    rw [Γ.s_of_d_eq_zero hv, Γ.s_of_d_eq_zero hgv, S.act_act_inv]
  rw [S.basicSet_mul_basicSet h1 (by rw [Γ.s_s, S.one_act]), minExtFinset_vertex_left hgv μ]
  have hcond : (S.act g⁻¹ v = Γ.r μ) ↔ (v = S.act g (Γ.r μ)) :=
    ⟨fun h ↦ by rw [← h, S.act_act_inv], fun h ↦ by rw [h, S.act_inv_act]⟩
  split_ifs with hvr' hvr hvr
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    have hcomp_l : Γ.comp v (S.act g μ) = S.act g μ := by rw [hvr, ← S.r_act, Γ.r_comp_self]
    have hcomp_r : Γ.comp (Γ.s μ) (S.act 1⁻¹ (Γ.s μ)) = Γ.s μ := by
      rw [inv_one, S.one_act, comp_s_s]
    rw [hcomp_l, hcomp_r, S.phi_vertex 1⁻¹ (Γ.d_s μ), inv_one, inv_one, mul_one]
    have hphi_inv : S.act (S.phi g μ)⁻¹ (S.act g (Γ.s μ)) = Γ.s μ := by
      rw [← S.phi_act_s g μ, S.act_inv_act]
    rw [hphi_inv]
    have h2 : Γ.s (S.act g (Γ.s μ)) = S.act (S.phi g μ) (Γ.s (Γ.s μ)) := by
      rw [Γ.s_of_d_eq_zero (by rw [S.d_act]; exact Γ.d_s μ), Γ.s_s, S.phi_act_s]
    rw [S.basicSet_mul_basicSet (by rw [Γ.s_s, S.one_act]) h2, S.s_act,
      minExtFinset_of_d_eq rfl]
    simp only [↓reduceIte, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    rw [S.one_act, ← S.s_act g μ, Γ.s_s, Γ.comp_s_self, S.phi_one, one_mul,
      S.phi_vertex (S.phi g μ)⁻¹ (Γ.d_s (S.act g μ)), inv_inv, S.s_act,
      ← S.phi_act_s g μ, S.act_inv_act, comp_s_s]
  · exact absurd (hcond.mp hvr') hvr
  · exact absurd (hcond.mpr hvr) hvr'
  · simp

/-- Generator product identity (EP5): for $v, w \in \Lambda^0$ and $g, h \in G$,
$$Z(v, g, g^{-1} \cdot v) Z(w, h, h^{-1} \cdot w) =
\delta_{v, g \cdot w}\, Z(v, gh, (gh)^{-1} \cdot v).$$ -/
theorem basicSet_u_mul_u {v w : Λ} (hv : Γ.d v = 0) (hw : Γ.d w = 0) (g h : G) :
    S.bisectionMul (S.basicSet v g (S.act g⁻¹ v)) (S.basicSet w h (S.act h⁻¹ w)) =
      if v = S.act g w then S.basicSet v (g * h) (S.act (g * h)⁻¹ v) else ∅ := by
  have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act, hv]
  have hhw : Γ.d (S.act h⁻¹ w) = 0 := by rw [S.d_act, hw]
  have h1 : Γ.s v = S.act g (Γ.s (S.act g⁻¹ v)) := by
    rw [Γ.s_of_d_eq_zero hv, Γ.s_of_d_eq_zero hgv, S.act_act_inv]
  have h2 : Γ.s w = S.act h (Γ.s (S.act h⁻¹ w)) := by
    rw [Γ.s_of_d_eq_zero hw, Γ.s_of_d_eq_zero hhw, S.act_act_inv]
  rw [S.basicSet_mul_basicSet h1 h2, minExtFinset_of_d_eq (hgv.trans hw.symm)]
  have hcond : (S.act g⁻¹ v = w) ↔ (v = S.act g w) :=
    ⟨fun heq ↦ by rw [← heq, S.act_act_inv], fun heq ↦ by rw [heq, S.act_inv_act]⟩
  split_ifs with hvw' hvw hvw
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    have hcomp_l : Γ.comp v (S.act g w) = v := by
      have hss := Γ.comp_s_self v
      rw [Γ.s_of_d_eq_zero hv] at hss
      rwa [← hvw]
    have hcomp_r : Γ.comp (S.act h⁻¹ w) (S.act h⁻¹ w) = S.act h⁻¹ w := by
      have hss := Γ.comp_s_self (S.act h⁻¹ w)
      rwa [Γ.s_of_d_eq_zero hhw] at hss
    rw [Γ.s_of_d_eq_zero hgv, hvw', hcomp_l,
      S.phi_vertex g hw, S.phi_vertex h⁻¹ hw, inv_inv, mul_inv_rev,
      S.mul_act, hvw', hcomp_r]
  · exact absurd (hcond.mp hvw') hvw
  · exact absurd (hcond.mpr hvw) hvw'
  · simp

end SelfSimilarKGraph

/-! ## Topology on the infinite-path space $\Lambda^\infty$ -/

namespace KGraph

variable {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ)

/-- Cylinder set $Z(\mu) := \{x \in \Lambda^\infty : x(0, d(\mu)) = \mu\}$ in $\Lambda^\infty$. -/
def cylinder (μ : Λ) : Set Γ.InfinitePath :=
  { x | x.seg 0 (Γ.d μ) = μ }

@[simp]
theorem mem_cylinder_iff {μ : Λ} {x : Γ.InfinitePath} :
    x ∈ Γ.cylinder μ ↔ x.seg 0 (Γ.d μ) = μ := by rfl

theorem mem_cylinder_vertex_iff {v : Λ} (hv : Γ.d v = 0) {x : Γ.InfinitePath} :
    x ∈ Γ.cylinder v ↔ x.r = v := by
  rw [mem_cylinder_iff, hv]
  have h0 : x.seg 0 0 = x.r := by rw [← Γ.r_of_d_eq_zero (x.d_seg_self 0), x.r_seg_zero]
  rw [h0]

theorem cylinder_vertex_eq {v : Λ} (hv : Γ.d v = 0) :
    Γ.cylinder v = { x : Γ.InfinitePath | x.r = v } := by
  ext x; exact Γ.mem_cylinder_vertex_iff hv

/-- Basis family $\{Z(\mu) : \mu \in \Lambda\}$ of cylinder sets on $\Lambda^\infty$. -/
def cylinderFamily : Set (Set Γ.InfinitePath) :=
  { U | ∃ μ : Λ, U = Γ.cylinder μ }

/-- Cylinder topology on $\Lambda^\infty$. -/
instance instTopologicalSpaceInfinitePath : TopologicalSpace Γ.InfinitePath :=
  TopologicalSpace.generateFrom Γ.cylinderFamily

/-- The cylinder sets $\{Z(\mu) : \mu \in \Lambda\}$ form a topological basis for
$\Lambda^\infty$. -/
theorem isTopologicalBasis_cylinder :
    TopologicalSpace.IsTopologicalBasis Γ.cylinderFamily where
  exists_subset_inter := by
    rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ x ⟨hμ, hν⟩
    let m : Fin k → ℕ := Γ.d μ ⊔ Γ.d ν
    refine ⟨Γ.cylinder (x.seg 0 m), ⟨x.seg 0 m, rfl⟩, ?_, ?_⟩
    · rw [mem_cylinder_iff, x.d_seg_zero]
    · intro y hy
      rw [mem_cylinder_iff, x.d_seg_zero] at hy
      refine ⟨?_, ?_⟩
      · rw [mem_cylinder_iff, ← y.prefixOf_seg_zero (le_sup_left (a := Γ.d μ) (b := Γ.d ν)),
          hy, x.prefixOf_seg_zero le_sup_left]
        exact hμ
      · rw [mem_cylinder_iff, ← y.prefixOf_seg_zero (le_sup_right (a := Γ.d μ) (b := Γ.d ν)),
          hy, x.prefixOf_seg_zero le_sup_right]
        exact hν
  sUnion_eq := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    refine ⟨Γ.cylinder x.r, ⟨x.r, rfl⟩, ?_⟩
    rw [Γ.mem_cylinder_vertex_iff x.d_r]
  eq_generateFrom := rfl

theorem isOpen_cylinder (μ : Λ) : IsOpen (Γ.cylinder μ) :=
  Γ.isTopologicalBasis_cylinder.isOpen ⟨μ, rfl⟩

/-- $\Lambda^\infty$ with the cylinder topology is Hausdorff (`T2Space`). -/
instance instT2SpaceInfinitePath : T2Space Γ.InfinitePath where
  t2 x y hne := by
    have hex : ∃ n : Fin k → ℕ, x.seg 0 n ≠ y.seg 0 n := by
      by_contra hall
      push Not at hall
      exact hne (InfinitePath.ext hall)
    rcases hex with ⟨n, hn⟩
    refine ⟨Γ.cylinder (x.seg 0 n), Γ.cylinder (y.seg 0 n),
      Γ.isOpen_cylinder _, Γ.isOpen_cylinder _,
      by rw [mem_cylinder_iff, x.d_seg_zero],
      by rw [mem_cylinder_iff, y.d_seg_zero], ?_⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [mem_cylinder_iff, x.d_seg_zero] at hzx
    rw [mem_cylinder_iff, y.d_seg_zero] at hzy
    exact hn (hzx.symm.trans hzy)

/-- Every cylinder $Z(\mu) \subseteq \Lambda^\infty$ is compact, via Tychonoff's theorem
(`isCompact_univ_pi`) on $\prod_{n \in \mathbb{N}^k} r(\mu)\Lambda^n$. -/
theorem isCompact_cylinder (μ : Λ) : IsCompact (Γ.cylinder μ) := by
  let : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  let v : Λ := Γ.r μ
  let F (n : Fin k → ℕ) := { η : Λ // η ∈ Γ.rowSlice v n }
  let R : Set (∀ n : Fin k → ℕ, F n) :=
    { p | (p (Γ.d μ)).1 = μ ∧ ∀ m n : Fin k → ℕ, m ≤ n → Γ.prefixOf (p n).1 m = (p m).1 }
  have hR_closed : IsClosed R := by
    have h1 : IsClosed { p : ∀ n, F n | (p (Γ.d μ)).1 = μ } :=
      isClosed_eq (continuous_subtype_val.comp (continuous_apply (Γ.d μ))) continuous_const
    have h2 : IsClosed { p : ∀ n, F n |
        ∀ m n : Fin k → ℕ, m ≤ n → Γ.prefixOf (p n).1 m = (p m).1 } := by
      have heq : { p : ∀ n, F n | ∀ m n, m ≤ n → Γ.prefixOf (p n).1 m = (p m).1 } =
          ⋂ (m : Fin k → ℕ) (n : Fin k → ℕ) (_ : m ≤ n),
            { p : ∀ n, F n | Γ.prefixOf (p n).1 m = (p m).1 } := by
        ext p; simp
      rw [heq]
      refine isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq
        ((continuous_of_discreteTopology (f := fun x : Λ ↦ Γ.prefixOf x m)).comp
          (continuous_subtype_val.comp (continuous_apply n)))
        (continuous_subtype_val.comp (continuous_apply m))
    exact h1.inter h2
  have hP_compact : IsCompact (Set.univ : Set (∀ n, F n)) := by
    have huniv : (Set.univ : Set (∀ n, F n)) = Set.univ.pi (fun n ↦ (Set.univ : Set (F n))) := by
      ext p; simp
    rw [huniv]
    exact isCompact_univ_pi fun n ↦ isCompact_univ
  have hR_compact : IsCompact R := hP_compact.of_isClosed_subset hR_closed (Set.subset_univ R)
  have : CompactSpace R := isCompact_iff_compactSpace.mp hR_compact
  let toPath (p : R) : Γ.InfinitePath :=
    { seg := fun m n ↦ if m ≤ n then Γ.segmentOf (p.1 n).1 m n else v
      d_seg := fun {m n} hmn ↦ by
        simp only [hmn, ↓reduceIte]
        have hd := ((Γ.mem_rowSlice).mp (p.1 n).2).2.2
        exact Γ.d_segmentOf hmn (by rw [hd])
      s_seg_eq_r_seg := fun {m n l} hmn hnl ↦ by
        simp only [hmn, hnl, ↓reduceIte]
        have hdn : n ≤ Γ.d (p.1 n).1 := by rw [((Γ.mem_rowSlice).mp (p.1 n).2).2.2]
        have hdl : l ≤ Γ.d (p.1 l).1 := by rw [((Γ.mem_rowSlice).mp (p.1 l).2).2.2]
        rw [Γ.s_segmentOf hmn hdn, Γ.r_segmentOf hnl hdl, p.2.2 n l hnl, p.2.2 n n le_rfl]
      comp_seg := fun {m n l} hmn hnl ↦ by
        have hml : m ≤ l := le_trans hmn hnl
        simp only [hmn, hnl, hml, ↓reduceIte]
        have hdl : l ≤ Γ.d (p.1 l).1 := by rw [((Γ.mem_rowSlice).mp (p.1 l).2).2.2]
        have hseg : Γ.segmentOf (p.1 n).1 m n = Γ.segmentOf (p.1 l).1 m n := by
          rw [Γ.segmentOf_def, Γ.segmentOf_def, p.2.2 n l hnl, p.2.2 n n le_rfl]
        rw [hseg]
        exact Γ.comp_segmentOf hmn hnl hdl
      seg_of_not_le := fun {m n} hmn ↦ by
        simp only [hmn, ↓reduceIte, le_rfl]
        rw [Γ.segmentOf_def, Γ.suffixOf_zero, Γ.prefixOf_zero,
          ((Γ.mem_rowSlice).mp (p.1 0).2).2.1] }
  have htoPath_seg : ∀ (p : R) (n : Fin k → ℕ), (toPath p).seg 0 n = (p.1 n).1 := by
    intro p n
    have h0n : (0 : Fin k → ℕ) ≤ n := fun i ↦ Nat.zero_le (n i)
    dsimp [toPath]
    simp only [h0n, ↓reduceIte, Γ.segmentOf_def, Γ.suffixOf_zero]
    have hd := ((Γ.mem_rowSlice).mp (p.1 n).2).2.2
    have hself := Γ.prefixOf_self (p.1 n).1
    rwa [hd] at hself
  have hcont : Continuous toPath := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨η, rfl⟩
    have hpre : toPath ⁻¹' Γ.cylinder η = { p : R | (p.1 (Γ.d η)).1 = η } := by
      ext p; simp [mem_cylinder_iff, htoPath_seg]
    rw [hpre]
    have hcont_eval : Continuous (fun p : R ↦ (p.1 (Γ.d η)).1) :=
      continuous_subtype_val.comp ((continuous_apply (Γ.d η)).comp continuous_subtype_val)
    exact isOpen_discrete ({η} : Set Λ) |>.preimage hcont_eval
  have hrange : Set.range toPath = Γ.cylinder μ := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      rw [mem_cylinder_iff, htoPath_seg]
      exact p.2.1
    · intro hx
      rw [mem_cylinder_iff] at hx
      have hxr : x.r = v := by rw [← x.r_seg_zero (Γ.d μ), hx]
      let q : ∀ n, F n := fun n ↦
        ⟨x.seg 0 n, (Γ.mem_rowSlice).mpr ⟨Γ.d_r μ, by rw [x.r_seg_zero, hxr], x.d_seg_zero n⟩⟩
      have hq : q ∈ R := ⟨hx, fun m n hmn ↦ x.prefixOf_seg_zero hmn⟩
      refine ⟨⟨q, hq⟩, ?_⟩
      ext n
      exact htoPath_seg ⟨q, hq⟩ n
  rw [← hrange]
  exact isCompact_range hcont

theorem isClosed_cylinder (μ : Λ) : IsClosed (Γ.cylinder μ) :=
  (Γ.isCompact_cylinder μ).isClosed

end KGraph

/-! ## Topology on the groupoid $\mathcal{G}_{G, \Lambda}$ (`main.tex:469-473`) -/

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}
variable (S : SelfSimilarKGraph G Γ)

/-- The basis family $\mathcal{B}_{G, \Lambda} = \{Z(\mu, g, \nu) : s(\mu) = g \cdot s(\nu)\}$
(`main.tex:472`). -/
def basicSetFamily : Set (Set (EPGroupoid S)) :=
  { B | ∃ (μ ν : Λ) (g : G), Γ.s μ = S.act g (Γ.s ν) ∧ B = S.basicSet μ g ν }

/-- Topology on $\mathcal{G}_{G, \Lambda}$ generated by $\mathcal{B}_{G, \Lambda}$
(`main.tex:472-473`). -/
instance instTopologicalSpaceEPGroupoid : TopologicalSpace (EPGroupoid S) :=
  TopologicalSpace.generateFrom S.basicSetFamily

/-- Every basic set $Z(\mu, g, \nu)$ is open in $\mathcal{G}_{G, \Lambda}$. -/
theorem isOpen_basicSet (μ : Λ) (g : G) (ν : Λ) : IsOpen (S.basicSet μ g ν) := by
  by_cases hμ : Γ.s μ = S.act g (Γ.s ν)
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨μ, ν, g, hμ, rfl⟩
  · rw [S.basicSet_eq_empty_of_ne hμ]; exact isOpen_empty

/-- Image of $Z(\mu, g, \nu)$ under the source map is the cylinder $Z(\nu)$ when
$s(\mu) = g \cdot s(\nu)$. -/
theorem s_image_basicSet {μ ν : Λ} {g : G} (hμ : Γ.s μ = S.act g (Γ.s ν)) :
    EPGroupoid.s '' S.basicSet μ g ν = Γ.cylinder ν := by
  ext y
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact S.s_seg_of_mem_basicSet hα
  · intro hy
    rw [Γ.mem_cylinder_iff] at hy
    have hsh : Γ.s ν = (y.shift (Γ.d ν)).r := by rw [y.r_shift, hy]
    refine ⟨EPGroupoid.ofParams S μ ν g (y.shift (Γ.d ν)) hμ hsh,
      S.ofParams_mem_basicSet μ ν g _ hμ hsh, ?_⟩
    rw [EPGroupoid.s_ofParams]
    exact (KGraph.InfinitePath.prepend_congr_path hy.symm _ _).trans (y.prepend_seg_zero_shift _)

/-- Image of $Z(\mu, g, \nu)$ under the range map is the cylinder $Z(\mu)$ when
$s(\mu) = g \cdot s(\nu)$. -/
theorem r_image_basicSet {μ ν : Λ} {g : G} (hμ : Γ.s μ = S.act g (Γ.s ν)) :
    EPGroupoid.r '' S.basicSet μ g ν = Γ.cylinder μ := by
  have hν : Γ.s ν = S.act g⁻¹ (Γ.s μ) := by rw [hμ, S.act_inv_act]
  have h1 : EPGroupoid.r '' S.basicSet μ g ν =
      EPGroupoid.s '' (EPGroupoid.inv '' S.basicSet μ g ν) := by
    rw [Set.image_image]
    congr 1
    funext α
    simp
  rw [h1, S.inv_image_basicSet, S.s_image_basicSet hν]

end SelfSimilarKGraph

namespace EPGroupoid

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

/-- Continuity of the source map $s : \mathcal{G}_{G, \Lambda} \to \Lambda^\infty$. -/
theorem continuous_s : Continuous (EPGroupoid.s (S := S)) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨η, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  intro α hα
  rcases α.exists_params with ⟨μ, ν, g, x, hμ, hx, hval⟩
  let m : Fin k → ℕ := (Γ.d ν ⊔ Γ.d η) - Γ.d ν
  let lam : Λ := x.seg 0 m
  have hlam : lam ∈ Γ.rowSlice (Γ.s ν) m :=
    (Γ.mem_rowSlice).mpr ⟨Γ.d_s ν, by rw [x.r_seg_zero, hx], x.d_seg_zero m⟩
  have hνl : Γ.s ν = Γ.r lam := by rw [hx, x.r_seg_zero]
  have hs₁ : Γ.s μ = Γ.r (S.act g lam) := by rw [S.r_act, ← hνl, hμ]
  refine ⟨S.basicSet (Γ.comp μ (S.act g lam)) (S.phi g lam) (Γ.comp ν lam), ?_,
    S.isOpen_basicSet _ _ _, ?_⟩
  · intro β hβ
    have hβs := S.s_seg_of_mem_basicSet hβ
    have hd_comp : Γ.d (Γ.comp ν lam) = Γ.d ν ⊔ Γ.d η := by
      rw [Γ.d_comp hνl, x.d_seg_zero]
      ext i; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d ν) (b := Γ.d η) i)
    have hαs : α.s.seg 0 (Γ.d ν ⊔ Γ.d η) = Γ.comp ν lam := by
      have hm_eq : Γ.d ν + m = Γ.d ν ⊔ Γ.d η := by
        ext i; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d ν) (b := Γ.d η) i)
      rw [EPGroupoid.s_def, hval, SelfSimilarKGraph.epTriple_snd_snd, ← hm_eq,
        x.prepend_seg_zero_add]
    rw [Set.mem_preimage, Γ.mem_cylinder_iff]
    rw [← β.s.prefixOf_seg_zero (le_sup_right (a := Γ.d ν) (b := Γ.d η)),
      ← hd_comp, hβs, ← hαs, α.s.prefixOf_seg_zero le_sup_right]
    exact hα
  · refine S.mem_basicSet_iff.mpr ⟨by rw [Γ.s_comp hs₁, Γ.s_comp hνl, S.s_act, S.phi_act_s],
      x.shift m, by rw [Γ.s_comp hνl, x.r_shift], ?_⟩
    have hxeq : S.epTriple μ ν g x hμ hx =
        S.epTriple μ ν g ((x.shift m).prepend lam (x.r_shift m).symm) hμ
          (by rw [KGraph.InfinitePath.r_prepend, hνl]) := by
      congr 1; exact (x.prepend_seg_zero_shift m).symm
    exact hval.trans (hxeq.trans (S.epTriple_prepend μ ν lam g (x.shift m) hμ hνl
      (x.r_shift m).symm))

/-- Continuity of groupoid inversion $\alpha \mapsto \alpha^{-1}$ on $\mathcal{G}_{G, \Lambda}$. -/
theorem continuous_inv : Continuous (EPGroupoid.inv (S := S)) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨μ, ν, g, _, rfl⟩
  have hpre : EPGroupoid.inv ⁻¹' S.basicSet μ g ν = S.basicSet ν g⁻¹ μ := by
    ext α; exact S.inv_mem_basicSet_iff
  rw [hpre]
  exact S.isOpen_basicSet ν g⁻¹ μ

/-- Continuity of the range map $r : \mathcal{G}_{G, \Lambda} \to \Lambda^\infty$. -/
theorem continuous_r : Continuous (EPGroupoid.r (S := S)) := by
  have h : (EPGroupoid.r (S := S)) = EPGroupoid.s ∘ EPGroupoid.inv := by
    funext α; simp
  rw [h]
  exact continuous_s.comp continuous_inv

/-- The unit space $\mathcal{G}_{G, \Lambda}^{(0)}$ is open in $\mathcal{G}_{G, \Lambda}$. -/
theorem isOpen_unitSpace : IsOpen (unitSpace S) := by
  have heq : unitSpace S = ⋃ v ∈ Γ.vertices, S.basicSet v 1 v := by
    ext α
    constructor
    · intro hα
      rcases mem_unitSpace_iff_exists.mp hα with ⟨x, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨x.r, (Γ.mem_vertices).mpr x.d_r, S.unit_mem_basicSet x⟩
    · intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨v, _, hα⟩
      exact S.basicSet_self_subset_unitSpace v hα
  rw [heq]
  exact isOpen_biUnion fun v _ ↦ S.isOpen_basicSet v 1 v

/-- Continuity of the $\mathbb{Z}^k$-degree cocycle $c : \mathcal{G}_{G, \Lambda} \to \mathbb{Z}^k$
with the discrete topology on $\mathbb{Z}^k$ (`main.tex:506`). -/
theorem continuous_degCocycle [TopologicalSpace (Fin k → ℤ)] [DiscreteTopology (Fin k → ℤ)] :
    Continuous (EPGroupoid.degCocycle (S := S)) := by
  rw [continuous_discrete_rng]
  intro z
  rw [isOpen_iff_forall_mem_open]
  intro α hα
  rcases α.exists_params with ⟨μ, ν, g, x, hμ, hx, hval⟩
  have hαB : α ∈ S.basicSet μ g ν := S.mem_basicSet_iff.mpr ⟨hμ, x, hx, hval⟩
  refine ⟨S.basicSet μ g ν, ?_, S.isOpen_basicSet μ g ν, hαB⟩
  intro β hβ
  rw [Set.mem_preimage, Set.mem_singleton_iff, S.degCocycle_of_mem_basicSet hβ,
    ← S.degCocycle_of_mem_basicSet hαB]
  exact hα

end EPGroupoid

namespace SelfSimilarKGraph.IsPseudoFree

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

/-- Under pseudo-freeness, $\mathcal{B}_{G, \Lambda}$ is a topological basis for
$\mathcal{G}_{G, \Lambda}$ (`[li19, Proposition 3.11]`, `main.tex:472-473`). -/
theorem isTopologicalBasis_basicSetFamily (hpf : S.IsPseudoFree) :
    TopologicalSpace.IsTopologicalBasis S.basicSetFamily where
  exists_subset_inter := by
    rintro _ ⟨μ₁, ν₁, g₁, _, rfl⟩ _ ⟨μ₂, ν₂, g₂, _, rfl⟩ α hα
    obtain ⟨I, hI_valid, _, hI_eq⟩ := hpf.basicSet_inter_basicSet μ₁ g₁ ν₁ μ₂ g₂ ν₂
    rw [hI_eq] at hα
    rcases Set.mem_iUnion₂.mp hα with ⟨t, ht, hαt⟩
    refine ⟨S.basicSet t.1 t.2.1 t.2.2, ⟨t.1, t.2.2, t.2.1, hI_valid t ht, rfl⟩, hαt, ?_⟩
    rw [hI_eq]
    exact Set.subset_biUnion_of_mem (u := fun t : Λ × G × Λ ↦ S.basicSet t.1 t.2.1 t.2.2) ht
  sUnion_eq := by
    ext α
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    rcases α.exists_params with ⟨μ, ν, g, x, hμ, hx, hval⟩
    exact ⟨S.basicSet μ g ν, ⟨μ, ν, g, hμ, rfl⟩, S.mem_basicSet_iff.mpr ⟨hμ, x, hx, hval⟩⟩
  eq_generateFrom := rfl

/-- Under pseudo-freeness, every basic set $Z(\mu, g, \nu)$ is compact (`main.tex:473`). -/
theorem isCompact_basicSet (hpf : S.IsPseudoFree) (μ : Λ) (g : G) (ν : Λ) :
    IsCompact (S.basicSet μ g ν) := by
  by_cases hμ : Γ.s μ = S.act g (Γ.s ν)
  · have : CompactSpace (Γ.cylinder (Γ.s ν)) :=
      isCompact_iff_compactSpace.mp (Γ.isCompact_cylinder (Γ.s ν))
    let Φ : Γ.cylinder (Γ.s ν) → EPGroupoid S := fun x ↦
      EPGroupoid.ofParams S μ ν g x.1 hμ ((Γ.mem_cylinder_vertex_iff (Γ.d_s ν)).mp x.2).symm
    have hcont : Continuous Φ := by
      rw [continuous_generateFrom_iff]
      rintro _ ⟨μ', ν', g', _, rfl⟩
      obtain ⟨I, _, _, hI_eq⟩ := hpf.basicSet_inter_basicSet μ g ν μ' g' ν'
      have hpre : Φ ⁻¹' S.basicSet μ' g' ν' =
          Φ ⁻¹' (S.basicSet μ g ν ∩ S.basicSet μ' g' ν') := by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨S.ofParams_mem_basicSet μ ν g x.1 hμ _, h⟩, fun h ↦ h.2⟩
      rw [hpre, hI_eq, Set.preimage_iUnion₂]
      refine isOpen_biUnion fun t _ ↦ ?_
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      rcases S.mem_basicSet_iff.mp hx with ⟨ht_valid, z, hz, hval⟩
      let m : Fin k → ℕ := (Γ.d ν ⊔ Γ.d t.2.2) - Γ.d ν
      let lam : Λ := x.1.seg 0 m
      refine ⟨Subtype.val ⁻¹' Γ.cylinder lam, ?_,
        (Γ.isOpen_cylinder lam).preimage continuous_subtype_val,
        by rw [Set.mem_preimage, Γ.mem_cylinder_iff, x.1.d_seg_zero]⟩
      intro y hy
      rw [Set.mem_preimage, Γ.mem_cylinder_iff, x.1.d_seg_zero] at hy
      have hΦx_in : Φ x ∈ S.basicSet μ g ν ∩ S.basicSet t.1 t.2.1 t.2.2 :=
        ⟨S.ofParams_mem_basicSet μ ν g x.1 hμ _, hx⟩
      have hdeg : degToInt (Γ.d μ) - degToInt (Γ.d ν) =
          degToInt (Γ.d t.1) - degToInt (Γ.d t.2.2) := by
        rw [← S.degCocycle_of_mem_basicSet hΦx_in.1, S.degCocycle_of_mem_basicSet hΦx_in.2]
      have hx_r : Γ.s ν = x.1.r := ((Γ.mem_cylinder_vertex_iff (Γ.d_s ν)).mp x.2).symm
      have hy_r : Γ.s ν = y.1.r := ((Γ.mem_cylinder_vertex_iff (Γ.d_s ν)).mp y.2).symm
      have hνl : Γ.s ν = Γ.r lam := by rw [hx_r, x.1.r_seg_zero]
      have hlam_row : lam ∈ Γ.rowSlice (Γ.s ν) m :=
        (Γ.mem_rowSlice).mpr ⟨Γ.d_s ν, hνl.symm, x.1.d_seg_zero m⟩
      have href_t := S.basicSet_eq_biUnion_rowSlice ht_valid ((Γ.d ν ⊔ Γ.d t.2.2) - Γ.d t.2.2)
      have hΦx_t := hΦx_in.2
      rw [href_t] at hΦx_t
      rcases Set.mem_iUnion₂.mp hΦx_t with ⟨lam₂, hlam₂, hmem₂⟩
      have hΦx_ref : Φ x ∈ S.basicSet (Γ.comp μ (S.act g lam)) (S.phi g lam) (Γ.comp ν lam) := by
        have hs₁ : Γ.s μ = Γ.r (S.act g lam) := by rw [S.r_act, ← hνl, hμ]
        refine S.mem_basicSet_iff.mpr ⟨by rw [Γ.s_comp hs₁, Γ.s_comp hνl, S.s_act, S.phi_act_s],
          x.1.shift m, by rw [Γ.s_comp hνl, x.1.r_shift], ?_⟩
        rw [EPGroupoid.val_ofParams]
        have hxeq : S.epTriple μ ν g x.1 hμ hx_r =
            S.epTriple μ ν g ((x.1.shift m).prepend lam (x.1.r_shift m).symm) hμ
              (by rw [KGraph.InfinitePath.r_prepend, hνl]) := by
          congr 1; exact (x.1.prepend_seg_zero_shift m).symm
        exact hxeq.trans (S.epTriple_prepend μ ν lam g (x.1.shift m) hμ hνl (x.1.r_shift m).symm)
      have hΦy_ref : Φ y ∈ S.basicSet (Γ.comp μ (S.act g lam)) (S.phi g lam) (Γ.comp ν lam) := by
        have hs₁ : Γ.s μ = Γ.r (S.act g lam) := by rw [S.r_act, ← hνl, hμ]
        have hy_sh : Γ.s lam = (y.1.shift m).r := by rw [y.1.r_shift, hy]
        refine S.mem_basicSet_iff.mpr ⟨by rw [Γ.s_comp hs₁, Γ.s_comp hνl, S.s_act, S.phi_act_s],
          y.1.shift m, by rw [Γ.s_comp hνl, hy_sh], ?_⟩
        rw [EPGroupoid.val_ofParams]
        have hyeq : y.1 = (y.1.shift m).prepend lam hy_sh :=
          ((KGraph.InfinitePath.prepend_congr_path hy.symm _ _).trans
            (y.1.prepend_seg_zero_shift m)).symm
        have hyeq' : S.epTriple μ ν g y.1 hμ hy_r =
            S.epTriple μ ν g ((y.1.shift m).prepend lam hy_sh) hμ
              (by rw [KGraph.InfinitePath.r_prepend, hνl]) := by congr 1
        exact hyeq'.trans (S.epTriple_prepend μ ν lam g (y.1.shift m) hμ hνl hy_sh)
      have hr₁ := (Γ.mem_rowSlice).mp hlam_row
      have hr₂ := (Γ.mem_rowSlice).mp hlam₂
      have hdν₁ : Γ.d (Γ.comp ν lam) = Γ.d ν ⊔ Γ.d t.2.2 := by
        rw [Γ.d_comp hνl, x.1.d_seg_zero]
        ext i; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d ν) (b := Γ.d t.2.2) i)
      have hdν₂ : Γ.d (Γ.comp t.2.2 lam₂) = Γ.d ν ⊔ Γ.d t.2.2 := by
        rw [Γ.d_comp hr₂.2.1.symm, hr₂.2.2]
        ext i; exact Nat.add_sub_of_le (le_sup_right (a := Γ.d ν) (b := Γ.d t.2.2) i)
      have hs₁ : Γ.s μ = Γ.r (S.act g lam) := by rw [S.r_act, ← hνl, hμ]
      have hs₂ : Γ.s t.1 = Γ.r (S.act t.2.1 lam₂) := by rw [S.r_act, hr₂.2.1, ht_valid]
      have hdμ_eq : Γ.d (Γ.comp μ (S.act g lam)) = Γ.d (Γ.comp t.1 (S.act t.2.1 lam₂)) := by
        apply degToInt_eq_iff.mp
        rw [Γ.d_comp hs₁, Γ.d_comp hs₂, S.d_act, S.d_act, hr₁.2.2, hr₂.2.2,
          degToInt_add, degToInt_add,
          degToInt_sub_of_le (le_sup_left (a := Γ.d ν) (b := Γ.d t.2.2)),
          degToInt_sub_of_le (le_sup_right (a := Γ.d ν) (b := Γ.d t.2.2))]
        calc
          degToInt (Γ.d μ) + (degToInt (Γ.d ν ⊔ Γ.d t.2.2) - degToInt (Γ.d ν))
              = (degToInt (Γ.d μ) - degToInt (Γ.d ν)) + degToInt (Γ.d ν ⊔ Γ.d t.2.2) := by abel
          _ = (degToInt (Γ.d t.1) - degToInt (Γ.d t.2.2)) +
                degToInt (Γ.d ν ⊔ Γ.d t.2.2) := by rw [hdeg]
          _ = degToInt (Γ.d t.1) +
                (degToInt (Γ.d ν ⊔ Γ.d t.2.2) - degToInt (Γ.d t.2.2)) := by abel
      have heq := hpf.eq_params_of_mem_basicSet_inter hdμ_eq (hdν₁.trans hdν₂.symm) hΦx_ref hmem₂
      rw [Set.mem_preimage, href_t]
      refine Set.mem_iUnion₂.mpr ⟨lam₂, hlam₂, ?_⟩
      rwa [← heq.1, ← heq.2.1, ← heq.2.2]
    have hrange : Set.range Φ = S.basicSet μ g ν := by
      ext α
      constructor
      · rintro ⟨x, rfl⟩
        exact S.ofParams_mem_basicSet μ ν g x.1 hμ _
      · intro hα
        rcases S.mem_basicSet_iff.mp hα with ⟨_, x, hx, hval⟩
        refine ⟨⟨x, (Γ.mem_cylinder_vertex_iff (Γ.d_s ν)).mpr hx.symm⟩, ?_⟩
        exact EPGroupoid.ext (by rw [EPGroupoid.val_ofParams]; exact hval.symm)
    rw [← hrange]
    exact isCompact_range hcont
  · rw [S.basicSet_eq_empty_of_ne hμ]
    exact isCompact_empty

/-- Under pseudo-freeness, the source map $s : \mathcal{G}_{G, \Lambda} \to \Lambda^\infty$
is an open map. -/
theorem isOpenMap_s (hpf : S.IsPseudoFree) : IsOpenMap (EPGroupoid.s (S := S)) := by
  intro U hU
  rw [(hpf.isTopologicalBasis_basicSetFamily).isOpen_iff] at hU
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨α, hαU, rfl⟩
  rcases hU α hαU with ⟨_, ⟨μ, ν, g, hμ, rfl⟩, hαB, hBU⟩
  refine ⟨Γ.cylinder ν, ?_, Γ.isOpen_cylinder ν, S.s_seg_of_mem_basicSet hαB⟩
  rw [← S.s_image_basicSet hμ]
  exact Set.image_mono hBU

/-- Under pseudo-freeness, the range map $r : \mathcal{G}_{G, \Lambda} \to \Lambda^\infty$
is an open map. -/
theorem isOpenMap_r (hpf : S.IsPseudoFree) : IsOpenMap (EPGroupoid.r (S := S)) := by
  intro U hU
  have h1 : EPGroupoid.r '' U = EPGroupoid.s '' (EPGroupoid.inv '' U) := by
    rw [Set.image_image]
    congr 1
    funext α
    simp
  rw [h1]
  have hinv_open : IsOpen (EPGroupoid.inv '' U) := by
    have heq : EPGroupoid.inv '' U = EPGroupoid.inv ⁻¹' U := by
      ext α; constructor
      · rintro ⟨β, hβ, rfl⟩; simpa using hβ
      · intro hα; exact ⟨α.inv, hα, EPGroupoid.inv_inv α⟩
    rw [heq]
    exact hU.preimage EPGroupoid.continuous_inv
  exact hpf.isOpenMap_s _ hinv_open

/-- Under pseudo-freeness, $\mathcal{G}_{G, \Lambda}$ is Hausdorff (`T2Space`)
(`[li19, Proposition 3.11]`, `main.tex:473`). -/
theorem t2Space_epGroupoid (hpf : S.IsPseudoFree) : T2Space (EPGroupoid S) := by
  refine ⟨fun α β hne ↦ ?_⟩
  by_cases hs : α.s ≠ β.s
  · obtain ⟨U, V, hUo, hVo, hαU, hβV, hdisj⟩ := t2_separation hs
    exact ⟨EPGroupoid.s ⁻¹' U, EPGroupoid.s ⁻¹' V,
      hUo.preimage EPGroupoid.continuous_s, hVo.preimage EPGroupoid.continuous_s,
      hαU, hβV, hdisj.preimage _⟩
  · push Not at hs
    by_cases hr : α.r ≠ β.r
    · obtain ⟨U, V, hUo, hVo, hαU, hβV, hdisj⟩ := t2_separation hr
      exact ⟨EPGroupoid.r ⁻¹' U, EPGroupoid.r ⁻¹' V,
        hUo.preimage EPGroupoid.continuous_r, hVo.preimage EPGroupoid.continuous_r,
        hαU, hβV, hdisj.preimage _⟩
    · push Not at hr
      rcases α.exists_params with ⟨μ₁, ν₁, g₁, x₁, hμ₁, hx₁, hval₁⟩
      rcases β.exists_params with ⟨μ₂, ν₂, g₂, x₂, hμ₂, hx₂, hval₂⟩
      have hα_in : α ∈ S.basicSet μ₁ g₁ ν₁ := S.mem_basicSet_iff.mpr ⟨hμ₁, x₁, hx₁, hval₁⟩
      have hβ_in : β ∈ S.basicSet μ₂ g₂ ν₂ := S.mem_basicSet_iff.mpr ⟨hμ₂, x₂, hx₂, hval₂⟩
      by_cases hdeg : degToInt (Γ.d μ₁) - degToInt (Γ.d ν₁) ≠
          degToInt (Γ.d μ₂) - degToInt (Γ.d ν₂)
      · refine ⟨S.basicSet μ₁ g₁ ν₁, S.basicSet μ₂ g₂ ν₂,
          S.isOpen_basicSet _ _ _, S.isOpen_basicSet _ _ _, hα_in, hβ_in, ?_⟩
        rw [Set.disjoint_left]
        intro γ hγ₁ hγ₂
        exact hdeg ((S.degCocycle_of_mem_basicSet hγ₁).symm.trans
          (S.degCocycle_of_mem_basicSet hγ₂))
      · push Not at hdeg
        let m : Fin k → ℕ := Γ.d ν₁ ⊔ Γ.d ν₂
        let m₁ : Fin k → ℕ := m - Γ.d ν₁
        let m₂ : Fin k → ℕ := m - Γ.d ν₂
        have hα_ref : α ∈ S.basicSet μ₁ g₁ ν₁ := hα_in
        have hβ_ref : β ∈ S.basicSet μ₂ g₂ ν₂ := hβ_in
        rw [S.basicSet_eq_biUnion_rowSlice hμ₁ m₁] at hα_ref
        rw [S.basicSet_eq_biUnion_rowSlice hμ₂ m₂] at hβ_ref
        rcases Set.mem_iUnion₂.mp hα_ref with ⟨lam₁, hlam₁, hα₁⟩
        rcases Set.mem_iUnion₂.mp hβ_ref with ⟨lam₂, hlam₂, hβ₂⟩
        have hr₁ := (Γ.mem_rowSlice).mp hlam₁
        have hr₂ := (Γ.mem_rowSlice).mp hlam₂
        have hdν₁ : Γ.d (Γ.comp ν₁ lam₁) = m := by
          rw [Γ.d_comp hr₁.2.1.symm, hr₁.2.2]
          ext i; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d ν₁) (b := Γ.d ν₂) i)
        have hdν₂ : Γ.d (Γ.comp ν₂ lam₂) = m := by
          rw [Γ.d_comp hr₂.2.1.symm, hr₂.2.2]
          ext i; exact Nat.add_sub_of_le (le_sup_right (a := Γ.d ν₁) (b := Γ.d ν₂) i)
        have hν_eq : Γ.comp ν₁ lam₁ = Γ.comp ν₂ lam₂ := by
          have h1 := S.s_seg_of_mem_basicSet hα₁
          have h2 := S.s_seg_of_mem_basicSet hβ₂
          rw [hdν₁] at h1; rw [hdν₂] at h2; rw [hs] at h1
          exact h1.symm.trans h2
        have hs₁ : Γ.s μ₁ = Γ.r (S.act g₁ lam₁) := by rw [S.r_act, hr₁.2.1, hμ₁]
        have hs₂ : Γ.s μ₂ = Γ.r (S.act g₂ lam₂) := by rw [S.r_act, hr₂.2.1, hμ₂]
        have hdμ_eq : Γ.d (Γ.comp μ₁ (S.act g₁ lam₁)) = Γ.d (Γ.comp μ₂ (S.act g₂ lam₂)) := by
          apply degToInt_eq_iff.mp
          rw [Γ.d_comp hs₁, Γ.d_comp hs₂, S.d_act, S.d_act, hr₁.2.2, hr₂.2.2,
            degToInt_add, degToInt_add,
            degToInt_sub_of_le (le_sup_left (a := Γ.d ν₁) (b := Γ.d ν₂)),
            degToInt_sub_of_le (le_sup_right (a := Γ.d ν₁) (b := Γ.d ν₂))]
          calc
            degToInt (Γ.d μ₁) + (degToInt m - degToInt (Γ.d ν₁))
                = (degToInt (Γ.d μ₁) - degToInt (Γ.d ν₁)) + degToInt m := by abel
            _ = (degToInt (Γ.d μ₂) - degToInt (Γ.d ν₂)) + degToInt m := by rw [hdeg]
            _ = degToInt (Γ.d μ₂) + (degToInt m - degToInt (Γ.d ν₂)) := by abel
        have hμ_eq : Γ.comp μ₁ (S.act g₁ lam₁) = Γ.comp μ₂ (S.act g₂ lam₂) := by
          have h1 := S.r_seg_of_mem_basicSet hα₁
          have h2 := S.r_seg_of_mem_basicSet hβ₂
          rw [hdμ_eq, hr] at h1
          exact h1.symm.trans h2
        have hg_ne : S.phi g₁ lam₁ ≠ S.phi g₂ lam₂ := by
          intro hgeq
          rw [← hμ_eq, ← hgeq, ← hν_eq] at hβ₂
          exact hne (S.injOn_s_basicSet _ _ _ hα₁ hβ₂ hs)
        refine ⟨S.basicSet (Γ.comp μ₁ (S.act g₁ lam₁)) (S.phi g₁ lam₁) (Γ.comp ν₁ lam₁),
          S.basicSet (Γ.comp μ₁ (S.act g₁ lam₁)) (S.phi g₂ lam₂) (Γ.comp ν₁ lam₁),
          S.isOpen_basicSet _ _ _, S.isOpen_basicSet _ _ _, hα₁, ?_,
          hpf.basicSet_disjoint_of_ne _ _ hg_ne⟩
        rwa [hμ_eq, hν_eq]

/-- Under pseudo-freeness, the unit space $\mathcal{G}_{G, \Lambda}^{(0)}$ is closed (hence
clopen) in $\mathcal{G}_{G, \Lambda}$. -/
theorem isClosed_unitSpace (hpf : S.IsPseudoFree) : IsClosed (EPGroupoid.unitSpace S) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro α hα
  rcases α.exists_params with ⟨μ, ν, g, x, hμ, hx, hval⟩
  have hαB : α ∈ S.basicSet μ g ν := S.mem_basicSet_iff.mpr ⟨hμ, x, hx, hval⟩
  have hne : ¬ (μ = ν ∧ g = 1) := by
    rintro ⟨rfl, rfl⟩
    exact hα (S.basicSet_self_subset_unitSpace μ hαB)
  refine ⟨S.basicSet μ g ν, ?_, S.isOpen_basicSet μ g ν, hαB⟩
  exact Set.disjoint_left.mp (hpf.basicSet_disjoint_unitSpace_of_ne hne)

end SelfSimilarKGraph.IsPseudoFree

/-! ## Compact open bisections and finite disjoint union decomposition (`main.tex:433, 473`) -/

/-- A compact open bisection of $\mathcal{G}_{G, \Lambda}$ (`main.tex:433, 477`):
a compact open subset $B \subseteq \mathcal{G}_{G, \Lambda}$ on which both $r$ and $s$ are
injective (hence homeomorphisms onto open subsets $r(B), s(B) \subseteq \Lambda^\infty$ when
$(G, \Lambda)$ is pseudo-free). -/
structure IsCompactOpenBisection {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ]
    [DecidableEq Λ] {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)
    (B : Set (EPGroupoid S)) : Prop where
  /-- $B$ is compact in $\mathcal{G}_{G, \Lambda}$. -/
  isCompact : IsCompact B
  /-- $B$ is open in $\mathcal{G}_{G, \Lambda}$. -/
  isOpen : IsOpen B
  /-- The range map $r$ is injective on $B$. -/
  injOn_r : Set.InjOn EPGroupoid.r B
  /-- The source map $s$ is injective on $B$. -/
  injOn_s : Set.InjOn EPGroupoid.s B

namespace IsCompactOpenBisection

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

theorem empty : IsCompactOpenBisection S ∅ where
  isCompact := isCompact_empty
  isOpen := isOpen_empty
  injOn_r := Set.injOn_empty _
  injOn_s := Set.injOn_empty _

/-- Every basic set $Z(\mu, g, \nu)$ is a compact open bisection under pseudo-freeness
(`[li19, Proposition 3.11]`, `main.tex:473`). -/
theorem basicSet (hpf : S.IsPseudoFree) (μ : Λ) (g : G) (ν : Λ) :
    IsCompactOpenBisection S (S.basicSet μ g ν) where
  isCompact := hpf.isCompact_basicSet μ g ν
  isOpen := S.isOpen_basicSet μ g ν
  injOn_r := S.injOn_r_basicSet μ g ν
  injOn_s := S.injOn_s_basicSet μ g ν

/-- The restriction of $s$ to a compact open bisection $B$ is a homeomorphism onto the open
subset $s(B) \subseteq \Lambda^\infty$. -/
noncomputable def homeomorphSource {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) : B ≃ₜ (EPGroupoid.s '' B) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let f : B → (EPGroupoid.s '' B) := fun x ↦ ⟨x.1.s, x.1, x.2, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h ↦ Subtype.ext (hB.injOn_s x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, α, hα, rfl⟩
    exact ⟨⟨α, hα⟩, rfl⟩
  have hcont : Continuous f :=
    (EPGroupoid.continuous_s.comp continuous_subtype_val).subtype_mk _
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)

/-- The restriction of $r$ to a compact open bisection $B$ is a homeomorphism onto the open
subset $r(B) \subseteq \Lambda^\infty$. -/
noncomputable def homeomorphRange {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) : B ≃ₜ (EPGroupoid.r '' B) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let f : B → (EPGroupoid.r '' B) := fun x ↦ ⟨x.1.r, x.1, x.2, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h ↦ Subtype.ext (hB.injOn_r x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, α, hα, rfl⟩
    exact ⟨⟨α, hα⟩, rfl⟩
  have hcont : Continuous f :=
    (EPGroupoid.continuous_r.comp continuous_subtype_val).subtype_mk _
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)

theorem isOpen_s_image (hpf : S.IsPseudoFree) {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) : IsOpen (EPGroupoid.s '' B) :=
  hpf.isOpenMap_s B hB.isOpen

theorem isOpen_r_image (hpf : S.IsPseudoFree) {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) : IsOpen (EPGroupoid.r '' B) :=
  hpf.isOpenMap_r B hB.isOpen

/-- Basic-set homeomorphism $Z(\mu, g, \nu) \simeq_t Z(\nu)$ via the source map. -/
noncomputable def basicSetHomeomorphCylinderS (hpf : S.IsPseudoFree) {μ ν : Λ} {g : G}
    (hμ : Γ.s μ = S.act g (Γ.s ν)) : S.basicSet μ g ν ≃ₜ Γ.cylinder ν :=
  (basicSet hpf μ g ν).homeomorphSource.trans (Homeomorph.setCongr (S.s_image_basicSet hμ))

/-- Basic-set homeomorphism $Z(\mu, g, \nu) \simeq_t Z(\mu)$ via the range map. -/
noncomputable def basicSetHomeomorphCylinderR (hpf : S.IsPseudoFree) {μ ν : Λ} {g : G}
    (hμ : Γ.s μ = S.act g (Γ.s ν)) : S.basicSet μ g ν ≃ₜ Γ.cylinder μ :=
  (basicSet hpf μ g ν).homeomorphRange.trans (Homeomorph.setCongr (S.r_image_basicSet hμ))

/-- Compact open bisections are closed under groupoid inversion. -/
theorem inv {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B) :
    IsCompactOpenBisection S (EPGroupoid.inv '' B) where
  isCompact := hB.isCompact.image EPGroupoid.continuous_inv
  isOpen := by
    have heq : EPGroupoid.inv '' B = EPGroupoid.inv ⁻¹' B := by
      ext α; constructor
      · rintro ⟨β, hβ, rfl⟩; simpa using hβ
      · intro hα; exact ⟨α.inv, hα, EPGroupoid.inv_inv α⟩
    rw [heq]
    exact hB.isOpen.preimage EPGroupoid.continuous_inv
  injOn_r := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hr
    exact congrArg EPGroupoid.inv (hB.injOn_s hα hβ (by simpa using hr))
  injOn_s := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hs
    exact congrArg EPGroupoid.inv (hB.injOn_r hα hβ (by simpa using hs))

/-- Compact open bisections are closed under intersection. -/
theorem inter (hpf : S.IsPseudoFree) {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (hC : IsCompactOpenBisection S C) :
    IsCompactOpenBisection S (B ∩ C) := by
  have : T2Space (EPGroupoid S) := hpf.t2Space_epGroupoid
  exact
    { isCompact := hB.isCompact.inter hC.isCompact
      isOpen := hB.isOpen.inter hC.isOpen
      injOn_r := hB.injOn_r.mono Set.inter_subset_left
      injOn_s := hB.injOn_s.mono Set.inter_subset_left }

/-- Compact open bisections are closed under set difference. -/
theorem sdiff (hpf : S.IsPseudoFree) {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (hC : IsCompactOpenBisection S C) :
    IsCompactOpenBisection S (B \ C) := by
  have : T2Space (EPGroupoid S) := hpf.t2Space_epGroupoid
  exact
    { isCompact := hB.isCompact.diff hC.isOpen
      isOpen := hB.isOpen.sdiff hC.isCompact.isClosed
      injOn_r := hB.injOn_r.mono Set.sdiff_subset
      injOn_s := hB.injOn_s.mono Set.sdiff_subset }

end IsCompactOpenBisection

namespace SelfSimilarKGraph.IsPseudoFree

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

private theorem basicSet_sdiff_finset_biUnion (hpf : S.IsPseudoFree)
    (a : Λ × G × Λ) (K : Finset (Λ × G × Λ)) :
    ∃ I : Finset (Λ × G × Λ),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
      (I : Set (Λ × G × Λ)).PairwiseDisjoint (fun t ↦ S.basicSet t.1 t.2.1 t.2.2) ∧
      S.basicSet a.1 a.2.1 a.2.2 \ (⋃ t ∈ K, S.basicSet t.1 t.2.1 t.2.2) =
        ⋃ t ∈ I, S.basicSet t.1 t.2.1 t.2.2 := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    by_cases ha : Γ.s a.1 = S.act a.2.1 (Γ.s a.2.2)
    · exact ⟨{a}, by simp [ha], by simp, by simp⟩
    · exact ⟨∅, by simp, by simp, by simp [S.basicSet_eq_empty_of_ne ha]⟩
  | @insert b K hb ih =>
    rcases ih with ⟨L, hL_valid, hL_disj, hL_eq⟩
    have hstep : ∀ u : Λ × G × Λ,
        ∃ J : Finset (Λ × G × Λ),
          (∀ t ∈ J, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
          (J : Set (Λ × G × Λ)).PairwiseDisjoint (fun t ↦ S.basicSet t.1 t.2.1 t.2.2) ∧
          S.basicSet u.1 u.2.1 u.2.2 \ S.basicSet b.1 b.2.1 b.2.2 =
            ⋃ t ∈ J, S.basicSet t.1 t.2.1 t.2.2 := fun u ↦
      hpf.basicSet_sdiff_basicSet u.1 u.2.1 u.2.2 b.1 b.2.1 b.2.2
    choose F hF_valid hF_disj hF_eq using hstep
    refine ⟨L.biUnion F, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨u, _, htu⟩
      exact hF_valid u t htu
    · intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁) with ⟨u₁, hu₁, ht₁u⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂) with ⟨u₂, hu₂, ht₂u⟩
      by_cases hu : u₁ = u₂
      · subst hu
        exact hF_disj u₁ (Finset.mem_coe.mpr ht₁u) (Finset.mem_coe.mpr ht₂u) hne
      · have hdisj_u : Disjoint (S.basicSet u₁.1 u₁.2.1 u₁.2.2)
            (S.basicSet u₂.1 u₂.2.1 u₂.2.2) :=
          hL_disj (Finset.mem_coe.mpr hu₁) (Finset.mem_coe.mpr hu₂) hu
        have hsub₁ : S.basicSet t₁.1 t₁.2.1 t₁.2.2 ⊆ S.basicSet u₁.1 u₁.2.1 u₁.2.2 := by
          intro α hα
          have hmem : α ∈ S.basicSet u₁.1 u₁.2.1 u₁.2.2 \ S.basicSet b.1 b.2.1 b.2.2 := by
            rw [hF_eq u₁]; exact Set.mem_iUnion₂.mpr ⟨t₁, ht₁u, hα⟩
          exact hmem.1
        have hsub₂ : S.basicSet t₂.1 t₂.2.1 t₂.2.2 ⊆ S.basicSet u₂.1 u₂.2.1 u₂.2.2 := by
          intro α hα
          have hmem : α ∈ S.basicSet u₂.1 u₂.2.1 u₂.2.2 \ S.basicSet b.1 b.2.1 b.2.2 := by
            rw [hF_eq u₂]; exact Set.mem_iUnion₂.mpr ⟨t₂, ht₂u, hα⟩
          exact hmem.1
        exact hdisj_u.mono hsub₁ hsub₂
    · have h1 : S.basicSet a.1 a.2.1 a.2.2 \
            (⋃ t ∈ insert b K, S.basicSet t.1 t.2.1 t.2.2) =
          (S.basicSet a.1 a.2.1 a.2.2 \ (⋃ t ∈ K, S.basicSet t.1 t.2.1 t.2.2)) \
            S.basicSet b.1 b.2.1 b.2.2 := by
        ext α
        simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_insert]
        constructor
        · rintro ⟨hαa, hnot⟩
          exact ⟨⟨hαa, fun ⟨t, ht, hαt⟩ ↦ hnot ⟨t, Or.inr ht, hαt⟩⟩,
            fun hαb ↦ hnot ⟨b, Or.inl rfl, hαb⟩⟩
        · rintro ⟨⟨hαa, hnotK⟩, hnotb⟩
          refine ⟨hαa, ?_⟩
          rintro ⟨t, rfl | ht, hαt⟩
          · exact hnotb hαt
          · exact hnotK ⟨t, ht, hαt⟩
      rw [h1, hL_eq]
      ext α
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨u, hu, hαu⟩, hαb⟩
        have hmem : α ∈ S.basicSet u.1 u.2.1 u.2.2 \ S.basicSet b.1 b.2.1 b.2.2 := ⟨hαu, hαb⟩
        rw [hF_eq u] at hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨t, htu, hαt⟩
        exact ⟨t, ⟨u, hu, htu⟩, hαt⟩
      · rintro ⟨t, ⟨u, hu, htu⟩, hαt⟩
        have hmem : α ∈ S.basicSet u.1 u.2.1 u.2.2 \ S.basicSet b.1 b.2.1 b.2.2 := by
          rw [hF_eq u]; exact Set.mem_iUnion₂.mpr ⟨t, htu, hαt⟩
        exact ⟨⟨u, hu, hmem.1⟩, hmem.2⟩

/-- Every compact open subset of $\mathcal{G}_{G, \Lambda}$ (under pseudo-freeness) is a finite
pairwise-disjoint union of nonempty basic sets $Z(\mu, g, \nu)$. -/
theorem exists_finset_disjoint_basicSet_of_isCompact_isOpen (hpf : S.IsPseudoFree)
    {U : Set (EPGroupoid S)} (hKc : IsCompact U) (hUo : IsOpen U) :
    ∃ I : Finset (Λ × G × Λ),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
      (I : Set (Λ × G × Λ)).PairwiseDisjoint (fun t ↦ S.basicSet t.1 t.2.1 t.2.2) ∧
      U = ⋃ t ∈ I, S.basicSet t.1 t.2.1 t.2.2 := by
  classical
  have hcover : ∀ α ∈ U, ∃ t : Λ × G × Λ,
      Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2) ∧
      α ∈ S.basicSet t.1 t.2.1 t.2.2 ∧
      S.basicSet t.1 t.2.1 t.2.2 ⊆ U := by
    intro α hα
    rw [(hpf.isTopologicalBasis_basicSetFamily).isOpen_iff] at hUo
    rcases hUo α hα with ⟨_, ⟨μ, ν, g, hμ, rfl⟩, hαB, hBU⟩
    exact ⟨(μ, g, ν), hμ, hαB, hBU⟩
  choose f hf_valid hf_mem hf_sub using hcover
  have hU_sub : U ⊆ ⋃ α : U, S.basicSet (f α.1 α.2).1 (f α.1 α.2).2.1 (f α.1 α.2).2.2 :=
    fun α hα ↦ Set.mem_iUnion.mpr ⟨⟨α, hα⟩, hf_mem α hα⟩
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover
    (fun α : U ↦ S.basicSet (f α.1 α.2).1 (f α.1 α.2).2.1 (f α.1 α.2).2.2)
    (fun α ↦ S.isOpen_basicSet _ _ _) hU_sub
  let J : Finset (Λ × G × Λ) := s.image (fun α ↦ f α.1 α.2)
  have hU_eq_J : U = ⋃ t ∈ J, S.basicSet t.1 t.2.1 t.2.2 := by
    apply Set.Subset.antisymm
    · intro α hα
      rcases Set.mem_iUnion₂.mp (hs hα) with ⟨β, hβ, hαβ⟩
      exact Set.mem_iUnion₂.mpr ⟨f β.1 β.2, Finset.mem_image.mpr ⟨β, hβ, rfl⟩, hαβ⟩
    · intro α hα
      rcases Set.mem_iUnion₂.mp hα with ⟨t, ht, hαt⟩
      rcases Finset.mem_image.mp ht with ⟨β, _, rfl⟩
      exact hf_sub β.1 β.2 hαt
  rw [hU_eq_J]
  induction J using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a K ha ih =>
    rcases ih with ⟨I, hI_valid, hI_disj, hI_eq⟩
    obtain ⟨L, hL_valid, hL_disj, hL_eq⟩ := hpf.basicSet_sdiff_finset_biUnion a I
    refine ⟨L ∪ I, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with htL | htI
      · exact hL_valid t htL
      · exact hI_valid t htI
    · intro t₁ ht₁ t₂ ht₂ hne
      have hdisj_LI : ∀ u ∈ L, ∀ v ∈ I,
          Disjoint (S.basicSet u.1 u.2.1 u.2.2) (S.basicSet v.1 v.2.1 v.2.2) := by
        intro u hu v hv
        rw [Set.disjoint_left]
        intro α hαu hαv
        have hmem : α ∈ S.basicSet a.1 a.2.1 a.2.2 \ (⋃ w ∈ I, S.basicSet w.1 w.2.1 w.2.2) := by
          rw [hL_eq]; exact Set.mem_iUnion₂.mpr ⟨u, hu, hαu⟩
        exact hmem.2 (Set.mem_iUnion₂.mpr ⟨v, hv, hαv⟩)
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ht₁) with h₁ | h₁ <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp ht₂) with h₂ | h₂
      · exact hL_disj (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne
      · exact hdisj_LI t₁ h₁ t₂ h₂
      · exact (hdisj_LI t₂ h₂ t₁ h₁).symm
      · exact hI_disj (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne
    · ext α
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨t, ht | htK, hαt⟩
        · rw [ht] at hαt
          by_cases hαI : α ∈ ⋃ w ∈ I, S.basicSet w.1 w.2.1 w.2.2
          · rcases Set.mem_iUnion₂.mp hαI with ⟨w, hw, hαw⟩
            exact ⟨w, Or.inr hw, hαw⟩
          · have hmem : α ∈ S.basicSet a.1 a.2.1 a.2.2 \
                (⋃ w ∈ I, S.basicSet w.1 w.2.1 w.2.2) := ⟨hαt, hαI⟩
            rw [hL_eq] at hmem
            rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu, hαu⟩
            exact ⟨u, Or.inl hu, hαu⟩
        · have hmem : α ∈ ⋃ w ∈ I, S.basicSet w.1 w.2.1 w.2.2 := by
            rw [← hI_eq]; exact Set.mem_iUnion₂.mpr ⟨t, htK, hαt⟩
          rcases Set.mem_iUnion₂.mp hmem with ⟨w, hw, hαw⟩
          exact ⟨w, Or.inr hw, hαw⟩
      · rintro ⟨t, htL | htI, hαt⟩
        · have hmem : α ∈ S.basicSet a.1 a.2.1 a.2.2 \
              (⋃ w ∈ I, S.basicSet w.1 w.2.1 w.2.2) := by
            rw [hL_eq]; exact Set.mem_iUnion₂.mpr ⟨t, htL, hαt⟩
          exact ⟨a, Or.inl rfl, hmem.1⟩
        · have hmem : α ∈ ⋃ w ∈ K, S.basicSet w.1 w.2.1 w.2.2 := by
            rw [hI_eq]; exact Set.mem_iUnion₂.mpr ⟨t, htI, hαt⟩
          rcases Set.mem_iUnion₂.mp hmem with ⟨w, hw, hαw⟩
          exact ⟨w, Or.inr hw, hαw⟩

end SelfSimilarKGraph.IsPseudoFree

namespace IsCompactOpenBisection

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

/-- Every compact open bisection is a finite pairwise-disjoint union of nonempty basic sets. -/
theorem exists_finset_disjoint_basicSet (hpf : S.IsPseudoFree) {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) :
    ∃ I : Finset (Λ × G × Λ),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
      (I : Set (Λ × G × Λ)).PairwiseDisjoint (fun t ↦ S.basicSet t.1 t.2.1 t.2.2) ∧
      B = ⋃ t ∈ I, S.basicSet t.1 t.2.1 t.2.2 :=
  hpf.exists_finset_disjoint_basicSet_of_isCompact_isOpen hB.isCompact hB.isOpen

/-- Compact open bisections are closed under setwise bisection multiplication. -/
theorem mul (hpf : S.IsPseudoFree) {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (hC : IsCompactOpenBisection S C) :
    IsCompactOpenBisection S (S.bisectionMul B C) := by
  obtain ⟨I, hI_valid, _, hI_eq⟩ := hB.exists_finset_disjoint_basicSet hpf
  obtain ⟨J, hJ_valid, _, hJ_eq⟩ := hC.exists_finset_disjoint_basicSet hpf
  have hmul_eq : S.bisectionMul B C =
      ⋃ t ∈ I, ⋃ u ∈ J, ⋃ p ∈ Γ.minExtFinset t.2.2 u.1,
        S.basicSet (Γ.comp t.1 (S.act t.2.1 p.1))
          (S.phi t.2.1 p.1 * (S.phi u.2.1⁻¹ p.2)⁻¹)
          (Γ.comp u.2.2 (S.act u.2.1⁻¹ p.2)) := by
    rw [hI_eq, S.bisectionMul_biUnion_left]
    refine Set.iUnion₂_congr fun t ht ↦ ?_
    rw [hJ_eq, S.bisectionMul_biUnion_right]
    refine Set.iUnion₂_congr fun u hu ↦ ?_
    exact S.basicSet_mul_basicSet (hI_valid t ht) (hJ_valid u hu)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul_eq]
    refine I.finite_toSet.isCompact_biUnion fun t _ ↦
      J.finite_toSet.isCompact_biUnion fun u _ ↦
        (Γ.minExtFinset t.2.2 u.1).finite_toSet.isCompact_biUnion fun p _ ↦
          hpf.isCompact_basicSet _ _ _
  · rw [hmul_eq]
    exact isOpen_biUnion fun t _ ↦ isOpen_biUnion fun u _ ↦
      isOpen_biUnion fun p _ ↦ S.isOpen_basicSet _ _ _
  · rintro _ ⟨α₁, hα₁, β₁, hβ₁, h₁, rfl⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h₂, rfl⟩ hr
    have hα : α₁ = α₂ := hB.injOn_r hα₁ hα₂ (by simpa using hr)
    subst hα
    have hβ : β₁ = β₂ := hC.injOn_r hβ₁ hβ₂ (h₁.symm.trans h₂)
    subst hβ
    rfl
  · rintro _ ⟨α₁, hα₁, β₁, hβ₁, h₁, rfl⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h₂, rfl⟩ hs
    have hβ : β₁ = β₂ := hC.injOn_s hβ₁ hβ₂ (by simpa using hs)
    subst hβ
    have hα : α₁ = α₂ := hB.injOn_s hα₁ hα₂ (h₁.trans h₂.symm)
    subst hα
    rfl

end IsCompactOpenBisection

end

end Papers.arxiv_2202_06906
