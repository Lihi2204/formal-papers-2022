module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.SemiDiscreteSpaces

/-!
# Semi-Discrete Boundary Traces, Zero-Boundary Hilbert Space, and Affine Balls

This module builds on `Papers.«arxiv-2206.11675».SemiDiscreteSpaces` to define the boundary trace
space `SemiDiscreteBoundaryTrace`, the trace map `semiDiscreteTrace`, its affine right-inverse lift
`semiDiscreteBoundaryLift`, the complete zero-boundary real Hilbert space `SemiDiscreteH10`, and
the open and closed affine constraint balls `semiDiscreteBall` and `semiDiscreteClosedBall`.

## Main declarations

* `SemiDiscreteBoundaryTrace`, `semiDiscreteTrace`,
  `semiDiscreteBoundaryLift`, `semiDiscreteTrace_semiDiscreteBoundaryLift`:
  boundary data on `∂Ω^h`, trace operator, and linear right-inverse lift.
* `SemiDiscreteH10`, `SemiDiscreteH10.toH1`,
  `SemiDiscreteH10.instInnerProductSpace`,
  `SemiDiscreteH10.instCompleteSpace`,
  `SemiDiscreteH10.semiDiscreteH1Norm_toH1`,
  `SemiDiscreteH10.exists_unique_toH1_eq_of_trace_eq_zero`:
  complete real Hilbert space `H_{N,0}^{1,h}(Ω^h)` of zero-boundary functions and exact norm and
  kernel identification inside `H_N^{1,h}(Ω^h)`.
* `semiDiscreteBall`, `semiDiscreteClosedBall`,
  `exists_tendsto_semiDiscreteBall_of_mem_semiDiscreteClosedBall`:
  the affine balls `B(R, P^h)` and `\overline{B(R, P^h)}` in `(4.1)`.

## Source correspondence

* Section 3.4, equations `(3.400)`–`(3.41)` and Remark 3.3: `SemiDiscreteH10`.
* Section 4, equation `(4.1)`: `SemiDiscreteBoundaryTrace`, `semiDiscreteTrace`,
  `semiDiscreteBoundaryLift`, `semiDiscreteBall`, `semiDiscreteClosedBall`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2206_11675

open TauCeti

/-! ### 1. Boundary Data and Trace / Lift Operators -/

/-- Boundary data on `∂Ω^h = ∂_1 Ω^h ∪ ∂_2 Ω^h ∪ ∂_3 Ω^h`: bottom (`y = a`) and top (`y = b`)
values on interior grid lines, together with full `W^{1,2}(a, b)` profiles on lateral boundary
grid lines `IsBoundaryGridIndex j`. -/
@[ext] structure SemiDiscreteBoundaryTrace (N n m : ℕ) (a b : ℝ) where
  /-- Bottom trace `Q(x_j, a)` on interior horizontal grid lines. -/
  bottom : InteriorGridIndex n m → Fin N → ℝ
  /-- Top trace `Q(x_j, b)` on interior horizontal grid lines. -/
  top : InteriorGridIndex n m → Fin N → ℝ
  /-- Lateral boundary profiles along grid lines with `IsBoundaryGridIndex j`. -/
  lateral : {j : FullGridIndex n m // IsBoundaryGridIndex j} → Fin N →
    W1p volume (rteIntervalOpen a b) 2

namespace SemiDiscreteBoundaryTrace

instance instZero {N n m : ℕ} {a b : ℝ} : Zero (SemiDiscreteBoundaryTrace N n m a b) :=
  ⟨⟨0, 0, 0⟩⟩
instance instAdd {N n m : ℕ} {a b : ℝ} : Add (SemiDiscreteBoundaryTrace N n m a b) :=
  ⟨fun P₁ P₂ ↦ ⟨P₁.bottom + P₂.bottom, P₁.top + P₂.top, P₁.lateral + P₂.lateral⟩⟩
instance instNeg {N n m : ℕ} {a b : ℝ} : Neg (SemiDiscreteBoundaryTrace N n m a b) :=
  ⟨fun P ↦ ⟨-P.bottom, -P.top, -P.lateral⟩⟩
instance instSub {N n m : ℕ} {a b : ℝ} : Sub (SemiDiscreteBoundaryTrace N n m a b) :=
  ⟨fun P₁ P₂ ↦ ⟨P₁.bottom - P₂.bottom, P₁.top - P₂.top, P₁.lateral - P₂.lateral⟩⟩
instance instSMulNat {N n m : ℕ} {a b : ℝ} : SMul ℕ (SemiDiscreteBoundaryTrace N n m a b) :=
  ⟨fun k P ↦ ⟨k • P.bottom, k • P.top, k • P.lateral⟩⟩
instance instSMulInt {N n m : ℕ} {a b : ℝ} : SMul ℤ (SemiDiscreteBoundaryTrace N n m a b) :=
  ⟨fun k P ↦ ⟨k • P.bottom, k • P.top, k • P.lateral⟩⟩
instance instSMulReal {N n m : ℕ} {a b : ℝ} : SMul ℝ (SemiDiscreteBoundaryTrace N n m a b) :=
  ⟨fun c P ↦ ⟨c • P.bottom, c • P.top, c • P.lateral⟩⟩

@[simp, grind =] theorem zero_bottom {N n m : ℕ} {a b : ℝ} :
    (0 : SemiDiscreteBoundaryTrace N n m a b).bottom = 0 := rfl
@[simp, grind =] theorem zero_top {N n m : ℕ} {a b : ℝ} :
    (0 : SemiDiscreteBoundaryTrace N n m a b).top = 0 := rfl
@[simp, grind =] theorem zero_lateral {N n m : ℕ} {a b : ℝ} :
    (0 : SemiDiscreteBoundaryTrace N n m a b).lateral = 0 := rfl
@[simp, grind =] theorem add_bottom {N n m : ℕ} {a b : ℝ}
    (P₁ P₂ : SemiDiscreteBoundaryTrace N n m a b) :
    (P₁ + P₂).bottom = P₁.bottom + P₂.bottom := rfl
@[simp, grind =] theorem add_top {N n m : ℕ} {a b : ℝ}
    (P₁ P₂ : SemiDiscreteBoundaryTrace N n m a b) :
    (P₁ + P₂).top = P₁.top + P₂.top := rfl
@[simp, grind =] theorem add_lateral {N n m : ℕ} {a b : ℝ}
    (P₁ P₂ : SemiDiscreteBoundaryTrace N n m a b) :
    (P₁ + P₂).lateral = P₁.lateral + P₂.lateral := rfl
@[simp, grind =] theorem neg_bottom {N n m : ℕ} {a b : ℝ}
    (P : SemiDiscreteBoundaryTrace N n m a b) : (-P).bottom = -P.bottom := rfl
@[simp, grind =] theorem neg_top {N n m : ℕ} {a b : ℝ}
    (P : SemiDiscreteBoundaryTrace N n m a b) : (-P).top = -P.top := rfl
@[simp, grind =] theorem neg_lateral {N n m : ℕ} {a b : ℝ}
    (P : SemiDiscreteBoundaryTrace N n m a b) : (-P).lateral = -P.lateral := rfl
@[simp, grind =] theorem sub_bottom {N n m : ℕ} {a b : ℝ}
    (P₁ P₂ : SemiDiscreteBoundaryTrace N n m a b) :
    (P₁ - P₂).bottom = P₁.bottom - P₂.bottom := rfl
@[simp, grind =] theorem sub_top {N n m : ℕ} {a b : ℝ}
    (P₁ P₂ : SemiDiscreteBoundaryTrace N n m a b) :
    (P₁ - P₂).top = P₁.top - P₂.top := rfl
@[simp, grind =] theorem sub_lateral {N n m : ℕ} {a b : ℝ}
    (P₁ P₂ : SemiDiscreteBoundaryTrace N n m a b) :
    (P₁ - P₂).lateral = P₁.lateral - P₂.lateral := rfl
@[simp, grind =] theorem smul_bottom {N n m : ℕ} {a b : ℝ}
    (c : ℝ) (P : SemiDiscreteBoundaryTrace N n m a b) :
    (c • P).bottom = c • P.bottom := rfl
@[simp, grind =] theorem smul_top {N n m : ℕ} {a b : ℝ}
    (c : ℝ) (P : SemiDiscreteBoundaryTrace N n m a b) :
    (c • P).top = c • P.top := rfl
@[simp, grind =] theorem smul_lateral {N n m : ℕ} {a b : ℝ}
    (c : ℝ) (P : SemiDiscreteBoundaryTrace N n m a b) :
    (c • P).lateral = c • P.lateral := rfl

instance instAddCommGroup {N n m : ℕ} {a b : ℝ} :
    AddCommGroup (SemiDiscreteBoundaryTrace N n m a b) where
  add_assoc P₁ P₂ P₃ := by ext <;> simp [add_assoc]
  zero_add P := by ext <;> simp
  add_zero P := by ext <;> simp
  nsmul n P := n • P
  nsmul_zero P := by
    apply SemiDiscreteBoundaryTrace.ext
    · exact zero_nsmul P.bottom
    · exact zero_nsmul P.top
    · exact zero_nsmul P.lateral
  nsmul_succ n P := by
    apply SemiDiscreteBoundaryTrace.ext
    · exact succ_nsmul P.bottom n
    · exact succ_nsmul P.top n
    · exact succ_nsmul P.lateral n
  sub_eq_add_neg P₁ P₂ := by apply SemiDiscreteBoundaryTrace.ext <;> simp [sub_eq_add_neg]
  zsmul n P := n • P
  zsmul_zero' P := by
    apply SemiDiscreteBoundaryTrace.ext
    · exact zero_zsmul P.bottom
    · exact zero_zsmul P.top
    · exact zero_zsmul P.lateral
  zsmul_succ' n P := by
    apply SemiDiscreteBoundaryTrace.ext
    · exact SubNegMonoid.zsmul_succ' n P.bottom
    · exact SubNegMonoid.zsmul_succ' n P.top
    · exact SubNegMonoid.zsmul_succ' n P.lateral
  zsmul_neg' n P := by
    apply SemiDiscreteBoundaryTrace.ext
    · exact SubNegMonoid.zsmul_neg' n P.bottom
    · exact SubNegMonoid.zsmul_neg' n P.top
    · exact SubNegMonoid.zsmul_neg' n P.lateral
  neg_add_cancel P := by apply SemiDiscreteBoundaryTrace.ext <;> simp
  add_comm P₁ P₂ := by apply SemiDiscreteBoundaryTrace.ext <;> simp [add_comm]

instance instModuleReal {N n m : ℕ} {a b : ℝ} :
    Module ℝ (SemiDiscreteBoundaryTrace N n m a b) where
  one_smul P := by apply SemiDiscreteBoundaryTrace.ext <;> simp
  mul_smul c₁ c₂ P := by apply SemiDiscreteBoundaryTrace.ext <;> simp [mul_smul]
  smul_zero c := by apply SemiDiscreteBoundaryTrace.ext <;> simp
  smul_add c P₁ P₂ := by apply SemiDiscreteBoundaryTrace.ext <;> simp [smul_add]
  add_smul c₁ c₂ P := by apply SemiDiscreteBoundaryTrace.ext <;> simp [add_smul]
  zero_smul P := by apply SemiDiscreteBoundaryTrace.ext <;> simp

end SemiDiscreteBoundaryTrace

/-- Boundary trace map `Q ↦ Q|_{∂Ω^h}` on `SemiDiscreteH1 N n m a b`. -/
def semiDiscreteTrace {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteBoundaryTrace N n m a b where
  toFun Q :=
    { bottom := fun j s ↦ (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).1
      top := fun j s ↦ (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).2
      lateral := fun j s ↦ Q j.1 s }
  map_add' Q₁ Q₂ := by
    apply SemiDiscreteBoundaryTrace.ext <;> funext j s
    · change (W1p.intervalTraceL hab (Q₁ (interiorToFullGrid hm j) s +
          Q₂ (interiorToFullGrid hm j) s)).1 =
        (W1p.intervalTraceL hab (Q₁ (interiorToFullGrid hm j) s)).1 +
        (W1p.intervalTraceL hab (Q₂ (interiorToFullGrid hm j) s)).1
      rw [map_add]; rfl
    · change (W1p.intervalTraceL hab (Q₁ (interiorToFullGrid hm j) s +
          Q₂ (interiorToFullGrid hm j) s)).2 =
        (W1p.intervalTraceL hab (Q₁ (interiorToFullGrid hm j) s)).2 +
        (W1p.intervalTraceL hab (Q₂ (interiorToFullGrid hm j) s)).2
      rw [map_add]; rfl
    · rfl
  map_smul' c Q := by
    apply SemiDiscreteBoundaryTrace.ext <;> funext j s
    · change (W1p.intervalTraceL hab (c • Q (interiorToFullGrid hm j) s)).1 =
        c * (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).1
      rw [map_smul]; rfl
    · change (W1p.intervalTraceL hab (c • Q (interiorToFullGrid hm j) s)).2 =
        c * (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).2
      rw [map_smul]; rfl
    · rfl

theorem semiDiscreteTrace_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteTrace hm hab Q =
      { bottom := fun j s ↦ (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).1
        top := fun j s ↦ (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).2
        lateral := fun j s ↦ Q j.1 s } := rfl

@[simp, grind =] theorem semiDiscreteTrace_bottom {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    (semiDiscreteTrace hm hab Q).bottom j s =
      (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).1 := rfl

@[simp, grind =] theorem semiDiscreteTrace_top {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    (semiDiscreteTrace hm hab Q).top j s =
      (W1p.intervalTraceL hab (Q (interiorToFullGrid hm j) s)).2 := rfl

@[simp, grind =] theorem semiDiscreteTrace_lateral {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (Q : SemiDiscreteH1 N n m a b)
    (j : {j : FullGridIndex n m // IsBoundaryGridIndex j}) (s : Fin N) :
    (semiDiscreteTrace hm hab Q).lateral j s = Q j.1 s := rfl

/-- Right-inverse affine boundary lift `SemiDiscreteBoundaryTrace N n m a b →ₗ[ℝ] SemiDiscreteH1`
using `TauCeti.W1p.intervalLiftL` on interior grid lines and direct copy on lateral boundary
lines. -/
def semiDiscreteBoundaryLift {N n m : ℕ} (hm : 2 ≤ m) (a b : ℝ) :
    SemiDiscreteBoundaryTrace N n m a b →ₗ[ℝ] SemiDiscreteH1 N n m a b where
  toFun P j s :=
    if hj : IsBoundaryGridIndex j then P.lateral ⟨j, hj⟩ s
    else
      let j₀ := ((not_isBoundaryGridIndex_iff hm j).mp hj).choose
      W1p.intervalLiftL a b (P.bottom j₀ s, P.top j₀ s)
  map_add' P₁ P₂ := by
    funext j s
    dsimp only [Pi.add_apply]
    by_cases hj : IsBoundaryGridIndex j
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]; rfl
    · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]
      have hp : ((P₁ + P₂).bottom ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s,
          (P₁ + P₂).top ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s) =
          (P₁.bottom ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s,
            P₁.top ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s) +
          (P₂.bottom ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s,
            P₂.top ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s) := rfl
      rw [hp, map_add]
  map_smul' c P := by
    funext j s
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    by_cases hj : IsBoundaryGridIndex j
    · rw [dite_eq_left hj, dite_eq_left hj]; rfl
    · rw [dite_eq_right hj, dite_eq_right hj]
      have hp : ((c • P).bottom ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s,
          (c • P).top ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s) =
          c • (P.bottom ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s,
            P.top ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s) := rfl
      rw [hp, map_smul]

theorem semiDiscreteBoundaryLift_def {N n m : ℕ} (hm : 2 ≤ m) (a b : ℝ)
    (P : SemiDiscreteBoundaryTrace N n m a b) (j : FullGridIndex n m) (s : Fin N) :
    semiDiscreteBoundaryLift hm a b P j s =
      if hj : IsBoundaryGridIndex j then P.lateral ⟨j, hj⟩ s
      else
        let j₀ := ((not_isBoundaryGridIndex_iff hm j).mp hj).choose
        W1p.intervalLiftL a b (P.bottom j₀ s, P.top j₀ s) := rfl

@[simp, grind =]
theorem semiDiscreteBoundaryLift_of_isBoundary {N n m : ℕ} (hm : 2 ≤ m) (a b : ℝ)
    (P : SemiDiscreteBoundaryTrace N n m a b) {j : FullGridIndex n m}
    (hj : IsBoundaryGridIndex j) (s : Fin N) :
    semiDiscreteBoundaryLift hm a b P j s = P.lateral ⟨j, hj⟩ s := by
  rw [semiDiscreteBoundaryLift_def, dite_eq_left hj]

@[simp, grind =]
theorem semiDiscreteBoundaryLift_interior {N n m : ℕ} (hm : 2 ≤ m) (a b : ℝ)
    (P : SemiDiscreteBoundaryTrace N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    semiDiscreteBoundaryLift hm a b P (interiorToFullGrid hm j) s =
      W1p.intervalLiftL a b (P.bottom j s, P.top j s) := by
  have hnb := not_isBoundaryGridIndex_interiorToFullGrid hm j
  rw [semiDiscreteBoundaryLift_def, dite_eq_right hnb]
  have hchoose : ((not_isBoundaryGridIndex_iff hm (interiorToFullGrid hm j)).mp hnb).choose = j :=
    interiorToFullGrid_injective hm
      (((not_isBoundaryGridIndex_iff hm (interiorToFullGrid hm j)).mp hnb).choose_spec.symm)
  rw [hchoose]

/-- `semiDiscreteBoundaryLift` is a linear right inverse of `semiDiscreteTrace`. -/
@[simp, grind =]
theorem semiDiscreteTrace_semiDiscreteBoundaryLift {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (P : SemiDiscreteBoundaryTrace N n m a b) :
    semiDiscreteTrace hm hab (semiDiscreteBoundaryLift hm a b P) = P := by
  apply SemiDiscreteBoundaryTrace.ext <;> funext j s
  · rw [semiDiscreteTrace_bottom, semiDiscreteBoundaryLift_interior,
      W1p.intervalTraceL_intervalLiftL]
  · rw [semiDiscreteTrace_top, semiDiscreteBoundaryLift_interior,
      W1p.intervalTraceL_intervalLiftL]
  · rw [semiDiscreteTrace_lateral, semiDiscreteBoundaryLift_of_isBoundary _ _ _ _ j.2]

/-! ### 2. Zero-Boundary Complete Real Hilbert Space `H_{N,0}^{1,h}(Ω^h)` -/

/-- The zero-boundary semi-discrete Hilbert space `H_{N,0}^{1,h}(Ω^h)` of interior `W_0^{1,2}(a, b)`
vector fields vanishing on `∂Ω^h`, equipped with the `H_N^{1,h}(Ω^h)` Hilbert norm (extending by
zero on lateral boundary grid lines in centered differences). -/
@[ext] structure SemiDiscreteH10 (N n m : ℕ) (a b h : ℝ) where
  /-- Interior `W_0^{1,2}(a, b)` components indexed by `InteriorGridIndex n m` and `Fin N`. -/
  toInterior : InteriorGridIndex n m → Fin N → W1p0 volume (rteIntervalOpen a b) 2

namespace SemiDiscreteH10

theorem toInterior_injective {N n m : ℕ} {a b h : ℝ} :
    Function.Injective
      (SemiDiscreteH10.toInterior (N := N) (n := n) (m := m) (a := a) (b := b) (h := h)) :=
  fun _ _ huv ↦ SemiDiscreteH10.ext huv

instance instZero {N n m : ℕ} {a b h : ℝ} : Zero (SemiDiscreteH10 N n m a b h) := ⟨⟨0⟩⟩
instance instAdd {N n m : ℕ} {a b h : ℝ} : Add (SemiDiscreteH10 N n m a b h) :=
  ⟨fun u v ↦ ⟨u.toInterior + v.toInterior⟩⟩
instance instNeg {N n m : ℕ} {a b h : ℝ} : Neg (SemiDiscreteH10 N n m a b h) :=
  ⟨fun u ↦ ⟨-u.toInterior⟩⟩
instance instSub {N n m : ℕ} {a b h : ℝ} : Sub (SemiDiscreteH10 N n m a b h) :=
  ⟨fun u v ↦ ⟨u.toInterior - v.toInterior⟩⟩
instance instSMulNat {N n m : ℕ} {a b h : ℝ} : SMul ℕ (SemiDiscreteH10 N n m a b h) :=
  ⟨fun k u ↦ ⟨k • u.toInterior⟩⟩
instance instSMulInt {N n m : ℕ} {a b h : ℝ} : SMul ℤ (SemiDiscreteH10 N n m a b h) :=
  ⟨fun k u ↦ ⟨k • u.toInterior⟩⟩
instance instSMulReal {N n m : ℕ} {a b h : ℝ} : SMul ℝ (SemiDiscreteH10 N n m a b h) :=
  ⟨fun c u ↦ ⟨c • u.toInterior⟩⟩

@[simp, grind =] theorem zero_toInterior {N n m : ℕ} {a b h : ℝ} :
    (0 : SemiDiscreteH10 N n m a b h).toInterior = 0 := rfl
@[simp, grind =] theorem add_toInterior {N n m : ℕ} {a b h : ℝ}
    (u v : SemiDiscreteH10 N n m a b h) : (u + v).toInterior = u.toInterior + v.toInterior := rfl
@[simp, grind =] theorem neg_toInterior {N n m : ℕ} {a b h : ℝ}
    (u : SemiDiscreteH10 N n m a b h) : (-u).toInterior = -u.toInterior := rfl
@[simp, grind =] theorem sub_toInterior {N n m : ℕ} {a b h : ℝ}
    (u v : SemiDiscreteH10 N n m a b h) : (u - v).toInterior = u.toInterior - v.toInterior := rfl
@[simp, grind =] theorem smul_toInterior {N n m : ℕ} {a b h : ℝ} (c : ℝ)
    (u : SemiDiscreteH10 N n m a b h) : (c • u).toInterior = c • u.toInterior := rfl

instance instAddCommGroup {N n m : ℕ} {a b h : ℝ} : AddCommGroup (SemiDiscreteH10 N n m a b h) :=
  fast_instance% toInterior_injective.addCommGroup toInterior rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal {N n m : ℕ} {a b h : ℝ} : Module ℝ (SemiDiscreteH10 N n m a b h) :=
  fast_instance% toInterior_injective.module ℝ
    { toFun := toInterior, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Zero-extended embedding of `u : SemiDiscreteH10 N n m a b h` into `SemiDiscreteH1 N n m a b`,
taking `0` on lateral boundary multi-indices and `(u.toInterior j₀ s : W1p ...)` on interior
multi-indices `interiorToFullGrid hm j₀`. -/
def toH1 {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) :
    SemiDiscreteH10 N n m a b h →ₗ[ℝ] SemiDiscreteH1 N n m a b where
  toFun u j s :=
    if hj : IsBoundaryGridIndex j then 0
    else (u.toInterior ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s :
      W1p volume (rteIntervalOpen a b) 2)
  map_add' u v := by
    funext j s
    dsimp only [Pi.add_apply]
    by_cases hj : IsBoundaryGridIndex j
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, add_zero]
    · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]; rfl
  map_smul' c u := by
    funext j s
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    by_cases hj : IsBoundaryGridIndex j
    · rw [dite_eq_left hj, dite_eq_left hj, smul_zero]
    · rw [dite_eq_right hj, dite_eq_right hj]; rfl

theorem toH1_def {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) (u : SemiDiscreteH10 N n m a b h)
    (j : FullGridIndex n m) (s : Fin N) :
    u.toH1 hm j s =
      if hj : IsBoundaryGridIndex j then 0
      else (u.toInterior ((not_isBoundaryGridIndex_iff hm j).mp hj).choose s :
        W1p volume (rteIntervalOpen a b) 2) := rfl

@[simp, grind =]
theorem toH1_of_isBoundary {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (u : SemiDiscreteH10 N n m a b h) {j : FullGridIndex n m} (hj : IsBoundaryGridIndex j)
    (s : Fin N) :
    u.toH1 hm j s = 0 := by
  rw [toH1_def, dite_eq_left hj]

@[simp, grind =]
theorem toH1_interior {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) (u : SemiDiscreteH10 N n m a b h)
    (j : InteriorGridIndex n m) (s : Fin N) :
    u.toH1 hm (interiorToFullGrid hm j) s =
      (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) := by
  have hnb := not_isBoundaryGridIndex_interiorToFullGrid hm j
  rw [toH1_def, dite_eq_right hnb]
  have hchoose : ((not_isBoundaryGridIndex_iff hm (interiorToFullGrid hm j)).mp hnb).choose = j :=
    interiorToFullGrid_injective hm
      (((not_isBoundaryGridIndex_iff hm (interiorToFullGrid hm j)).mp hnb).choose_spec.symm)
  rw [hchoose]

/-- `SemiDiscreteH10.toH1` is injective. -/
theorem toH1_injective {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) :
    Function.Injective (toH1 (N := N) (n := n) (m := m) (a := a) (b := b) (h := h) hm) := by
  intro u v huv
  apply SemiDiscreteH10.ext
  funext j s
  have h1 := congrFun (congrFun huv (interiorToFullGrid hm j)) s
  rw [toH1_interior, toH1_interior] at h1
  exact Subtype.ext h1

/-- Interior `L²` value projection on `SemiDiscreteH10 N n m a b h`. -/
def value {N n m : ℕ} {a b h : ℝ} :
    SemiDiscreteH10 N n m a b h →ₗ[ℝ] SemiDiscreteL2 N n m a b where
  toFun u := WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
    W1p.value (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)
  map_add' u v := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    change W1p.value ((u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) +
        (v.toInterior j s : W1p volume (rteIntervalOpen a b) 2)) =
      W1p.value (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) +
      W1p.value (v.toInterior j s : W1p volume (rteIntervalOpen a b) 2)
    simp only [← W1p.valueL_apply, map_add]
  map_smul' c u := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    change W1p.value (c • (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)) =
      c • W1p.value (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)
    simp only [← W1p.valueL_apply, map_smul]

/-- Zero-extended centered horizontal finite difference on `SemiDiscreteH10 N n m a b h`. -/
def diffX {N n m : ℕ} {a b h : ℝ} (k : Fin n) :
    SemiDiscreteH10 N n m a b h →ₗ[ℝ] SemiDiscreteL2 N n m a b where
  toFun u := (2 * h)⁻¹ • WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
    (if hj : (j k : ℕ) + 1 < m - 1 then
      W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
        W1p volume (rteIntervalOpen a b) 2)
    else 0) -
    (if hj : 0 < (j k : ℕ) then
      W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
        W1p volume (rteIntervalOpen a b) 2)
    else 0)
  map_add' u v := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    have hplus : (if hj : (j k : ℕ) + 1 < m - 1 then
        W1p.value ((u + v).toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) =
      (if hj : (j k : ℕ) + 1 < m - 1 then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) +
      (if hj : (j k : ℕ) + 1 < m - 1 then
        W1p.value (v.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) := by
      by_cases hj : (j k : ℕ) + 1 < m - 1
      · simp only [dite_eq_left hj, add_toInterior, Pi.add_apply, Submodule.coe_add,
          ← W1p.valueL_apply, map_add]
      · simp only [dite_eq_right hj, add_zero]
    have hminus : (if hj : 0 < (j k : ℕ) then
        W1p.value ((u + v).toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) =
      (if hj : 0 < (j k : ℕ) then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) +
      (if hj : 0 < (j k : ℕ) then
        W1p.value (v.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) := by
      by_cases hj : 0 < (j k : ℕ)
      · simp only [dite_eq_left hj, add_toInterior, Pi.add_apply, Submodule.coe_add,
          ← W1p.valueL_apply, map_add]
      · simp only [dite_eq_right hj, add_zero]
    dsimp only [PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_toLp]
    rw [hplus, hminus]
    rw [smul_sub, smul_add, smul_add, smul_sub, smul_sub]
    abel
  map_smul' c u := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    have hplus : (if hj : (j k : ℕ) + 1 < m - 1 then
        W1p.value ((c • u).toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) =
      c • (if hj : (j k : ℕ) + 1 < m - 1 then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) := by
      by_cases hj : (j k : ℕ) + 1 < m - 1
      · simp only [dite_eq_left hj, smul_toInterior, Pi.smul_apply, Submodule.coe_smul,
          ← W1p.valueL_apply, map_smul]
      · simp only [dite_eq_right hj, smul_zero]
    have hminus : (if hj : 0 < (j k : ℕ) then
        W1p.value ((c • u).toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) =
      c • (if hj : 0 < (j k : ℕ) then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0) := by
      by_cases hj : 0 < (j k : ℕ)
      · simp only [dite_eq_left hj, smul_toInterior, Pi.smul_apply, Submodule.coe_smul,
          ← W1p.valueL_apply, map_smul]
      · simp only [dite_eq_right hj, smul_zero]
    dsimp only [PiLp.smul_apply, WithLp.ofLp_toLp, RingHom.id_apply]
    rw [hplus, hminus, ← smul_sub, smul_comm c (2 * h)⁻¹]

/-- Interior vertical weak derivative on `SemiDiscreteH10 N n m a b h`. -/
def derivY {N n m : ℕ} {a b h : ℝ} :
    SemiDiscreteH10 N n m a b h →ₗ[ℝ] SemiDiscreteL2 N n m a b where
  toFun u := WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
    W1p.gradient (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)
  map_add' u v := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    change W1p.gradient ((u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) +
        (v.toInterior j s : W1p volume (rteIntervalOpen a b) 2)) =
      W1p.gradient (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) +
      W1p.gradient (v.toInterior j s : W1p volume (rteIntervalOpen a b) 2)
    simp only [← W1p.gradientL_apply, map_add]
  map_smul' c u := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    change W1p.gradient (c • (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)) =
      c • W1p.gradient (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)
    simp only [← W1p.gradientL_apply, map_smul]

@[simp, grind =] theorem value_apply {N n m : ℕ} {a b h : ℝ} (u : SemiDiscreteH10 N n m a b h)
    (j : InteriorGridIndex n m) (s : Fin N) :
    u.value j s = W1p.value (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) := rfl

@[simp, grind =] theorem derivY_apply {N n m : ℕ} {a b h : ℝ} (u : SemiDiscreteH10 N n m a b h)
    (j : InteriorGridIndex n m) (s : Fin N) :
    u.derivY j s = W1p.gradient (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) := rfl

@[simp, grind =] theorem value_eq_semiDiscreteValue {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (u : SemiDiscreteH10 N n m a b h) :
    u.value = semiDiscreteValue hm (u.toH1 hm) := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro s
  rw [value_apply, semiDiscreteValue_apply, toH1_interior]

@[simp, grind =] theorem derivY_eq_semiDiscreteDerivY {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (u : SemiDiscreteH10 N n m a b h) :
    u.derivY = semiDiscreteDerivY hm (u.toH1 hm) := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro s
  rw [derivY_apply, semiDiscreteDerivY_apply, toH1_interior]

private theorem diffX_plus_eq {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) (k : Fin n)
    (u : SemiDiscreteH10 N n m a b h) (j : InteriorGridIndex n m) (s : Fin N) :
    (if hj : (j k : ℕ) + 1 < m - 1 then
      W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
        W1p volume (rteIntervalOpen a b) 2) else 0) =
      W1p.value (u.toH1 hm (shiftGridPlus hm k j) s) := by
  by_cases hlt : (j k : ℕ) + 1 < m - 1
  · rw [dite_eq_left hlt]
    have hgrid : shiftGridPlus hm k j =
        interiorToFullGrid hm (Function.update j k ⟨(j k : ℕ) + 1, hlt⟩) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [hgrid, toH1_interior]
  · rw [dite_eq_right hlt]
    have hbd : IsBoundaryGridIndex (shiftGridPlus hm k j) := by
      refine ⟨k, Or.inr ?_⟩
      simp only [shiftGridPlus_apply_self]
      have := (j k).isLt
      omega
    rw [toH1_of_isBoundary hm u hbd s, ← W1p.valueL_apply, map_zero]

private theorem diffX_minus_eq {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) (k : Fin n)
    (u : SemiDiscreteH10 N n m a b h) (j : InteriorGridIndex n m) (s : Fin N) :
    (if hj : 0 < (j k : ℕ) then
      W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
        W1p volume (rteIntervalOpen a b) 2) else 0) =
      W1p.value (u.toH1 hm (shiftGridMinus hm k j) s) := by
  by_cases hpos : 0 < (j k : ℕ)
  · rw [dite_eq_left hpos]
    have hgrid : shiftGridMinus hm k j =
        interiorToFullGrid hm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) := by
      ext i
      by_cases hik : i = k
      · subst hik
        simp only [shiftGridMinus_apply_self, interiorToFullGrid_apply, Function.update_self]
        omega
      · simp [hik]
    rw [hgrid, toH1_interior]
  · rw [dite_eq_right hpos]
    have hbd : IsBoundaryGridIndex (shiftGridMinus hm k j) := by
      refine ⟨k, Or.inl ?_⟩
      simp only [shiftGridMinus_apply_self]
      omega
    rw [toH1_of_isBoundary hm u hbd s, ← W1p.valueL_apply, map_zero]

@[simp, grind =] theorem diffX_eq_semiDiscreteDiffX {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (k : Fin n) (u : SemiDiscreteH10 N n m a b h) :
    u.diffX k = semiDiscreteDiffX hm h k (u.toH1 hm) := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro s
  dsimp only [diffX, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, WithLp.ofLp_toLp,
    semiDiscreteDiffX_apply]
  rw [diffX_plus_eq hm k u j s, diffX_minus_eq hm k u j s]

/-- Real inner product space core on `SemiDiscreteH10 N n m a b h` inducing the `H_N^{1,h}(Ω^h)`
norm. -/
@[instance_reducible]
def innerCore (N n m : ℕ) (a b h : ℝ) :
    InnerProductSpace.Core ℝ (SemiDiscreteH10 N n m a b h) where
  inner u v :=
    ⟪u.value, v.value⟫_ℝ + (∑ k : Fin n, ⟪u.diffX k, v.diffX k⟫_ℝ) +
      ⟪u.derivY, v.derivY⟫_ℝ
  conj_inner_symm u v := by
    simp only [conj_trivial]
    congr 1
    · congr 1
      · exact real_inner_comm _ _
      · exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
    · exact real_inner_comm _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    have h1 : 0 ≤ ⟪u.value, u.value⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ∑ k : Fin n, ⟪u.diffX k, u.diffX k⟫_ℝ :=
      Finset.sum_nonneg fun k _ ↦ real_inner_self_nonneg
    have h3 : 0 ≤ ⟪u.derivY, u.derivY⟫_ℝ := real_inner_self_nonneg
    linarith
  definite u hu := by
    have h1 : 0 ≤ ⟪u.value, u.value⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ∑ k : Fin n, ⟪u.diffX k, u.diffX k⟫_ℝ :=
      Finset.sum_nonneg fun k _ ↦ real_inner_self_nonneg
    have h3 : 0 ≤ ⟪u.derivY, u.derivY⟫_ℝ := real_inner_self_nonneg
    have hv : ⟪u.value, u.value⟫_ℝ = 0 := by linarith
    have hv0 : u.value = 0 := inner_self_eq_zero.mp hv
    apply SemiDiscreteH10.ext
    funext j s
    have hjs : W1p.value (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) = 0 := by
      have hcongr := congrArg (fun Q : SemiDiscreteL2 N n m a b ↦ Q j s) hv0
      simpa [value_apply] using hcongr
    have h0 : (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2) =
        ((0 : W1p0 volume (rteIntervalOpen a b) 2) : W1p volume (rteIntervalOpen a b) 2) := by
      apply W1p.ext_value
      rw [hjs, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    exact Subtype.ext h0
  add_left u₁ u₂ v := by
    simp only [map_add, inner_add_left, Finset.sum_add_distrib]
    ring
  smul_left c u v := by
    simp only [map_smul, inner_smul_left, conj_trivial, ← Finset.mul_sum]
    ring

instance instNormedAddCommGroup {N n m : ℕ} {a b h : ℝ} :
    NormedAddCommGroup (SemiDiscreteH10 N n m a b h) :=
  (innerCore N n m a b h).toNormedAddCommGroup

instance instInnerProductSpace {N n m : ℕ} {a b h : ℝ} :
    InnerProductSpace ℝ (SemiDiscreteH10 N n m a b h) :=
  InnerProductSpace.ofCore (innerCore N n m a b h).toCore

/-- Squared Hilbert norm decomposition on `SemiDiscreteH10 N n m a b h`. -/
theorem norm_sq_eq {N n m : ℕ} {a b h : ℝ} (u : SemiDiscreteH10 N n m a b h) :
    ‖u‖ ^ 2 =
      ‖u.value‖ ^ 2 + (∑ k : Fin n, ‖u.diffX k‖ ^ 2) + ‖u.derivY‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪u.value, u.value⟫_ℝ + (∑ k : Fin n, ⟪u.diffX k, u.diffX k⟫_ℝ) +
      ⟪u.derivY, u.derivY⟫_ℝ = _
  simp only [real_inner_self_eq_norm_sq]

/-- For `2 ≤ m`, the `SemiDiscreteH10` Hilbert norm coincides with `semiDiscreteH1Norm` of
`u.toH1 hm`. -/
theorem semiDiscreteH1Norm_toH1 {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (u : SemiDiscreteH10 N n m a b h) :
    semiDiscreteH1Norm hm h (u.toH1 hm) = ‖u‖ := by
  rw [semiDiscreteH1Norm_def, semiDiscreteH1NormSq_def, ← Real.sqrt_sq (norm_nonneg u)]
  congr 1
  rw [norm_sq_eq u, value_eq_semiDiscreteValue hm, derivY_eq_semiDiscreteDerivY hm]
  have hdx : (∑ k : Fin n, ‖semiDiscreteDiffX hm h k (u.toH1 hm)‖ ^ 2) =
      ∑ k : Fin n, ‖u.diffX k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diffX_eq_semiDiscreteDiffX hm k u]
  rw [hdx]

/-- Every element of `SemiDiscreteH10` has vanishing boundary trace `semiDiscreteTrace`. -/
@[simp]
theorem semiDiscreteTrace_toH1 {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (u : SemiDiscreteH10 N n m a b h) :
    semiDiscreteTrace hm hab (u.toH1 hm) = 0 := by
  apply SemiDiscreteBoundaryTrace.ext <;> funext j s
  · rw [semiDiscreteTrace_bottom, toH1_interior,
      W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (u.toInterior j s).2]
    rfl
  · rw [semiDiscreteTrace_top, toH1_interior,
      W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (u.toInterior j s).2]
    rfl
  · rw [semiDiscreteTrace_lateral, toH1_of_isBoundary hm u j.2 s]
    rfl

/-- Elements of `SemiDiscreteH1` with zero boundary trace come uniquely from `SemiDiscreteH10`. -/
theorem exists_unique_toH1_eq_of_trace_eq_zero {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (h : ℝ) {W : SemiDiscreteH1 N n m a b} (hW : semiDiscreteTrace hm hab W = 0) :
    ∃! u : SemiDiscreteH10 N n m a b h, u.toH1 hm = W := by
  have hmem : ∀ j : InteriorGridIndex n m, ∀ s : Fin N,
      W (interiorToFullGrid hm j) s ∈ w1p0Submodule volume (rteIntervalOpen a b) 2 := by
    intro j s
    refine (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hab _).2 ?_
    ext
    · exact congrFun (congrFun (congrArg SemiDiscreteBoundaryTrace.bottom hW) j) s
    · exact congrFun (congrFun (congrArg SemiDiscreteBoundaryTrace.top hW) j) s
  have hlat : ∀ (j : FullGridIndex n m) (hj : IsBoundaryGridIndex j) (s : Fin N),
      0 = W j s := fun j hj s ↦
    (congrFun (congrFun (congrArg SemiDiscreteBoundaryTrace.lateral hW) ⟨j, hj⟩) s).symm
  refine ⟨⟨fun j s ↦ ⟨W (interiorToFullGrid hm j) s, hmem j s⟩⟩, ?_, ?_⟩
  · funext j s
    by_cases hj : IsBoundaryGridIndex j
    · rw [toH1_of_isBoundary hm _ hj s]
      exact hlat j hj s
    · obtain ⟨j₀, rfl⟩ := (not_isBoundaryGridIndex_iff hm j).mp hj
      rw [toH1_interior]
  · intro u hu
    apply toH1_injective hm
    rw [hu]
    funext j s
    by_cases hj : IsBoundaryGridIndex j
    · rw [toH1_of_isBoundary hm _ hj s]
      exact (hlat j hj s).symm
    · obtain ⟨j₀, rfl⟩ := (not_isBoundaryGridIndex_iff hm j).mp hj
      rw [toH1_interior]

private theorem sum_update_plus_sq_le {N n m : ℕ} (k : Fin n)
    (f : InteriorGridIndex n m → Fin N → ℝ) :
    ∑ j : InteriorGridIndex n m, ∑ s : Fin N,
        (if hj : (j k : ℕ) + 1 < m - 1 then
          f (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) ≤
      ∑ j : InteriorGridIndex n m, ∑ s : Fin N, f j s ^ 2 := by
  classical
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j s ↦ f j s ^ 2)]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let S := Finset.univ.filter (fun j : InteriorGridIndex n m ↦ (j k : ℕ) + 1 < m - 1)
  let φ : InteriorGridIndex n m → InteriorGridIndex n m := fun j ↦
    if hj : (j k : ℕ) + 1 < m - 1 then Function.update j k ⟨(j k : ℕ) + 1, hj⟩ else j
  have hS : ∑ j : InteriorGridIndex n m,
      (if hj : (j k : ℕ) + 1 < m - 1 then
        f (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) =
      ∑ j ∈ S, f (φ j) s ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j k : ℕ) + 1 < m - 1
    · simp only [hj, ↓reduceIte, φ, dite_eq_left]
    · simp only [dite_eq_right hj, ite_eq_right hj]
  have hinj : Set.InjOn φ (S : Set (InteriorGridIndex n m)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : (j₁ k : ℕ) + 1 < m - 1 := (Finset.mem_filter.mp hj₁).2
    have h2 : (j₂ k : ℕ) + 1 < m - 1 := (Finset.mem_filter.mp hj₂).2
    dsimp only [φ] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    ext i
    by_cases hik : i = k
    · subst hik
      have hk := congrArg Fin.val (congrFun heq i)
      simp only [Function.update_self] at hk
      omega
    · have hi := congrFun heq i
      have hi' : Function.update j₁ k ⟨↑(j₁ k) + 1, h1⟩ i =
          Function.update j₂ k ⟨↑(j₂ k) + 1, h2⟩ i := hi
      simp only [Function.update_of_ne hik] at hi'
      exact congrArg Fin.val hi'
  have himg : ∑ j ∈ S, f (φ j) s ^ 2 = ∑ x ∈ S.image φ, f x s ^ 2 :=
    (Finset.sum_image (f := fun x ↦ f x s ^ 2)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq)).symm
  rw [hS, himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private theorem sum_update_minus_sq_le {N n m : ℕ} (k : Fin n)
    (f : InteriorGridIndex n m → Fin N → ℝ) :
    ∑ j : InteriorGridIndex n m, ∑ s : Fin N,
        (if hj : 0 < (j k : ℕ) then
          f (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0) ≤
      ∑ j : InteriorGridIndex n m, ∑ s : Fin N, f j s ^ 2 := by
  classical
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j s ↦ f j s ^ 2)]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let S := Finset.univ.filter (fun j : InteriorGridIndex n m ↦ 0 < (j k : ℕ))
  let φ : InteriorGridIndex n m → InteriorGridIndex n m := fun j ↦
    if hj : 0 < (j k : ℕ) then Function.update j k ⟨(j k : ℕ) - 1, by omega⟩ else j
  have hS : ∑ j : InteriorGridIndex n m,
      (if hj : 0 < (j k : ℕ) then
        f (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0) =
      ∑ j ∈ S, f (φ j) s ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < (j k : ℕ)
    · simp only [hj, ↓reduceIte, φ, dite_eq_left]
    · simp only [dite_eq_right hj, ite_eq_right hj]
  have hinj : Set.InjOn φ (S : Set (InteriorGridIndex n m)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : 0 < (j₁ k : ℕ) := (Finset.mem_filter.mp hj₁).2
    have h2 : 0 < (j₂ k : ℕ) := (Finset.mem_filter.mp hj₂).2
    dsimp only [φ] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    ext i
    by_cases hik : i = k
    · subst hik
      have hk := congrArg Fin.val (congrFun heq i)
      simp only [Function.update_self] at hk
      omega
    · have hi := congrFun heq i
      have hi' : Function.update j₁ k ⟨↑(j₁ k) - 1, by omega⟩ i =
          Function.update j₂ k ⟨↑(j₂ k) - 1, by omega⟩ i := hi
      simp only [Function.update_of_ne hik] at hi'
      exact congrArg Fin.val hi'
  have himg : ∑ j ∈ S, f (φ j) s ^ 2 = ∑ x ∈ S.image φ, f x s ^ 2 :=
    (Finset.sum_image (f := fun x ↦ f x s ^ 2)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq)).symm
  rw [hS, himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Complete real Hilbert space instance on `SemiDiscreteH10 N n m a b h`, proved via equivalence
of norms with the finite `PiLp 2` product of `TauCeti.W1p0` spaces. -/
instance instCompleteSpace {N n m : ℕ} {a b h : ℝ} :
    CompleteSpace (SemiDiscreteH10 N n m a b h) := by
  classical
  let _ : NormedAddCommGroup (W1p0 volume (rteIntervalOpen a b) 2) := W1p0.instNormedAddCommGroup
  let Amb := PiLp 2 fun _ : InteriorGridIndex n m × Fin N ↦
    W1p0 volume (rteIntervalOpen a b) 2
  let e : SemiDiscreteH10 N n m a b h ≃ₗ[ℝ] Amb :=
    { toFun := fun u ↦ WithLp.toLp 2 fun p ↦ u.toInterior p.1 p.2
      invFun := fun w ↦ ⟨fun j s ↦ w (j, s)⟩
      left_inv := fun u ↦ rfl
      right_inv := fun w ↦ PiLp.ext fun _ ↦ rfl
      map_add' := fun u v ↦ PiLp.ext fun _ ↦ rfl
      map_smul' := fun c u ↦ PiLp.ext fun _ ↦ rfl }
  have he2 : ∀ u : SemiDiscreteH10 N n m a b h,
      ‖e u‖ ^ 2 = ‖u.value‖ ^ 2 + ‖u.derivY‖ ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, norm_sq_eq_sum, norm_sq_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)
  have hlower : ∀ u : SemiDiscreteH10 N n m a b h, ‖e u‖ ≤ ‖u‖ := by
    intro u
    refine le_of_sq_le_sq ?_ (norm_nonneg u)
    rw [he2 u, norm_sq_eq u]
    have hdx : 0 ≤ ∑ k : Fin n, ‖u.diffX k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let Cdx : ℝ := 2 * |((2 * h)⁻¹)|
  have hdx_bound : ∀ (k : Fin n) (u : SemiDiscreteH10 N n m a b h),
      ‖u.diffX k‖ ^ 2 ≤ Cdx ^ 2 * ‖u.value‖ ^ 2 := by
    intro k u
    let valNorm : InteriorGridIndex n m → Fin N → ℝ := fun j s ↦
      ‖W1p.value (u.toInterior j s : W1p volume (rteIntervalOpen a b) 2)‖
    have hdiff_le : ∀ j s,
        ‖u.diffX k j s‖ ^ 2 ≤ 2 * |((2 * h)⁻¹)| ^ 2 *
          ((if hj : (j k : ℕ) + 1 < m - 1 then
              valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
           (if hj : 0 < (j k : ℕ) then
              valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := by
      intro j s
      let A := if hj : (j k : ℕ) + 1 < m - 1 then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0
      let B := if hj : 0 < (j k : ℕ) then
        W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
          W1p volume (rteIntervalOpen a b) 2) else 0
      have hterm : u.diffX k j s = (2 * h)⁻¹ • (A - B) := rfl
      rw [hterm, norm_smul, Real.norm_eq_abs, mul_pow]
      have htri : ‖A - B‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2).trans
          (by nlinarith [sq_nonneg (‖A‖ - ‖B‖)])
      have hA : ‖A‖ ^ 2 = if hj : (j k : ℕ) + 1 < m - 1 then
          valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0 := by
        by_cases hj : (j k : ℕ) + 1 < m - 1
        · simp [A, valNorm, hj]
        · simp [A, hj]
      have hB : ‖B‖ ^ 2 = if hj : 0 < (j k : ℕ) then
          valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0 := by
        by_cases hj : 0 < (j k : ℕ)
        · simp [B, valNorm, hj]
        · simp [B, hj]
      rw [← hA, ← hB]
      calc |(2 * h)⁻¹| ^ 2 * ‖A - B‖ ^ 2
          ≤ |(2 * h)⁻¹| ^ 2 * (2 * (‖A‖ ^ 2 + ‖B‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (sq_nonneg _)
        _ = 2 * |(2 * h)⁻¹| ^ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by ring
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have hsum_le : ∑ j : InteriorGridIndex n m, ∑ s : Fin N, ‖u.diffX k j s‖ ^ 2 ≤
        2 * |((2 * h)⁻¹)| ^ 2 *
          ((∑ j : InteriorGridIndex n m, ∑ s : Fin N,
              if hj : (j k : ℕ) + 1 < m - 1 then
                valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
           (∑ j : InteriorGridIndex n m, ∑ s : Fin N,
              if hj : 0 < (j k : ℕ) then
                valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hdiff_le j s
      refine hsum.trans_eq ?_
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    have hplus := sum_update_plus_sq_le (N := N) (n := n) (m := m) k valNorm
    have hminus := sum_update_minus_sq_le (N := N) (n := n) (m := m) k valNorm
    have hval_eq : ∑ j : InteriorGridIndex n m, ∑ s : Fin N, valNorm j s ^ 2 =
        ∑ j : InteriorGridIndex n m, ∑ s : Fin N, ‖u.value j s‖ ^ 2 := rfl
    rw [← hval_eq]
    calc ∑ j, ∑ s, ‖u.diffX k j s‖ ^ 2
        ≤ 2 * |((2 * h)⁻¹)| ^ 2 *
            ((∑ j, ∑ s, if hj : (j k : ℕ) + 1 < m - 1 then
                valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
             (∑ j, ∑ s, if hj : 0 < (j k : ℕ) then
                valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := hsum_le
      _ ≤ 2 * |((2 * h)⁻¹)| ^ 2 *
            ((∑ j, ∑ s, valNorm j s ^ 2) + (∑ j, ∑ s, valNorm j s ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by positivity)
      _ = Cdx ^ 2 * ∑ j, ∑ s, valNorm j s ^ 2 := by dsimp only [Cdx]; ring
  let K : ℝ := Real.sqrt (1 + n * Cdx ^ 2)
  have hK_nonneg : 0 ≤ K := Real.sqrt_nonneg _
  have hupper : ∀ u : SemiDiscreteH10 N n m a b h, ‖u‖ ≤ K * ‖e u‖ := by
    intro u
    refine le_of_sq_le_sq ?_ (mul_nonneg hK_nonneg (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_eq u, he2 u]
    have hsum_dx : ∑ k : Fin n, ‖u.diffX k‖ ^ 2 ≤ (n : ℝ) * Cdx ^ 2 * ‖u.value‖ ^ 2 := by
      calc ∑ k : Fin n, ‖u.diffX k‖ ^ 2
          ≤ ∑ _k : Fin n, Cdx ^ 2 * ‖u.value‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hdx_bound k u
        _ = (n : ℝ) * Cdx ^ 2 * ‖u.value‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hmul : (1 + (n : ℝ) * Cdx ^ 2) * (‖u.value‖ ^ 2 + ‖u.derivY‖ ^ 2) =
        ‖u.value‖ ^ 2 + (n : ℝ) * Cdx ^ 2 * ‖u.value‖ ^ 2 +
          (1 + (n : ℝ) * Cdx ^ 2) * ‖u.derivY‖ ^ 2 := by ring
    rw [hmul]
    have hder : ‖u.derivY‖ ^ 2 ≤ (1 + (n : ℝ) * Cdx ^ 2) * ‖u.derivY‖ ^ 2 := by
      have h1le : (1 : ℝ) ≤ 1 + (n : ℝ) * Cdx ^ 2 := by
        have : 0 ≤ (n : ℝ) * Cdx ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        linarith
      exact le_mul_of_one_le_left (sq_nonneg _) h1le
    linarith [hsum_dx, hder]
  let eL : Amb ≃L[ℝ] SemiDiscreteH10 N n m a b h :=
    ContinuousLinearEquiv.equivOfInverse
      ((e.symm.toLinearMap).mkContinuous K fun w ↦ by
        exact (hupper (e.symm w)).trans_eq (by rw [e.apply_symm_apply]))
      ((e.toLinearMap).mkContinuous 1 fun u ↦ by
        rw [one_mul]
        exact hlower u)
      (fun w ↦ e.apply_symm_apply w)
      (fun u ↦ e.symm_apply_apply u)
  have hUnif : IsUniformEmbedding eL.symm.toLinearEquiv.toEquiv :=
    eL.symm.toLinearEquiv.toEquiv.isUniformEmbedding
      eL.symm.toContinuousLinearMap.uniformContinuous
      eL.toContinuousLinearMap.uniformContinuous
  have hAmb : CompleteSpace Amb := inferInstance
  exact (completeSpace_congr hUnif).2 hAmb

end SemiDiscreteH10

/-! ### 3. Affine Constraint Balls `B(R, P^h)` and `\overline{B(R, P^h)}` -/

/-- The open affine ball `B(R, P^h)` of `W^h ∈ H_N^{1,h}(Ω^h)` matching boundary data
`P^h` and satisfying `‖W^h‖_{H_N^{1,h}} < R`. -/
def semiDiscreteBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h R : ℝ)
    (P : SemiDiscreteBoundaryTrace N n m a b) : Set (SemiDiscreteH1 N n m a b) :=
  {W | semiDiscreteTrace hm hab W = P ∧ semiDiscreteH1Norm hm h W < R}

/-- The closed affine ball `\overline{B(R, P^h)}` of `W^h ∈ H_N^{1,h}(Ω^h)` matching
boundary data `P^h` and satisfying `‖W^h‖_{H_N^{1,h}} ≤ R`. -/
def semiDiscreteClosedBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h R : ℝ)
    (P : SemiDiscreteBoundaryTrace N n m a b) : Set (SemiDiscreteH1 N n m a b) :=
  {W | semiDiscreteTrace hm hab W = P ∧ semiDiscreteH1Norm hm h W ≤ R}

theorem semiDiscreteBall_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h R : ℝ)
    (P : SemiDiscreteBoundaryTrace N n m a b) :
    semiDiscreteBall hm hab h R P =
      {W | semiDiscreteTrace hm hab W = P ∧ semiDiscreteH1Norm hm h W < R} := rfl

theorem semiDiscreteClosedBall_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h R : ℝ)
    (P : SemiDiscreteBoundaryTrace N n m a b) :
    semiDiscreteClosedBall hm hab h R P =
      {W | semiDiscreteTrace hm hab W = P ∧ semiDiscreteH1Norm hm h W ≤ R} := rfl

@[simp, grind =]
theorem mem_semiDiscreteBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) {h R : ℝ}
    {P : SemiDiscreteBoundaryTrace N n m a b} {W : SemiDiscreteH1 N n m a b} :
    W ∈ semiDiscreteBall hm hab h R P ↔
      semiDiscreteTrace hm hab W = P ∧ semiDiscreteH1Norm hm h W < R := Iff.rfl

@[simp, grind =]
theorem mem_semiDiscreteClosedBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) {h R : ℝ}
    {P : SemiDiscreteBoundaryTrace N n m a b} {W : SemiDiscreteH1 N n m a b} :
    W ∈ semiDiscreteClosedBall hm hab h R P ↔
      semiDiscreteTrace hm hab W = P ∧ semiDiscreteH1Norm hm h W ≤ R := Iff.rfl

/-- Every point of `semiDiscreteClosedBall hm hab h R P` is the `H_N^{1,h}`-limit of a sequence in
`semiDiscreteBall hm hab h R P` whenever `semiDiscreteBall hm hab h R P` is nonempty (closure of
`B(R, P^h)` in the affine trace slice). -/
theorem exists_tendsto_semiDiscreteBall_of_mem_semiDiscreteClosedBall {N n m : ℕ} {a b : ℝ}
    (hm : 2 ≤ m) (hab : a < b) {h R : ℝ} {P : SemiDiscreteBoundaryTrace N n m a b}
    (hne : (semiDiscreteBall hm hab h R P).Nonempty)
    {W : SemiDiscreteH1 N n m a b} (hW : W ∈ semiDiscreteClosedBall hm hab h R P) :
    ∃ Wseq : ℕ → SemiDiscreteH1 N n m a b,
      (∀ k, Wseq k ∈ semiDiscreteBall hm hab h R P) ∧
      Filter.Tendsto (fun k ↦ semiDiscreteH1Norm hm h (Wseq k - W)) Filter.atTop (nhds 0) := by
  obtain ⟨S, hSP, hSR⟩ := hne
  let Wseq : ℕ → SemiDiscreteH1 N n m a b := fun k ↦
    ((k : ℝ) + 1)⁻¹ • S + (1 - ((k : ℝ) + 1)⁻¹) • W
  refine ⟨Wseq, fun k ↦ ?_, ?_⟩
  · have htpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have htle : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine ⟨?_, ?_⟩
    · dsimp only [Wseq]
      rw [(semiDiscreteTrace hm hab).map_add, (semiDiscreteTrace hm hab).map_smul,
        (semiDiscreteTrace hm hab).map_smul, hSP, hW.1, ← add_smul, add_sub_cancel, one_smul]
    · calc semiDiscreteH1Norm hm h (Wseq k)
          ≤ semiDiscreteH1Norm hm h (((k : ℝ) + 1)⁻¹ • S) +
              semiDiscreteH1Norm hm h ((1 - ((k : ℝ) + 1)⁻¹) • W) :=
            semiDiscreteH1Norm_add_le hm h _ _
        _ = |((k : ℝ) + 1)⁻¹| * semiDiscreteH1Norm hm h S +
              |1 - ((k : ℝ) + 1)⁻¹| * semiDiscreteH1Norm hm h W := by
            rw [semiDiscreteH1Norm_smul, semiDiscreteH1Norm_smul]
        _ = ((k : ℝ) + 1)⁻¹ * semiDiscreteH1Norm hm h S +
              (1 - ((k : ℝ) + 1)⁻¹) * semiDiscreteH1Norm hm h W := by
            rw [abs_of_pos htpos, abs_of_nonneg (sub_nonneg.mpr htle)]
        _ < ((k : ℝ) + 1)⁻¹ * R + (1 - ((k : ℝ) + 1)⁻¹) * R := by
            have h1 : ((k : ℝ) + 1)⁻¹ * semiDiscreteH1Norm hm h S < ((k : ℝ) + 1)⁻¹ * R :=
              mul_lt_mul_of_pos_left hSR htpos
            have h2 : (1 - ((k : ℝ) + 1)⁻¹) * semiDiscreteH1Norm hm h W ≤
                (1 - ((k : ℝ) + 1)⁻¹) * R :=
              mul_le_mul_of_nonneg_left hW.2 (sub_nonneg.mpr htle)
            linarith
        _ = R := by ring
  · have hdiff : ∀ k : ℕ, Wseq k - W = ((k : ℝ) + 1)⁻¹ • (S - W) := fun k ↦ by
      dsimp only [Wseq]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm : ∀ k : ℕ, semiDiscreteH1Norm hm h (Wseq k - W) =
        ((k : ℝ) + 1)⁻¹ * semiDiscreteH1Norm hm h (S - W) := fun k ↦ by
      rw [hdiff k, semiDiscreteH1Norm_smul, abs_of_pos (by positivity)]
    simp_rw [hnorm]
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_right (le_refl _)).mul_const
        (semiDiscreteH1Norm hm h (S - W)) |>.congr fun k ↦ by simp [one_div]

end Papers.arxiv_2206_11675
