module

public import BAOmega2.Calibration
public import Mathlib.Order.CountableDenseLinearOrder

@[expose] public section

/-! # Intervals of the order and intervals of the ambient line

An order with all internal intervals large can have gaps in its given
embedding into ℝ. Re-embed it using a countable dense suborder. This
makes the two formulations of the *axiom* equivalent.
-/

noncomputable section

namespace BAOmega2
open Set Cardinal

/-- The interval endpoints may be any two real numbers. -/
def AmbientDense (κ : Cardinal.{0}) (X : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b → #(X ∩ Ioo a b : Set ℝ) = κ

def IntervalBA (κ : Cardinal.{0}) : Prop :=
  κ ≤ 2 ^ ℵ₀ ∧ ∀ X Y : Set ℝ, AmbientDense κ X → AmbientDense κ Y → Nonempty (X ≃o Y)

variable {κ : Cardinal.{0}} {X : Set ℝ}

theorem AmbientDense.order (h : AmbientDense κ X) (inf : ℵ₀ ≤ κ) : DenseOrder κ X := by
  have point {a b : ℝ} (lt : a < b) : ∃ x : X, a < x.val ∧ x.val < b := by
    obtain ⟨⟨x,hx,l⟩⟩ := mk_ne_zero_iff.mp ((h a b lt).trans_ne (aleph0_pos.trans_le inf).ne')
    exact ⟨⟨x,hx⟩,l⟩
  refine ⟨?_,⟨?_⟩,⟨?_⟩,?_⟩
  · obtain ⟨x,_⟩ := point (zero_lt_one : (0 : ℝ) < 1)
    exact ⟨x⟩
  · intro x
    obtain ⟨a,l⟩ := exists_lt x.val
    obtain ⟨z,_,r⟩ := point l
    exact ⟨z,r⟩
  · intro x
    obtain ⟨b,l⟩ := exists_gt x.val
    obtain ⟨z,r,_⟩ := point l
    exact ⟨z,r⟩
  · intro a b l
    refine Eq.trans (mk_congr ?_) (h _ _ l)
    exact ⟨fun z => ⟨z.val.val,z.val.property,z.property⟩,
      fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩,fun _ => rfl,fun _ => rfl⟩

/-- An increasing map whose range meets every real interval. -/
theorem DenseOrder.spread (h : DenseOrder κ X) (inf : ℵ₀ ≤ κ) :
    ∃ f : X → ℝ, StrictMono f ∧ ∀ a b : ℝ, a < b → ∃ x, a < f x ∧ f x < b := by
  let : Nonempty X := h.1
  let : NoMinOrder X := h.2.1
  let : NoMaxOrder X := h.2.2.1
  let : DenselyOrdered X := ⟨by
    intro x y l
    obtain ⟨z⟩ := mk_ne_zero_iff.mp ((h.2.2.2 x y l).trans_ne (aleph0_pos.trans_le inf).ne')
    exact ⟨z.val,z.property⟩⟩
  obtain ⟨D,hD,d⟩ := TopologicalSpace.exists_countable_dense X
  have between {x y : X} (l : x < y) : ∃ z : D, x < z.val ∧ z.val < y := by
    obtain ⟨z,m,hz⟩ := d.exists_between l
    exact ⟨⟨z,m⟩,hz⟩
  have below (x : X) : ∃ z : D, z.val < x := by
    obtain ⟨y,l⟩ := exists_lt x
    obtain ⟨z,_,r⟩ := between l
    exact ⟨z,r⟩
  have above (x : X) : ∃ z : D, x < z.val := by
    obtain ⟨y,l⟩ := exists_gt x
    obtain ⟨z,r,_⟩ := between l
    exact ⟨z,r⟩
  let : Countable D := hD.to_subtype
  let : Nonempty D := (below (Classical.arbitrary X)).nonempty
  let : NoMinOrder D := ⟨fun x => below x.val⟩
  let : NoMaxOrder D := ⟨fun x => above x.val⟩
  let : DenselyOrdered D := ⟨fun _ _ l => between l⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense D ℚ
  let cut (x : X) : Set ℝ := {r | ∃ z : D, z.val < x ∧ r = (e z : ℝ)}
  let f (x : X) := sSup (cut x)
  have inhabited (x : X) : (cut x).Nonempty := by
    obtain ⟨z,l⟩ := below x
    exact ⟨_,z,l,rfl⟩
  have bound {x : X} {z : D} (l : x < z.val) : (e z : ℝ) ∈ upperBounds (cut x) := by
    rintro _ ⟨w,hw,rfl⟩
    exact (Rat.cast_lt.mpr (e.strictMono (show w < z from hw.trans l))).le
  have left {x : X} {z : D} (l : z.val < x) : (e z : ℝ) ≤ f x := by
    obtain ⟨w,r⟩ := above x
    exact le_csSup ⟨_,bound r⟩ ⟨z,l,rfl⟩
  have right {x : X} {z : D} (l : x < z.val) : f x ≤ (e z : ℝ) :=
    csSup_le (inhabited x) fun _ hr => bound l hr
  refine ⟨f,?_,?_⟩
  · intro x y l
    obtain ⟨z,hz,zy⟩ := between l
    obtain ⟨w,zw,wy⟩ := between zy
    exact (right hz).trans_lt ((Rat.cast_lt.mpr (e.strictMono (show z < w from zw))).trans_le
      (left wy))
  · intro a b l
    obtain ⟨r,ar,rb⟩ := exists_rat_btwn l
    obtain ⟨s,rs,sb⟩ := exists_rat_btwn rb
    obtain ⟨z,rfl⟩ := e.surjective r
    obtain ⟨w,rfl⟩ := e.surjective s
    have zw : z.val < w.val := e.lt_iff_lt.mp (Rat.cast_lt.mp rs)
    obtain ⟨x,lx,rx⟩ := exists_between zw
    exact ⟨x,ar.trans_le (left lx), (right rx).trans_lt sb⟩

theorem DenseOrder.copy (h : DenseOrder κ X) (inf : ℵ₀ ≤ κ) :
    ∃ Y : Set ℝ, AmbientDense κ Y ∧ Nonempty (X ≃o Y) := by
  obtain ⟨f,mono,full⟩ := h.spread inf
  refine ⟨range f,?_,⟨StrictMono.orderIso f mono⟩⟩
  intro a b l
  obtain ⟨x,ax,xb⟩ := full a b l
  obtain ⟨y,xy,yb⟩ := full (f x) b xb
  have small := (mk_le_mk_of_subset (inter_subset_left (s := range f) (t := Ioo a b))).trans
    (mk_range_le.trans_eq (h.card inf))
  refine le_antisymm small ?_
  let g : Ioo x y → ↥(range f ∩ Ioo a b) := fun z =>
    ⟨f z.val,⟨z.val,rfl⟩,ax.trans (mono z.property.1),(mono z.property.2).trans yb⟩
  exact (h.2.2.2 x y (mono.lt_iff_lt.mp xy)).symm.trans_le
    (mk_le_of_injective (f := g) fun _ _ he => Subtype.ext (mono.injective (congrArg Subtype.val he)))

theorem intervalBA_iff (inf : ℵ₀ ≤ κ) : IntervalBA κ ↔ BA κ := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun _ _ hx hy => ?_⟩
    obtain ⟨U,u,⟨e⟩⟩ := hx.copy inf
    obtain ⟨V,v,⟨d⟩⟩ := hy.copy inf
    obtain ⟨i⟩ := h U V u v
    exact ⟨(e.trans i).trans d.symm⟩
  · rintro ⟨c,h⟩
    exact ⟨c,fun X Y hx hy => h X Y (hx.order inf) (hy.order inf)⟩

theorem Calibration.realIntervals :
    Internal.Solves Prop (ℵ_ 2) ↔ IntervalBA (ℵ_ 2) :=
  Calibration.omegaTwo.trans (intervalBA_iff (aleph0_le_aleph _)).symm

end BAOmega2
