module

public import Mathlib.Data.Finset.Max
public import NoAronszajn.BooleanModels.NoNewSubsets
public import BAOmega2.Bounds

@[expose] public section

/-! # Small unions, Δ-systems and finite supports -/

noncomputable section
open scoped Classical
universe u v

namespace BAOmega2
section
open Set Cardinal Function
variable {X : Type u} {I : Type v}

theorem max_on {Y : Type*} [LinearOrder Y] {t : Set X}
    (fin : t.Finite) (ne : t.Nonempty) (f : X → Y) :
    ∃ x ∈ t, ∀ y ∈ t, f y ≤ f x := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨z, hz, h⟩ := fin.toFinset.exists_max_image f ⟨x, fin.mem_toFinset.mpr hx⟩
  exact ⟨z, fin.mem_toFinset.mp hz, fun y hy => h _ (fin.mem_toFinset.mpr hy)⟩
end

section
open Set Cardinal Order
variable {X Y I : Type u} {c : Cardinal.{u}}

theorem smallUnion (hc : ℵ₀ ≤ c) {A : Set X} (ha : #A ≤ c) (s : X → Set Y)
    (hs : ∀ a ∈ A, #(s a) ≤ c) : #(⋃ a ∈ A, s a) ≤ c :=
  (mk_biUnion_le s A).trans ((mul_le_mul' ha (ciSup_le' fun a : A => hs a a.property)).trans
    (mul_eq_self hc).le)

theorem smallCountableUnion (hc : ℵ₀ ≤ c) {A : Set X} (ha : A.Countable)
    (s : X → Set Y) (hs : ∀ a ∈ A, #(s a) ≤ c) : #(⋃ a ∈ A, s a) ≤ c :=
  smallUnion hc ((mk_le_aleph0_iff.mpr ha.to_subtype).trans hc) s hs

theorem below_cof [LinearOrder I] {A : Set I} (ha : #A < cof I) :
    ∃ i, ∀ j ∈ A, j < i :=
  not_isCofinal_iff.mp fun h => ha.not_ge (cof_le h)

theorem above_range [LinearOrder I] (h : #X < cof I) (a : X → I) :
    ∃ i, ∀ x, a x < i := by
  obtain ⟨i, hi⟩ := below_cof (mk_range_le.trans_lt h : #(range a) < cof I)
  exact ⟨i, fun x => hi _ (mem_range_self _)⟩
end

open Set Cardinal Function
variable {X : Type u} {Y : Type u} {κ : Cardinal.{u}}

namespace Delta
/-- The index set formulation allows repeated members of the family. -/
def system (s : X → Set Y) (r : Set Y) (I : Set X) : Prop :=
  (∀ i ∈ I, r ⊆ s i) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → s i ∩ s j = r

theorem maximal (s : X → Set Y) (r : Set Y) :
    ∃ I, Maximal (system s r) I := by
  apply zorn_subset {I | system s r I}
  intro c hc hchain
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun I hI => subset_sUnion_of_mem hI⟩
  · rintro i ⟨I, hI, hi⟩
    exact (hc hI).1 _ hi
  · rintro i ⟨I, hI, hi⟩ j ⟨J, hJ, hj⟩ hne
    obtain ⟨K, hK, hIK, hJK⟩ := hchain.directedOn I hI J hJ
    exact (hc hK).2 _ (hIK hi) _ (hJK hj) hne

def roots (A : Set Y) := {r | r ⊆ A ∧ r.Countable}

/-- The exponent hypothesis counts all candidate roots. -/
theorem roots_count (hi : ℵ_ 1 ≤ κ) (seq : κ ^ ℵ₀ = κ) {A : Set Y} (hA : #A ≤ κ) :
    #(roots A) ≤ κ := by
  unfold roots
  simp only [← le_aleph0_iff_set_countable]
  exact (mk_bounded_subset_le A ℵ₀).trans
    ((power_le_power_right (max_le hA ((aleph0_le_aleph 1).trans hi))).trans_eq seq)

def support (s : X → Set Y) (I : Set X) := ⋃ i ∈ I, s i

/-- If all the chosen indices belong to M and x meets the support of M
in exactly the root, maximality forces x itself to be in M. -/
theorem mem_of_maximal {s : X → Set Y} {M I : Set X} {x : X}
    (h : Maximal (system s (s x ∩ support s M)) I) (hI : I ⊆ M) : x ∈ M := by
  have cross (j : X) (hj : j ∈ I) : s x ∩ s j = s x ∩ support s M :=
    subset_antisymm (inter_subset_inter_right _ (subset_biUnion_of_mem (hI hj)))
      (subset_inter inter_subset_left (h.prop.1 j hj))
  have ha : system s (s x ∩ support s M) (insert x I) := by
    constructor
    · rintro i (rfl | hi)
      · exact inter_subset_left
      · exact h.prop.1 i hi
    · rintro i (rfl | hi) j (rfl | hj) hne
      · exact (hne rfl).elim
      · exact cross _ hj
      · rw [inter_comm]
        exact cross _ hi
      · exact h.prop.2 i hi j hj hne
  exact hI (h.le_of_ge ha (subset_insert _ _) (mem_insert _ _))

end Delta

theorem Ranks.small_many {A E : Type u} (reg : κ.IsRegular) {f : A → Set E}
    (size : #A < κ) (few : ∀ a, #(f a) < κ) : #(⋃ a, f a) < κ :=
  (card_iUnion_lt_iff_forall_of_isRegular reg size).mpr few

namespace Network
open Order TreeProperty TreeProperty.Posets TreeProperty.BV
variable {μ θ : Cardinal.{u}}

def candidates (μ : Cardinal.{u}) (A : Set Y) := {b | b ⊆ A ∧ #b < μ}

theorem small_biUnion (reg : κ.IsRegular) {s : X → Set Y} {A : Set X}
    (h : #A < κ) (hs : ∀ i ∈ A, #(s i) < κ) :
    #(⋃ i ∈ A, s i) < κ :=
  (card_biUnion_lt_iff_forall_of_isRegular (t := fun i _ => s i) reg h).mpr hs

theorem accumulate (reg : θ.IsRegular) (sm : μ.IsRegular) (lt : μ < θ)
    (s : X → Set Y) (size : ∀ i, #(s i) < μ)
    (few : ∀ t : Set Y, #t < θ → #(candidates μ t) < θ)
    (J : Set Y → Set X) (low : ∀ a : Set Y, #a < μ → #(J a) < θ) :
    ∃ M : Set X, #M < θ ∧ ∀ r ∈ candidates μ (Delta.support s M), J r ⊆ M := by
  let F (A : Set X) := ⋃ r ∈ candidates μ (Delta.support s A), J r
  have small (A : Set X) (h : #A < θ) : #(F A) < θ :=
    small_biUnion reg (few _ (small_biUnion reg h fun i _ => (size i).trans lt))
      fun r e => low r e.2
  let step (a : Idx μ) (f : ∀ b, b < a → Set X) :=
    F (⋃ b : Iio a, f b b.property)
  let K : Idx μ → Set X := wellFounded_lt.fix (C := fun _ => Set X) step
  have eq (a : Idx μ) : K a = F (⋃ b : Iio a, K b) := wellFounded_lt.fix_eq step a
  have tiny (a) : #(K a) < θ := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rw [eq]
      exact small _ (Ranks.small_many reg ((mk_predecessors_lt _ _).trans lt)
        fun b => ih b b.property)
  refine ⟨⋃ a, K a,Ranks.small_many reg ((mk_ord_toType _).trans_lt lt) tiny,?_⟩
  rintro r ⟨h,sz⟩ x m
  have get (y : r) : ∃ a i, i ∈ K a ∧ y.val ∈ s i := by
    obtain ⟨i,t,u⟩ := mem_iUnion₂.mp (h y.property)
    obtain ⟨a,l⟩ := mem_iUnion.mp t
    exact ⟨a,i,l,u⟩
  choose a i ha hi using get
  obtain ⟨b,hb⟩ := exists_strict_bound sm sz a
  refine mem_iUnion.mpr ⟨b,?_⟩
  rw [eq]
  exact mem_iUnion₂.mpr ⟨r,⟨fun y e => mem_iUnion₂.mpr
    ⟨_,mem_iUnion.mpr ⟨⟨_,hb ⟨y,e⟩⟩,ha ⟨y,e⟩⟩,hi ⟨y,e⟩⟩,sz⟩,m⟩

theorem delta (reg : θ.IsRegular) (sm : μ.IsRegular) (lt : μ < θ)
    (s : X → Set Y) (size : ∀ i, #(s i) < μ) (card : #X = θ)
    (few : ∀ t : Set Y, #t < θ → #(candidates μ t) < θ) :
    ∃ (ix : X ↪ X) (root : Set Y), #root < μ ∧ (∀ x, root ⊆ s (ix x)) ∧
      ∀ x y, x ≠ y → s (ix x) ∩ s (ix y) = root := by
  choose J hJ using Delta.maximal s
  by_cases big : ∃ r : Set Y, #r < μ ∧ #X ≤ #(J r)
  · obtain ⟨r,h,hbig⟩ := big
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hbig
    let d : X ↪ X := e.trans (Embedding.subtype _)
    exact ⟨d,r,h,fun x => (hJ r).prop.1 _ (e x).property,fun x y l =>
      (hJ r).prop.2 _ (e x).property _ (e y).property (d.injective.ne l)⟩
  have small (r : Set Y) (h : #r < μ) : #(J r) < θ :=
    (lt_of_not_ge fun e => big ⟨r,h,e⟩).trans_eq card
  obtain ⟨M,hM,closed⟩ := accumulate reg sm lt s size few J small
  have all (x : X) : x ∈ M :=
    Delta.mem_of_maximal (hJ _) (closed _ ⟨inter_subset_right,
      (mk_le_mk_of_subset inter_subset_left).trans_lt (size x)⟩)
  rw [eq_univ_of_forall all,mk_univ,card] at hM
  exact (lt_irrefl _ hM).elim

end Network

/-- The countable and inaccessible cases use the same root argument. -/
theorem delta_succ (hi : ℵ_ 1 ≤ κ) (seq : κ ^ ℵ₀ = κ) (hX : #X = Order.succ κ)
    (s : X → Set Y) (hs : ∀ x, (s x).Countable) :
    ∃ (ix : X ↪ X) (root : Set Y), root.Countable ∧ (∀ x, root ⊆ s (ix x)) ∧
      ∀ x y, x ≠ y → s (ix x) ∩ s (ix y) = root := by
  have inf := (aleph0_le_aleph 1).trans hi
  have card (a : Set Y) : #a < ℵ_ 1 ↔ a.Countable :=
    lt_aleph_one_iff.trans le_aleph0_iff_set_countable
  obtain ⟨e,r,k,t⟩ := Network.delta (isRegular_succ inf) isRegular_aleph_one
    (hi.trans_lt (Order.lt_succ _)) s (fun x => (card _).mpr (hs x)) hX (by
      intro A h
      refine Order.lt_succ_iff.mpr ((mk_le_mk_of_subset ?_).trans
        (Delta.roots_count hi seq (Order.lt_succ_iff.mp h)))
      exact fun r a => ⟨a.1,(card _).mp a.2⟩)
  exact ⟨e,r,(card _).mp k,t⟩

end BAOmega2

namespace BAOmega2.Iteration
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I E : Type u} [LinearOrder I]

def col (s : Set (I × E)) (i : I) := {e | (i,e) ∈ s}
def before (s : Set (I × E)) (i : I) := {a ∈ s | a.1 < i}

variable {s t : Set (I × E)} {i j : I}

omit [LinearOrder I] in
theorem col_mono (i : I) (h : s ⊆ t) : col s i ⊆ col t i := fun _ k => h k
theorem before_mono (i : I) (h : s ⊆ t) : before s i ⊆ before t i := fun _ k => ⟨h k.1,k.2⟩
omit [LinearOrder I] in
theorem col_empty (h : i ∉ Prod.fst '' s) : col s i = ∅ :=
  eq_empty_of_forall_notMem fun e he => h ⟨(i,e),he,rfl⟩

omit [LinearOrder I] in
theorem col_finite (h : s.Finite) (i : I) : (col s i).Finite :=
  (h.preimage (f := Prod.mk i) (by intro a _ b _ h; exact (Prod.mk.inj h).2))

variable {κ : Cardinal.{u}} {P X Y B : Type u} [Preorder P] [CompleteBooleanAlgebra B]

theorem product_le (inf : ℵ₀ ≤ κ) (hx : #X ≤ κ) (hy : #Y ≤ κ) : #(X × Y) ≤ κ := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' hx hy).trans_eq (mul_eq_self inf)

theorem plus_one (inf : ℵ₀ ≤ κ) (hx : #X ≤ κ) : #(Option X) ≤ κ := by
  rw [mk_option]
  exact (add_le_add_left hx 1).trans_eq
    (Cardinal.add_eq_left inf (one_le_aleph0.trans inf))

theorem finite_size (inf : ℵ₀ ≤ κ) (hx : #X ≤ κ) : #(Finset X) ≤ κ := by
  have : Infinite (Idx κ) := aleph0_le_mk_iff.mp (inf.trans_eq (mk_ord_toType κ).symm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hx.trans_eq (mk_ord_toType κ).symm)
  exact (mk_le_of_injective (Finset.map_injective e)).trans_eq
    ((mk_finset_of_infinite _).trans (mk_ord_toType _))

end BAOmega2.Iteration
