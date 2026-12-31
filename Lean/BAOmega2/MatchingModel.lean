module

public import BAOmega2.Diagonal
public import BAOmega2.Rows

@[expose] public section

/-! # The matching inequality as a sentence of the countable model -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Internal
open NoAronszajn TreeProperty TreeProperty.BV Cardinal Order

section
variable {M : Type*} (E : M → M → Prop)

/-- The i-th prediction. Only triples with i,x,y in k will be read. -/
def Predict (F i x y : M) := ∃ f, Rel E F i f ∧ Rel E f x y

def Predictions (k F : M) :=
  ∀ i, E i k → ∀ x, E x k → ∀ y, E y k → ∀ z, E z k →
    Predict E F i x y → Predict E F i x z → y = z

def Exception (k F g i x : M) :=
  E x k ∧ ∃ y, E y k ∧ Predict E F i x y ∧ Rel E g x y

/-- Every family of k partial functions on k admits an injection
on k which agrees with each member at only countably many arguments.
The enumeration of each exceptional set is internal to the model. -/
def NMAt (w k : M) :=
  ∀ F, Predictions E k F → ∃ g, Injection E k g ∧
    ∀ i, E i k → SizeAtMost E w (Exception E k F g i)

/-- The matching inequality at the model's second uncountable cardinal. -/
def NM := ∃ w a k, IsOmega E w ∧ Next E w a ∧ Next E a k ∧ NMAt E w k
end

section
open OneFormula

section
variable {M N : Type*} {E : M → M → Prop} {D : N → N → Prop} {n : ℕ}

theorem predictions_formula (k F : Fin n) : OneFormula D E n
    (fun v => Predictions D (v k) (v F))
    (fun v => Predictions E (v k) (v F)) := by
  one_formula [rel _ _ _]

theorem exception_formula (k F g i x : Fin n) : OneFormula D E n
    (fun v => Exception D (v k) (v F) (v g) (v i) (v x))
    (fun v => Exception E (v k) (v F) (v g) (v i) (v x)) := by
  one_formula [rel _ _ _]

theorem nm_formula (w k : Fin n) : OneFormula D E n
    (fun v => NMAt D (v w) (v k))
    (fun v => NMAt E (v w) (v k)) := by
  one_formula [predictions_formula _ _,isFunction _ _ _,rel _ _ _,exception_formula _ _ _ _ _]

theorem nm_sentence (D : N → N → Prop) (E : M → M → Prop) :
    OneFormula D E 0 (fun _ => NM D) (fun _ => NM E) := by
  one_formula [isOrdinal _,injects _ _,nm_formula _ _]
end

theorem extract_matching {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial B]
    {T a k : Cardinal.{u}} [IsHeight T B] (ha : a < T) (hk : k < T)
    (g₁ : Gap B ℵ₀ a) (g₂ : Gap B a k)
    (matching : ∀ U : Ultra B, NMAt Mem (ordIn T U (ℵ₀ : Cardinal.{u}).ord)
      (ordIn T U k.ord)) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧ NM (InSet A) := by
  obtain ⟨U, N, f, ct, wf, el⟩ := wellFounded_submodel T B
  have h : NM (Mem (κ := T) (U := U)) :=
    ⟨_,_,_,isOmega_ordIn,g₁.next (IsHeight.large (B := B)) ha U,g₂.next ha hk U,matching U⟩
  obtain ⟨z,proof⟩ := elementary_sentence (nm_sentence _ _) (model_zfc T U) h f el
  exact collapse_sentence (P := NM) (Q := NM) nm_sentence z proof wf
end

open Agreement
variable {B : Type u} [CompleteBooleanAlgebra B] {T : Cardinal.{u}} [ht : IsHeight T B]
  {k : Cardinal.{u}} {U : Ultra B} {p : B}

theorem inj_graph (hk : k < T) {g : Matrix B k} (total : Total g)
    (one : IsSingleValued g) (inj : IsSingleValued (flip g)) :
    Injection Mem (ordIn T U k.ord) (obj U (graphName T g)) := by
  have small := matrix_small ht.large.le hk hk
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e he
    apply forall_family small _ he
    rintro ⟨x,y⟩ V _
    exact ⟨_,_,point_mem hk x,point_mem hk y,isPair_ordered _ _⟩
  · intro z hz
    apply on_points hk _ hz
    intro x V
    refine by_cases_iSup (S := fun W =>
      ∃! y, Rel Mem (obj W (graphName T g)) (point T W x) y) ?_
        (V.up (total x).ge V.top_mem) (by has_value)
    intro y W hy
    refine ⟨point T W y,(matrix_entry hk hk g x y).mpr hy,?_⟩
    intro t ht'
    refine forall_pairs (S := fun W z t => g x y ∈ W → z = point T W x → t = point T W y)
      small ?_ ht' (by has_value) hy rfl
    rintro ⟨i,j⟩ A h v eq
    obtain rfl := point_injective (U := A) hk (show point T A i = _ from eq)
    apply congrArg (point T A)
    exact by_contra fun ne =>
      Ultra.bot_notMem (A.up (one i j y ne).le (Ultra.inf_mem.mpr ⟨h,v⟩))
  · intro a b c m
    revert b
    apply forall_pairs small _ m
    rintro ⟨x,y⟩ V hy b hb
    refine forall_pairs (S := fun W b t => g x y ∈ W → t = point T W y → point T W x = b)
      small ?_ hb (by has_value) hy rfl
    rintro ⟨i,j⟩ A h v eq
    obtain rfl := point_injective (U := A) hk (show point T A j = _ from eq)
    apply congrArg (point T A)
    exact by_contra fun ne =>
      Ultra.bot_notMem (A.up (inj j x i ne).le (Ultra.inf_mem.mpr ⟨v,h⟩))

section
variable (k : Cardinal.{u}) (F : Names T B)

def valid := val (fun V => Predictions Mem (ordIn T V k.ord) (obj V F))

theorem valid_iff :
    valid k F ∈ U ↔ Predictions Mem (ordIn T U k.ord) (obj U F) := by
  have v : HasValue fun V => Predictions Mem (ordIn T V k.ord) (obj V F) := by has_value
  exact v.val_mem

/-- Outside the value of validity the matrices are empty. -/
def predMatrix (i x y : Idx k) := valid k F ⊓ val (fun V =>
  Predict Mem (obj V F) (point T V i) (point T V x) (point T V y))

theorem predMatrix_iff (i x y : Idx k) :
    predMatrix k F i x y ∈ U ↔ valid k F ∈ U ∧
      Predict Mem (obj U F) (point T U i) (point T U x) (point T U y) := by
  have v : HasValue fun V =>
      Predict Mem (obj V F) (point T V i) (point T V x) (point T V y) := by has_value
  rw [predMatrix,Ultra.inf_mem,v.val_mem]

theorem predMatrix_single (hk : k < T) (i : Idx k) : IsSingleValued (predMatrix k F i) := by
  intro x y z ne
  by_contra pos
  obtain ⟨V,hV⟩ := Ultra.exists_mem pos
  obtain ⟨hy,hz⟩ := Ultra.inf_mem.mp hV
  obtain ⟨ok,fy⟩ := (predMatrix_iff k F i x y).mp hy
  have fz := ((predMatrix_iff k F i x z).mp hz).2
  exact ne (point_injective (U := V) hk ((valid_iff k F).mp ok _ (point_mem hk i)
    _ (point_mem hk x) _ (point_mem hk y) _ (point_mem hk z) fy fz))

theorem exception_at (hk : k < T) (g : Matrix B k) (i x : Idx k) (ok : valid k F ∈ U)
    (m : Exception Mem (ordIn T U k.ord) (obj U F) (obj U (graphName T g))
      (point T U i) (point T U x)) : agree (predMatrix k F i) g x ∈ U := by
  obtain ⟨_,y,hy,h⟩ := m
  revert ok h
  apply on_points hk _ hy
  rintro z V v ⟨h,hg⟩
  exact V.up (le_iSup _ z) (Ultra.inf_mem.mpr
    ⟨(predMatrix_iff k F i x z).mpr ⟨v,h⟩,(matrix_entry hk hk g x z).mp hg⟩)
end

variable {F : Names T B} {g : Matrix B k}

theorem count_exception (hk : k < T) (i : Idx k) (small : Small (agree (predMatrix k F i) g))
    (ok : valid k F ∈ U) :
    SizeAtMost Mem (omega T U) (Exception Mem (ordIn T U k.ord) (obj U F)
      (obj U (graphName T g)) (point T U i)) := by
  refine by_dense (S := fun V => SizeAtMost Mem (omega T V)
    (Exception Mem (ordIn T V k.ord) (obj V F) (obj V (graphName T g))
      (point T V i))) (by has_value) ?_ ok
  intro q l ne
  obtain ⟨r,h,n,c⟩ := small q ne
  let C := support r (agree (predMatrix k F i) g)
  have ct : #C ≤ ℵ₀ := mk_le_aleph0_iff.mpr c.to_subtype
  have onto : ontoVal B (Idx ℵ₀) C = ⊤ := ontoVal_of_le (by simpa [Idx] using ct)
  let names (x : C) : Names T B := check x.val
  have size := ct.trans_lt ht.large
  refine ⟨r,h,n,fun V hr => (size_of_onto (ord_lt_ord.mpr ht.large) size names
    (V.up onto.ge V.top_mem)).mono ?_⟩
  intro z ez
  have hz := ez.1
  revert hr ez
  apply on_points hk _ hz
  intro x W hw ex
  have m := exception_at k F hk g i x (W.up (h.trans l) hw) ex
  have xmem : x ∈ C := fun eq =>
    Ultra.bot_notMem (W.up eq.le (Ultra.inf_mem.mpr ⟨hw,m⟩))
  exact mem_family size (f := names) (w := ⊤) ⟨x,xmem⟩ W.top_mem

theorem nm_at (hk : k < T) (avoid : Avoids B k) (U : Ultra B) :
    NMAt Mem (omega T U) (ordIn T U k.ord) := by
  intro F ok
  obtain ⟨F,rfl⟩ := obj_surjective F
  obtain ⟨g,tot,sv,inj,small⟩ := avoid _ (predMatrix_single k F hk)
  refine ⟨_,inj_graph hk tot sv inj,?_⟩
  intro i hi
  have h := (valid_iff k F).mpr ok
  clear ok
  revert h
  apply on_points hk _ hi
  exact fun j _ v => count_exception hk j (small j) v

theorem nm_model [Nontrivial B] {a : Cardinal.{u}} (ha : a < T) (hk : k < T)
    (g₁ : Gap B ℵ₀ a) (g₂ : Gap B a k) (avoid : Avoids B k) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧ NM (InSet A) :=
  extract_matching ha hk g₁ g₂ (nm_at hk avoid)

end BAOmega2.Internal

namespace BAOmega2.Diagonal
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
open NoAronszajn Internal
variable {D : Supply κ I K} {L : Labels D G} [WellFoundedLT I] {μ θ : Cardinal.{u}}

omit [LinearOrder I] [WellFoundedLT I] in
theorem size (L : Labels D G) (inf : ℵ₀ ≤ κ) (pow : μ ^ κ = μ)
    (hk : #K ≤ μ) (hi : #I ≤ μ) (le : κ ≤ μ) (hg : #G ≤ μ) :
    #(Cond L) ≤ μ := by
  have inj : Injective (fun p : Cond L => p.val) := by
    rintro ⟨p⟩ ⟨q⟩ h
    exact congrArg Cond.mk h
  exact (mk_le_of_injective inj).trans (state_size inf pow hk hi le hg)

end BAOmega2.Diagonal
