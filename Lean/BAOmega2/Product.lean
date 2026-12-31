module

public import BAOmega2.Over

@[expose] public section

/-! # Localization over a closed factor and preservation of matching -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Schedule
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Boolean Over
variable {κ μ : Cardinal.{u}} {C P X Y I : Type u} [Preorder C] [Preorder P]

section
variable {B : Type u} [CompleteBooleanAlgebra B] {b s t v : B}

def On (b s t : B) := b ⊓ s = b ⊓ t

namespace On
theorem self (b s : B) : On b s s := rfl

theorem symm (h : On b s t) : On b t s := Eq.symm h

theorem trans (h : On b s t) (m : On b t v) : On b s v := Eq.trans h m

theorem le (h : On b s t) : b ⊓ s ≤ t := (Eq.le h).trans inf_le_right

theorem iff (h : On b s t) (l : v ≤ b) : v ≤ s ↔ v ≤ t :=
  ⟨fun e => (le_inf l e).trans h.le,fun e => (le_inf l e).trans h.symm.le⟩

theorem test (h : ∀ v ≤ b, v ≤ s ↔ v ≤ t) : On b s t :=
  le_antisymm (le_inf inf_le_left ((h _ inf_le_left).mp inf_le_right))
    (le_inf inf_le_left ((h _ inf_le_left).mpr inf_le_right))

theorem below (h : On b s t) (l : v ≤ b) : On v s t :=
  test fun _ e => h.iff (e.trans l)

theorem meet {x y : B} (h : On b s t) (e : On b x y) : On b (s ⊓ x) (t ⊓ y) :=
  test fun _ l => by rw [le_inf_iff,le_inf_iff,h.iff l,e.iff l]

theorem join {x y : B} (h : On b s t) (e : On b x y) : On b (s ⊔ x) (t ⊔ y) := by
  unfold On at *
  rw [inf_sup_left,inf_sup_left,h,e]

theorem sup {J : Sort*} {f g : J → B} (h : ∀ i, On b (f i) (g i)) :
    On b (⨆ i, f i) (⨆ i, g i) := by
  unfold On
  rw [inf_iSup_eq,inf_iSup_eq]
  exact iSup_congr h

theorem inf {J : Sort*} {f g : J → B} (h : ∀ i, On b (f i) (g i)) :
    On b (⨅ i, f i) (⨅ i, g i) :=
  test fun _ l => by simp only [le_iInf_iff,fun i => (h i).iff l]

theorem compl (h : On b s t) : On b sᶜ tᶜ := by
  apply test
  intro v l
  rw [le_compl_iff_disjoint_right,le_compl_iff_disjoint_right,disjoint_iff,disjoint_iff]
  exact iff_of_eq (congrArg (· = ⊥) (show v ⊓ s = v ⊓ t from h.below l))

theorem logic {x y : B} (h : On b s t) (e : On b x y) :
    On b (bihimp s x) (bihimp t y) := by
  apply test
  intro v l
  rw [le_bihimp_iff,le_bihimp_iff]
  have a := h.below l
  have d := e.below l
  unfold On at a d
  rw [inf_comm s,inf_comm x,inf_comm t,inf_comm y,a,d,h.iff (inf_le_left.trans l),
    e.iff (inf_le_left.trans l)]

end On
end

namespace Product
variable {c d : C} {p q : P}

def left (C P : Type u) [Preorder C] [Preorder P] : Projection (C × P) C where
  toFun := Prod.fst
  mono _ _ h := h.1
  lift z c l := ⟨(c,z.2),⟨l,le_rfl⟩,le_rfl⟩

def right (C P : Type u) [Preorder C] [Preorder P] : Projection (C × P) P where
  toFun := Prod.snd
  mono _ _ h := h.2
  lift z p l := ⟨(z.1,p),⟨le_rfl,l⟩,le_rfl⟩

def push (C : Type u) [Preorder C] {P : Type u} [Preorder P] :
    CompleteLatticeHom (RegularCompletion P) (RegularCompletion (C × P)) :=
  inducedHom (right C P) valB valB

def region (P : Type u) [Preorder P] (c : C) : RegularCompletion (C × P) :=
  inducedHom (left C P) valB valB (valB c)

theorem left_le (c : C) (p : P) : valB (c,p) ≤ region P c :=
  (le_inducedHom_iff (left C P) valB valB _ _).mpr le_rfl

theorem right_iff (c : C) (p : P) (b : RegularCompletion P) :
    valB (c,p) ≤ push C b ↔ valB p ≤ b :=
  le_inducedHom_iff (right C P) valB valB _ _

theorem below {b : RegularCompletion (C × P)}
    (h : ∀ d ≤ c, ∀ p, valB (d,p) ≤ b) : region P c ≤ b := by
  apply valB.le_of_forall_le_imp_le
  intro z m
  have a : valB z.1 ≤ valB c := (le_inducedHom_iff (left C P) valB valB _ _).mp m
  apply valB.le_of_forall_le_exists_le
  intro w l
  obtain ⟨d,u,k⟩ := valB.inf_ne_bot_iff.mp (valB.inf_ne_bot_of_le ((valB.monotone' l.1).trans a))
  exact ⟨(d,w.2),⟨u,le_rfl⟩,h d k w.2⟩

theorem detects (c : C) {b : RegularCompletion P} (h : region P c ⊓ push C b = ⊥) : b = ⊥ := by
  by_contra n
  obtain ⟨p,l⟩ := valB.exists_le n
  exact meet_pos (valB.ne_bot (c,p)) (left_le _ _) ((right_iff _ _ _).mpr l) h

theorem small {a : X → RegularCompletion P} (h : Agreement.Small a) (C : Type u) [Preorder C] :
    Agreement.Small (fun x => push C (a x)) := by
  intro t pos
  obtain ⟨⟨c,p⟩,l⟩ := valB.exists_le pos
  obtain ⟨b,m,n,f⟩ := h _ (valB.ne_bot p)
  obtain ⟨q,u,e⟩ := valB.exists_le_apply_le_of_le n m
  refine ⟨_,(valB.monotone' (show (c,q) ≤ (c,p) from ⟨le_rfl,u⟩)).trans l,valB.ne_bot _,f.mono ?_⟩
  intro i d
  change b ⊓ a i ≠ ⊥
  intro k
  have v := ne_bot_of_le_ne_bot d (inf_le_inf_right _ ((right_iff c q _).mpr e))
  rw [← map_inf,k,map_bot] at v
  contradiction

theorem localize (inf : ℵ₀ ≤ κ) (cc : ChainCondition (succ κ) P)
    (cl : IsLtClosed (succ κ) C) (size : #X ≤ κ)
    (f : X → RegularCompletion (C × P)) (c : C) :
    ∃ d ≤ c, ∃ g : X → RegularCompletion P, ∀ x, On (region P d) (f x) (push C (g x)) := by
  let R (d : C) (p : P) (x : X) := valB (d,p) ≤ f x ∨ valB (d,p) ≤ (f x)ᶜ
  have mono : ∀ {q r p w x}, r ≤ q → w ≤ p → R q p x → R r w x := by
    intro q r p w x a b e
    exact e.imp (fun h => (valB.monotone' (show (r,w) ≤ (q,p) from ⟨a,b⟩)).trans h)
      (fun h => (valB.monotone' (show (r,w) ≤ (q,p) from ⟨a,b⟩)).trans h)
  have den (q) (_ : q ≤ c) (p) (x) : ∃ r ≤ q, ∃ w ≤ p, R r w x := by
    by_cases e : valB (q,p) ⊓ f x = ⊥
    · exact ⟨q,le_rfl,p,le_rfl,Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e))⟩
    obtain ⟨⟨r,w⟩,l,m⟩ := valB.exists_le_apply_le_of_inf_ne_bot e
    exact ⟨r,l.1,w,l.2,Or.inl m⟩
  obtain ⟨d,l,u⟩ := easton_lemma (isRegular_succ inf) cc cl
    (size.trans_lt (lt_succ _)) R mono c den
  let g (x) := event valB (fun p => valB (d,p) ≤ f x)
  have dec (x) (p) (h : R d p x) :
      On (valB (d,p)) (f x) (push C (g x)) := by
    rcases h with e|e
    · exact (inf_eq_left.mpr e).trans
        (inf_eq_left.mpr ((right_iff d p (g x)).mpr (event_of valB e))).symm
    have k : valB p ⊓ g x = ⊥ := by
      by_contra m
      obtain ⟨w,b,t⟩ := valB.exists_le_apply_le_of_inf_ne_bot m
      obtain ⟨v,s,r⟩ := (event_iff valB (fun p => valB (d,p) ≤ f x)
        (fun {j k} a h => (valB.monotone' (show (d,k) ≤ (d,j) from ⟨le_rfl,a⟩)).trans h) w).mp t _ le_rfl
      exact meet_pos (valB.ne_bot (d,v)) r
        ((valB.monotone' (show (d,v) ≤ (d,p) from ⟨le_rfl,s.trans b⟩)).trans e) inf_compl_eq_bot
    have j := (right_iff d p _).mpr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr k))
    rw [map_compl] at j
    exact (disjoint_iff.mp (le_compl_iff_disjoint_right.mp e)).trans
      (disjoint_iff.mp (le_compl_iff_disjoint_right.mp j)).symm
  refine ⟨d,l,g,fun x => ?_⟩
  have big : region P d ≤ ⨆ p : {p // R d p x}, valB (d,p.val) := by
    apply below
    intro r m p
    apply valB.le_of_forall_le_exists_le
    intro z e
    obtain ⟨w,v,k⟩ := u z.2 x
    exact ⟨(z.1,w),⟨le_rfl,v⟩,le_iSup_of_le ⟨w,k⟩ (valB.monotone' ⟨e.1.trans m,le_rfl⟩)⟩
  refine On.below (b := ⨆ p : {p // R d p x}, valB (d,p.val)) ?_ big
  unfold On
  rw [iSup_inf_eq,iSup_inf_eq]
  exact iSup_congr fun p => dec x _ p.property

theorem by_regions {b : RegularCompletion (C × P)}
    (h : ∀ c, ∃ d ≤ c, region P d ≤ b) : ⊤ ≤ b := by
  apply valB.le_of_forall_le_imp_le
  intro z _
  apply valB.le_of_forall_le_exists_le
  intro w _
  obtain ⟨d,l,m⟩ := h w.1
  exact ⟨(d,w.2),⟨l,le_rfl⟩,(left_le _ _).trans m⟩

theorem single {f : X → Y → RegularCompletion (C × P)} {g : X → Y → RegularCompletion P}
    (h : IsSingleValued f) (e : ∀ x y, On (region P c) (f x y) (push C (g x y))) :
    IsSingleValued g := by
  intro x y z ne
  apply detects c
  rw [map_inf]
  have eq := (e x y).meet (e x z)
  unfold On at eq
  rw [← eq,h x y z ne,inf_bot_eq]

variable (inf : ℵ₀ ≤ κ) (cc : ChainCondition (succ κ) P) (cl : IsLtClosed (succ κ) C)
include inf cc cl

theorem preserves (le : μ ≤ κ) (pres : PreservesRegular (RegularCompletion P) μ) :
    PreservesRegular (RegularCompletion (C × P)) μ := by
  intro I m f h
  have z : #(I × Idx μ) ≤ κ := Iteration.product_le inf (m.le.trans le) ((mk_ord_toType μ).le.trans le)
  apply top_unique
  apply by_regions
  intro c
  obtain ⟨d,l,g,e⟩ := localize inf cc cl z (fun x => f x.1 x.2) c
  let G i y := g (i,y)
  have eq (i y) : On (region P d) (f i y) (push C (G i y)) := e (i,y)
  have b : (⨆ x, belowValue G x) = ⊤ := pres I m G (single h eq)
  have t : On (region P d) (⨆ x, belowValue f x) (push C (⨆ x, belowValue G x)) := by
    simp only [belowValue,map_iSup,map_iInf,map_compl]
    exact On.sup fun _ => On.inf fun i => On.inf fun y => On.inf fun _ => (eq i y).compl
  rw [b,map_top] at t
  exact ⟨d,l,(t.iff le_rfl).mpr le_top⟩

end Product

section
variable {B : Type u} [CompleteBooleanAlgebra B] {b s t v : B}
open Agreement

def SolutionAt (f : Idx κ → Matrix B κ) (g : Matrix B κ) (b : B) :=
  Total g ∧ IsSingleValued g ∧ IsSingleValued (flip g) ∧
    ∀ i, Agreement.Small (fun x => b ⊓ agree (f i) g x)

theorem mix {f : Idx κ → Matrix B κ}
    (h : ∀ b : B, b ≠ ⊥ → ∃ d ≤ b, d ≠ ⊥ ∧ ∃ g, SolutionAt f g d) :
    ∃ g : Matrix B κ, Total g ∧ IsSingleValued g ∧ IsSingleValued (flip g) ∧
      ∀ i, Agreement.Small (agree (f i) g) := by
  let A := {d : B // ∃ g, SolutionAt f g d}
  choose g hg using fun d : A => d.property
  obtain ⟨u,l,e,pair⟩ := exists_disjoint_refinement (fun d : A => d.val)
  have top : (⊤ : B) ≤ ⨆ d, u d := by
    rw [e]
    refine by_refinement fun b _ n => ?_
    obtain ⟨d,r,m,a⟩ := h b n
    exact ⟨_,r,m,le_iSup (fun d : A => d.val) ⟨d,a⟩⟩
  let G x y := ⨆ d, u d ⊓ g d x y
  have local_eq (d : A) (x y) : On (u d) (G x y) (g d x y) := by
    refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left (le_iSup (fun a => u a ⊓ g a x y) d))
    unfold G
    rw [inf_iSup_eq]
    refine iSup_le fun a => ?_
    by_cases r : d = a
    · subst a
      exact inf_le_right.trans inf_le_right
    exact ((inf_le_inf_left _ inf_le_left).trans (pair d a r).le).trans bot_le
  have zero (b : B) (z : ∀ d, u d ⊓ b = ⊥) : b = ⊥ := by
    have v : b ≤ (⨆ d, u d) ⊓ b := le_inf (le_top.trans top) le_rfl
    rw [iSup_inf_eq] at v
    exact bot_unique (v.trans (iSup_le fun d => (z d).le))
  refine ⟨G,fun x => top_unique (top.trans (iSup_le fun d => ?_)),?_,?_,?_⟩
  · have k := On.sup (local_eq d x)
    exact (k.iff le_rfl).mpr (le_top.trans_eq ((hg d).1 x).symm)
  · intro x y z ne
    apply zero
    intro d
    have eq := (local_eq d x y).meet (local_eq d x z)
    exact Eq.trans eq (by rw [(hg d).2.1 x y z ne,inf_bot_eq])
  · intro y x z ne
    apply zero
    intro d
    have eq := (local_eq d x y).meet (local_eq d z y)
    exact Eq.trans eq (by rw [show g d x y ⊓ g d z y = ⊥ from (hg d).2.2.1 y x z ne,inf_bot_eq])
  intro i b pos
  obtain ⟨d,v,m,n,k⟩ := choose_sup pos (le_top.trans top)
  obtain ⟨w,r,o,s⟩ := (hg d).2.2.2 i v n
  refine ⟨w,r.trans m,o,s.mono ?_⟩
  intro x a
  have eq : On (u d) (agree (f i) G x) (agree (f i) (g d) x) :=
    On.sup fun y => (On.self _ _).meet (local_eq d x y)
  exact ne_bot_of_le_ne_bot a (le_inf inf_le_left (le_inf
    (inf_le_left.trans (r.trans (k.trans (l d)))) ((eq.iff (inf_le_left.trans (r.trans k))).mp inf_le_right)))
end

namespace Product
variable {c d : C} {p q : P}
open Agreement

theorem avoids (inf : ℵ₀ ≤ κ) (cc : ChainCondition (succ κ) P)
    (cl : IsLtClosed (succ κ) C) (a : Avoids (RegularCompletion P) κ) :
    Avoids (RegularCompletion (C × P)) κ := by
  intro f one
  apply mix
  intro b pos
  obtain ⟨⟨c,p⟩,l⟩ := valB.exists_le pos
  have k := (mk_ord_toType κ).le
  have size := Iteration.product_le inf k (Iteration.product_le inf k k)
  obtain ⟨d,u,g,e⟩ := localize inf cc cl size (fun i => f i.1 i.2.1 i.2.2) c
  let G i x y := g (i,x,y)
  have eq (i x y) : On (region P d) (f i x y) (push C (G i x y)) := e (i,x,y)
  obtain ⟨v,tot,sv,inj,m⟩ := a G (fun i => single (one i) (eq i))
  let V x y := push C (v x y)
  refine ⟨valB (d,p),(valB.monotone' (show (d,p) ≤ (c,p) from ⟨u,le_rfl⟩)).trans l,
    valB.ne_bot _,V,?_,?_,?_,?_⟩
  · intro x
    unfold V
    rw [← map_iSup,tot x,map_top]
  · intro x y z ne
    unfold V
    rw [← map_inf,sv x y z ne,map_bot]
  · intro y x z ne
    change push C (v x y) ⊓ push C (v z y) = ⊥
    rw [← map_inf,show v x y ⊓ v z y = ⊥ from inj y x z ne,map_bot]
  intro i
  refine (small (m i) C).mono fun x => ?_
  have same : On (region P d) (agree (f i) V x) (push C (agree (G i) v x)) := by
    simp only [agree,map_iSup,map_inf]
    exact On.sup fun y => (eq i x y).meet (On.self _ _)
  exact (inf_le_inf_right _ (left_le _ _)).trans same.le

theorem prepare (hi : κ.IsInaccessible) (h : Measured.Matching κ P)
    (cl : IsLtClosed (succ κ) C) : Prepared κ (C × P) := by
  have inf := hi.aleph0_lt.le
  have unc := (Compare.uncountable hi).le
  exact ⟨closed_prod (cl.mono (unc.trans (le_succ _))) h.closed,
    preserves inf h.cc cl unc h.one,h.collapse.pull (right _ _),
    preserves inf h.cc cl le_rfl h.keep,avoids inf h.cc cl h.avoid⟩

end Product

end BAOmega2.Schedule
