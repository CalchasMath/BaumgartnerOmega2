module

public import BAOmega2.Agreement

@[expose] public section

/-! # The two-valued interpretation of countable agreement

Every partial function can be extended to a total one. Consequently
the matrix formulation on Prop is equivalent to testing families of
ordinary functions. The escaping function can still be taken injective.
-/

namespace BAOmega2.Calibration
open Cardinal Set Function TreeProperty
open Agreement

variable {κ : Cardinal.{0}}

def Escapes (κ : Cardinal.{0}) : Prop :=
  ∀ f : Idx κ → Idx κ → Idx κ, ∃ g : Idx κ ↪ Idx κ,
    ∀ i, {x | f i x = g x}.Countable

def MatchingFamily (F : Set (Idx κ → Idx κ)) : Prop :=
  ∀ g : Idx κ → Idx κ, ∃ f ∈ F, ¬{x | f x = g x}.Countable

private theorem holds {p : Prop} : p ≠ ⊥ ↔ p :=
  ⟨fun e => Classical.byContradiction fun h => e (propext (iff_false_intro h)),
    fun h e => (show ¬(⊥ : Prop) from id) (e ▸ h)⟩

private theorem countable {h : Idx κ → Prop} : Agreement.Small h ↔ {x | h x}.Countable := by
  constructor
  · intro hs
    obtain ⟨p,_,hp,c⟩ := hs ⊤ top_ne_bot
    exact c.mono fun _ hx => holds.mpr ⟨holds.mp hp,hx⟩
  · intro c p hp
    exact ⟨p,le_rfl,hp,c.mono fun _ hx => (holds.mp hx).2⟩

private theorem unique {F : Matrix Prop κ} :
    IsSingleValued F ↔ ∀ x y z, F x y → F x z → y = z := by
  constructor
  · intro h x y z hy hz
    by_contra ne
    exact holds.mpr (show F x y ⊓ F x z from ⟨hy,hz⟩) (h x y z ne)
  · intro h x y z ne
    exact propext (iff_false_intro fun a => ne (h x y z a.1 a.2))

private theorem hits {F G : Matrix Prop κ} {g : Idx κ → Idx κ}
    (hg : ∀ x y, G x y ↔ g x = y) :
    Agreement.Small (agree F G) ↔ {x | F x (g x)}.Countable := by
  rw [countable]
  have eq : {x | agree F G x} = {x | F x (g x)} := by
    ext x
    simp only [mem_ofPred_eq, agree, iSup_Prop_eq, inf_Prop_eq, hg]
    exact ⟨fun ⟨y,hy,e⟩ => e.symm ▸ hy, fun h => ⟨_,h,rfl⟩⟩
  rw [eq]

theorem functions : Avoids Prop κ ↔ Escapes κ := by
  constructor
  · intro h f
    let F : Idx κ → Matrix Prop κ := fun i x y => f i x = y
    obtain ⟨G,tot,sg,ig,good⟩ := h F
      (fun _ => unique.mpr fun _ _ _ a b => a.symm.trans b)
    have all (x) : ∃ y, G x y := by
      have u := tot x
      rw [iSup_Prop_eq] at u
      exact u.symm ▸ (show (⊤ : Prop) from trivial)
    choose g hg using all
    have graph (x y) : G x y ↔ g x = y :=
      ⟨fun b => unique.mp sg x _ _ (hg x) b, fun e => e ▸ hg x⟩
    have inj : Injective g := fun x y e => unique.mp ig (g y) x y ((graph _ _).mpr e) (hg y)
    exact ⟨⟨g,inj⟩,fun i => (hits graph).mp (good i)⟩
  · intro h F one
    have extend (i x : Idx κ) : ∃ z, ∀ y, F i x y → z = y := by
      by_cases a : ∃ y, F i x y
      · obtain ⟨z,hz⟩ := a
        exact ⟨z,fun _ hy => unique.mp (one i) x _ _ hz hy⟩
      · exact ⟨x,fun y hy => (a ⟨y,hy⟩).elim⟩
    choose f hf using extend
    obtain ⟨g,hg⟩ := h f
    let G : Matrix Prop κ := fun x y => g x = y
    refine ⟨G,?_,unique.mpr (fun _ _ _ a b => a.symm.trans b),
      unique.mpr (fun _ _ _ a b => g.injective (a.trans b.symm)),?_⟩
    · intro x
      rw [iSup_Prop_eq]
      exact propext (iff_true_intro ⟨g x,rfl⟩)
    · intro i
      exact (hits (G := G) (g := g) (fun _ _ => Iff.rfl)).mpr
        ((hg i).mono fun x hx => hf i x _ hx)

/-- Every family meeting every function in uncountably many places
has cardinality greater than κ. -/
theorem matching_bound (h : Avoids Prop κ) {F : Set (Idx κ → Idx κ)}
    (m : MatchingFamily F) : κ < #F := by
  classical
  by_contra! le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (le.trans_eq (mk_ord_toType κ).symm)
  let f : Idx κ → Idx κ → Idx κ := extend e Subtype.val (fun _ => id)
  obtain ⟨g,c⟩ := functions.mp h f
  obtain ⟨v,hv,bad⟩ := m g
  have eq : f (e ⟨v,hv⟩) = v := e.injective.extend_apply _ _ _
  exact bad (eq ▸ c (e ⟨v,hv⟩))

end BAOmega2.Calibration
