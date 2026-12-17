module
public import BHPT.SmallCoreSampleLayerIDs

@[expose] public section

/-! Sample weights are selected from the original leaf inventory
before any sample host is chosen. Moving the partial embedding cannot
change an original leaf-copy ID, its parent tag, or its sample weight. -/
namespace BHPT.SmallCore.SampleFactorial.Tickets
open MultiLeaf
variable {F : Family b} {H G : Graph b} (P : Frames F H) (Q : Frames F G)

theorem inventory_same (leafStock : ∀ i,(P i).pending=(Q i).pending) :
    MultiLeaf.tape P=MultiLeaf.tape Q := by
  unfold MultiLeaf.tape
  apply congrArg (List.flatMap · (List.finRange b))
  funext i
  rw [leafStock i]

def transportID (leafStock : ∀ i,(P i).pending=(Q i).pending) (e : Copy P) : Copy Q :=
  Fin.cast (congrArg List.length (inventory_same P Q leafStock)) e

private theorem cast_get_eq {L M : List α} (h : L=M) (i : Fin L.length) :
    M.get (Fin.cast (congrArg List.length h) i)=L.get i := by cases h; rfl

theorem transport_id_same_leaf (leafStock : ∀ i,(P i).pending=(Q i).pending) (e : Copy P) :
    atCopy Q (transportID P Q leafStock e)=atCopy P e :=
  cast_get_eq (inventory_same P Q leafStock) e

theorem transport_parent (leafStock : ∀ i,(P i).pending=(Q i).pending)
    (parentStock : ∀ i x,(P i).parent x=(Q i).parent x) (e : Copy P) :
    parentOf Q (transportID P Q leafStock e)=parentOf P e := by
  unfold parentOf
  rw [transport_id_same_leaf P Q leafStock]
  let s := atCopy P e
  change (⟨s.1,(Q s.1).parent s.2⟩ : SmallCore.Site F)=⟨s.1,(P s.1).parent s.2⟩
  rw [parentStock]

private theorem cast_enumeration {a c : Nat} (eq : a=c) :
    (List.finRange a).map (Fin.cast eq)=List.finRange c := by
  subst c
  have h : Fin.cast (rfl : a=a)=(id : Fin a→Fin a) := by funext i; rfl
  rw [h,List.map_id]

theorem original_parent_inventory (leafStock : ∀ i,(P i).pending=(Q i).pending)
    (parentStock : ∀ i x,(P i).parent x=(Q i).parent x) (s : SmallCore.Site F) :
    (atParent Q s).length=(atParent P s).length := by
  let a := (MultiLeaf.tape P).length
  let c := (MultiLeaf.tape Q).length
  let f := transportID P Q leafStock
  have enum : (List.finRange a).map f=List.finRange c :=
    cast_enumeration (congrArg List.length (inventory_same P Q leafStock))
  unfold atParent
  change ((List.finRange c).filter (fun e => decide (parentOf Q e=s))).length=_
  rw [←enum,List.filter_map,List.length_map]
  have eq : (fun e => decide (parentOf Q (f e)=s))=(fun e => decide (parentOf P e=s)) := by
    funext e
    exact congrArg (fun x => decide (x=s)) (transport_parent P Q leafStock parentStock e)
  change ((List.finRange a).filter (fun e => decide (parentOf Q (f e)=s))).length=_
  rw [eq]

def transportTag (leafStock : ∀ i,(P i).pending=(Q i).pending)
    (parentStock : ∀ i x,(P i).parent x=(Q i).parent x)
    {B : Rat} (u : TaggedParent P p B) : TaggedParent Q p B :=
  ⟨u.original,u.pool,by rw [original_parent_inventory P Q leafStock parentStock]; exact u.cap⟩

theorem transported_weight (leafStock : ∀ i,(P i).pending=(Q i).pending)
    (parentStock : ∀ i x,(P i).parent x=(Q i).parent x)
    {B : Rat} (u : TaggedParent P p B) :
    tagWeight Q (transportTag P Q leafStock parentStock u)=tagWeight P u := by
  unfold tagWeight
  change ((atParent Q u.original).length:Rat)/B=((atParent P u.original).length:Rat)/B
  rw [original_parent_inventory P Q leafStock parentStock]

private theorem sample_site_eq {a c : SampleFactorial.Site b p}
    (g : a.guest=c.guest) (j : a.pool=c.pool) (w : a.weight=c.weight) : a=c := by
  cases a
  cases c
  cases g
  cases j
  cases w
  rfl

theorem transport_same_site (leafStock : ∀ i,(P i).pending=(Q i).pending)
    (parentStock : ∀ i x,(P i).parent x=(Q i).parent x)
    {B : Rat} (B0 : 0<B) (u : TaggedParent P p B) :
    toSite Q B0 (transportTag P Q leafStock parentStock u)=toSite P B0 u := by
  exact sample_site_eq rfl rfl (transported_weight P Q leafStock parentStock u)

end BHPT.SmallCore.SampleFactorial.Tickets
