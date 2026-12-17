module
public import BHPT.SmallCoreRegularPrimaryGraft
public import BHPT.SmallCoreRegularCycleAddresses

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem outgoing_of_primary_head (Q : binQuota n F m D) {x y : Fin (m+1)}
    (yU : y∈excluded F m D) {K : List (Fin (m+1+p))}
    (paid : activeHost p y∈Z.paymentHeads Q x K) :
    y∈Q.outgoingHeads x := by
  rcases List.mem_append.mp paid with left|right
  · obtain ⟨a,am,eq⟩ := List.mem_map.mp left
    have z : a=y := Fin.ext (congrArg (fun x : Fin (m+1+p) => x.val) eq)
    exact z ▸ am
  · have yP : activeHost p y∈primaryLabels F m p D :=
      List.mem_map.mpr ⟨y,yU,rfl⟩
    exact False.elim ((Hall.mem_without.mp (Hall.mem_without.mp right).1).2 yP)

theorem quota_outgoing_not_reverse (Q : binQuota n F m D) {x y : Fin (m+1)}
    (xy : y∈Q.outgoingHeads x) (yx : x∈Q.outgoingHeads y) : False := by
  obtain ⟨e,em,eh⟩ := List.mem_map.mp xy
  obtain ⟨f,fm,fh⟩ := List.mem_map.mp yx
  have et := Q.outgoing_mem.mp em
  have ft := Q.outgoing_mem.mp fm
  have eName : e.val.val=Orientation.name (y,x) := by
    have q := congrArg Subtype.val (other_recovers (Q.slot e).1 e.val (Q.endpoint e))
    rw [Leaf.name_ofDistinct,←HeadQuota.tail,eh,et] at q
    exact q.symm
  have fName : f.val.val=Orientation.name (x,y) := by
    have q := congrArg Subtype.val (other_recovers (Q.slot f).1 f.val (Q.endpoint f))
    rw [Leaf.name_ofDistinct,←HeadQuota.tail,fh,ft] at q
    exact q.symm
  have names : e.val.val=f.val.val := eName.trans ((Orientation.name_swap (x,y)).trans fName.symm)
  have same : e=f := Subtype.ext (Subtype.ext names)
  have h := (eh.symm.trans (congrArg (fun z => (Q.slot z).1) same)).trans fh
  exact (Q.outgoing_head_names em).2 (eh.trans h)

theorem primary_payment_names (Q : binQuota n F m D)
    (K : Fin (m+1)→List (Fin (m+1+p)))
    (sub : ∀ x,K x⊆Z.donorLabels)
    (used : List (Orientation.Arc (m+1+p)))
    (allOld : ∀ x∈excluded F m D,∀ y∈Z.fringeLabels,
      Orientation.name (activeHost p x,y)∈used→y∈K x) :
    let Request := (x : {x // x∈excluded F m D}) ×
      {y // y∈Z.paymentHeads Q x.val (K x.val)}
    let name (a : Request) := Orientation.name (activeHost p a.1.val,a.2.val)
    (∀ a,name a∉used) ∧ (∀ {a b},name a=name b→a=b) := by
  dsimp only
  constructor
  · rintro ⟨x,y⟩ h
    have facts := Z.payment_heads_valid Q x.property (sub x.val) y.property
    exact facts.2.2 (allOld x.val x.property y.val facts.1 h)
  · rintro ⟨x,y⟩ ⟨u,v⟩ eq
    rcases Leaf.sorted_name_inj eq with ⟨tail,head⟩|⟨t1,t2⟩
    · have eu : x=u := Subtype.ext (Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) tail))
      subst u
      exact congrArg (Sigma.mk x) (Subtype.ext head)
    · have hy := Z.outgoing_of_primary_head Q u.property
        (show activeHost p u.val∈Z.paymentHeads Q x.val (K x.val) from t2 ▸ y.property)
      have hv := Z.outgoing_of_primary_head Q x.property
        (show activeHost p x.val∈Z.paymentHeads Q u.val (K u.val) from t1.symm ▸ v.property)
      exact False.elim (quota_outgoing_not_reverse Q hy hv)

end BHPT.SmallCore.Regular.Layout
