module
public import BHPT.PathCDPinInvoice

@[expose] public section

/-! Compile the literal unpaid stock of a physical C sweep into the
downstream D/E/F books. Each guest keeps its original address; no
fresh request list or new partition can enter at the launch boundary. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {b m j q g : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}

noncomputable def unpaidCrops (S : Sweep I) : List (CropAddress C) := by
  classical exact (realAddresses C).filter (fun a=>decide (a∉S.before))

theorem mem_unpaid (S : Sweep I) (a : CropAddress C) :
    a∈unpaidCrops S ↔ a∉S.before := by
  classical
  have m : a∈realAddresses C := by
    obtain ⟨i,k⟩ := a
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩
  simp [unpaidCrops,m]

private theorem simple_addresses : (realAddresses C).Nodup := by
  unfold realAddresses List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun ne eq => ne (eq_of_heq (Sigma.mk.inj (α:=Fin m)
        (β:=fun z => Fin (C z).count) eq).2)))
  · exact (List.nodup_finRange _).imp (fun ne a ha c hc eq => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
      exact ne (congrArg Sigma.fst eq))

theorem unpaid_nd (S : Sweep I) : (unpaidCrops S).Nodup :=
  simple_addresses.filter _

noncomputable def unpaidRow (S : Sweep I) (i : Fin m) : List (Fin ((C i).count)) := by
  classical
  exact (List.finRange ((C i).count)).filter
    (fun a=>decide ((⟨i,a⟩ : CropAddress C)∉S.before))

theorem mem_unpaid_row (S : Sweep I) (i : Fin m) (a : Fin ((C i).count)) :
    a∈unpaidRow S i ↔ (⟨i,a⟩ : CropAddress C)∉S.before := by
  classical simp [unpaidRow]

noncomputable def unpaidSeven (S : Sweep I) := (unpaidCrops S).filter (fun a=>lengthAt a==7)

noncomputable def unpaidLong (S : Sweep I) (fOwner : Fin g→Fin m) :=
  (unpaidCrops S).filter (namedJ1 fOwner)

private theorem mem_long (S : Sweep I) (owner : Fin g→Fin m) (a : CropAddress C) :
    a∈unpaidLong S owner ↔ a∉S.before ∧ lengthAt a=11 ∧ (∃ k,owner k=a.1) := by
  classical simp [unpaidLong,namedJ1,mem_unpaid]

noncomputable def longOwner (S : Sweep I) (owner : Fin g→Fin m)
    (i : Fin (unpaidLong S owner).length) : Fin g :=
  Classical.choose ((mem_long S owner _).mp (List.get_mem _ i)).2.2

theorem longOwner_named (S : Sweep I) (owner : Fin g→Fin m)
    (i : Fin (unpaidLong S owner).length) :
    owner (longOwner S owner i)=((unpaidLong S owner).get i).1 :=
  Classical.choose_spec ((mem_long S owner _).mp (List.get_mem _ i)).2.2

/-- Only the literal classification and quota assumptions remain. The
guest short count is on those original crops unpaid in C; the long cap
uses the same original owner indices as the mate draw. -/
structure SweepRoutes (S : Sweep I) (L : SideLayout b) (dOwner : Fin j→Fin m)
    (fOwner : Fin g→Fin m) (q : Nat) (raw : Fin m→Fin (hostOrder b)→Bool) : Prop where
  dInj : ∀ {i k},dOwner i=dOwner k→i=k
  fInj : ∀ {i k},fOwner i=fOwner k→i=k
  df : ∀ i k,dOwner i≠fOwner k
  special : ∀ a,startAt I a=L.special∨stopAt I a=L.special→a∈S.before
  closed : ∀ i x,¬(C i).cutInterior x→raw i (I.image i x)=false
  sizes : ∀ i,(unpaidRow S (dOwner i)).length=q
  dEleven : ∀ i a,a∈unpaidRow S (dOwner i) → lengthAt (⟨dOwner i,a⟩ : CropAddress C)=11
  cover : ∀ a,a∈unpaidCrops S → lengthAt a=7 ∨
    (lengthAt a=11 ∧ ((∃ k,dOwner k=a.1) ∨ (∃ k,fOwner k=a.1)))
  noLongSeven : ∀ a,a∈unpaidSeven S → ∀ k, fOwner k≠a.1
  dSupply : ∀ i,q≤(L.eligible (S.afterFree L raw (dOwner i))).length
  fUpper : ∀ a,((List.finRange (unpaidLong S fOwner).length).filter
    (fun i=>longOwner S fOwner i==a)).length≤g
  fLower : ∀ a,g≤2*((List.finRange (unpaidLong S fOwner).length).filter
    (fun i=>longOwner S fOwner i==a)).length

variable {S : Sweep I} {dOwner : Fin j→Fin m} {fOwner : Fin g→Fin m} {raw : Fin m→Fin (hostOrder b)→Bool}

namespace SweepRoutes

noncomputable def dCrop (P : SweepRoutes S L dOwner fOwner q raw)
    (i : Fin j) (k : Fin q) : Fin ((C (dOwner i)).count) :=
  (unpaidRow S (dOwner i)).get ⟨k.val,(P.sizes i).symm ▸ k.isLt⟩

theorem dCrop_mem (P : SweepRoutes S L dOwner fOwner q raw) (i : Fin j) (k : Fin q) :
    P.dCrop i k∈unpaidRow S (dOwner i) := List.get_mem _ _

theorem dCrop_inj (P : SweepRoutes S L dOwner fOwner q raw) (i : Fin j)
    {a c : Fin q} (e : P.dCrop i a=P.dCrop i c) : a=c := by
  have nd : (unpaidRow S (dOwner i)).Nodup := (List.nodup_finRange _).filter _
  exact Fin.ext ((List.Nodup.getElem_inj nd).mp e)

theorem dCrop_every (P : SweepRoutes S L dOwner fOwner q raw) (i : Fin j)
    {a : Fin ((C (dOwner i)).count)} (h : a∈unpaidRow S (dOwner i)) :
    ∃ k,P.dCrop i k=a := by
  obtain ⟨k,e⟩ := List.mem_iff_get.mp h
  exact ⟨⟨k.val,P.sizes i ▸ k.isLt⟩,e⟩

noncomputable def shortAddrs (P : SweepRoutes S L dOwner fOwner q raw) : List (CropAddress C) :=
  (DPair.addresses j q).map (fun a=>⟨dOwner a.1,P.dCrop a.1 a.2⟩)

theorem mem_short (P : SweepRoutes S L dOwner fOwner q raw) (a : CropAddress C) :
    a∈P.shortAddrs ↔ a∉S.before ∧ (∃ i,dOwner i=a.1) := by
  constructor
  · intro h
    obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp h
    exact ⟨(mem_unpaid_row S _ _).mp (P.dCrop_mem i k),⟨i,rfl⟩⟩
  · intro h
    obtain ⟨paid,i,eq⟩ := h
    obtain ⟨x,a⟩ := a
    change dOwner i=x at eq
    subst x
    obtain ⟨k,rfl⟩ := P.dCrop_every i ((mem_unpaid_row S _ _).mpr paid)
    exact List.mem_map.mpr ⟨(i,k),DPair.mem_addresses _,rfl⟩

theorem short_nd (P : SweepRoutes S L dOwner fOwner q raw) :
    P.shortAddrs.Nodup := by
  apply List.Pairwise.map _ _ DPair.addresses_nodup
  intro a c ne eq
  have same := P.dInj (congrArg Sigma.fst eq)
  obtain ⟨x,y⟩ := a
  obtain ⟨z,w⟩ := c
  change x=z at same
  subst z
  have ee : P.dCrop x y=P.dCrop x w := by injection eq
  exact ne (congrArg (Prod.mk x) (P.dCrop_inj _ ee))

theorem unpaid_partition (P : SweepRoutes S L dOwner fOwner q raw) :
    (unpaidCrops S).Perm (P.shortAddrs ++ unpaidSeven S ++ unpaidLong S fOwner) := by
  have n7 := (unpaid_nd S).filter (fun a=>lengthAt a==7)
  have nf := (unpaid_nd S).filter (namedJ1 fOwner)
  have ab : ∀ a∈P.shortAddrs,∀ c∈unpaidSeven S,a≠c := by
    intro _ ha _ hc eq
    subst_vars
    obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp ha
    have len := P.dEleven i _ (P.dCrop_mem i k)
    exact (by decide : (11:Nat)≠7) (len.symm.trans (beq_iff_eq.mp (List.mem_filter.mp hc).2))
  have ac : ∀ a∈P.shortAddrs,∀ c∈unpaidLong S fOwner,a≠c := by
    intro _ ha _ hc eq
    subst_vars
    obtain ⟨_,i,eq⟩ := (P.mem_short _).mp ha
    obtain ⟨_,_,k,ek⟩ := (mem_long S _ _).mp hc
    exact P.df i k (eq.trans ek.symm)
  have bc : ∀ a∈unpaidSeven S,∀ c∈unpaidLong S fOwner,a≠c := by
    intro _ ha _ hc eq
    subst_vars
    obtain ⟨_,_,k,ek⟩ := (mem_long S _ _).mp hc
    exact P.noLongSeven _ ha k ek
  have nd : (P.shortAddrs ++ unpaidSeven S ++ unpaidLong S fOwner).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨P.short_nd,n7,ab⟩,nf,?_⟩
    intro a ha c hc
    exact (List.mem_append.mp ha).elim (fun h=>ac a h c hc) (fun h=>bc a h c hc)
  apply (List.perm_ext_iff_of_nodup (unpaid_nd S) nd).mpr
  intro a
  constructor
  · intro h
    rcases P.cover a h with len|⟨len,k|k⟩
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr len⟩))
    · exact List.mem_append_left _ (List.mem_append_left _ ((P.mem_short _).mpr ⟨(mem_unpaid _ _).mp h,k⟩))
    · exact List.mem_append_right _ ((mem_long _ _ _).mpr ⟨(mem_unpaid _ _).mp h,len,k⟩)
  · intro h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact (mem_unpaid _ _).mpr ((P.mem_short _).mp h).1
      · exact (List.mem_filter.mp h).1
    · exact (mem_unpaid _ _).mpr ((mem_long _ _ _).mp h).1

theorem Sweep.before_nd (S : Sweep I) : S.before.Nodup :=
  List.pairwise_map.mpr (S.labels.once.imp_of_mem (fun {a c} ha hc ne eq=>ne (S.labels.nameless a ha c hc eq)))

theorem Sweep.before_real (S : Sweep I) : S.before ⊆ realAddresses C := by
  intro a _
  obtain ⟨i,k⟩ := a
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩

theorem paid_and_unpaid (S : Sweep I) : (S.before ++ unpaidCrops S).Perm (realAddresses C) := by
  classical
  have nd := List.nodup_append.mpr ⟨Sweep.before_nd S,unpaid_nd S,
    fun a ha c hc eq=>((mem_unpaid S c).mp hc) (eq ▸ ha)⟩
  apply (List.perm_ext_iff_of_nodup nd simple_addresses).mpr
  intro a
  constructor
  · intro h
    exact (List.mem_append.mp h).elim (fun h=>Sweep.before_real S h) (fun h=>(List.mem_filter.mp h).1)
  · intro _
    by_cases h : a∈S.before
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ ((mem_unpaid S a).mpr h)

private theorem get_map_finRange {α : Type} (X : List α) :
    ((List.finRange X.length).map X.get)=X := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp

theorem noDSeven (P : SweepRoutes S L dOwner fOwner q raw) (i : Fin j)
    (a : CropAddress C) (ha : a∈unpaidSeven S) : dOwner i≠a.1 := by
  obtain ⟨x,a⟩ := a
  intro eq
  change dOwner i=x at eq
  subst x
  have h := (mem_unpaid S _).mp (List.mem_filter.mp ha).1
  have len := P.dEleven i a ((mem_unpaid_row S _ _).mpr h)
  exact (by decide : (11:Nat)≠7) (len.symm.trans (beq_iff_eq.mp (List.mem_filter.mp ha).2))

noncomputable def launch (P : SweepRoutes S L dOwner fOwner q raw) :
    LaunchDeck L S j q g (unpaidLong S fOwner).length (unpaidSeven S).length where
  raw := raw
  rawClosed := P.closed
  dOwner := dOwner
  dOwnerInj := P.dInj
  dAddr := P.dCrop
  dInj := P.dCrop_inj
  dLength i k := P.dEleven i _ (P.dCrop_mem i k)
  dSupply := P.dSupply
  eAddr := (unpaidSeven S).get
  eInj e := Fin.ext ((List.Nodup.getElem_inj ((unpaid_nd S).filter _)).mp e)
  eLength i := beq_iff_eq.mp (List.mem_filter.mp (List.get_mem _ i)).2
  fOwner := fOwner
  fOwnerInj := P.fInj
  fGuest := longOwner S fOwner
  fAddr := (unpaidLong S fOwner).get
  fInj e := Fin.ext ((List.Nodup.getElem_inj ((unpaid_nd S).filter _)).mp e)
  fGuestEq i := (longOwner_named S fOwner i).symm
  fLength i := ((mem_long S fOwner _).mp (List.get_mem _ i)).2.1
  specialPaid := P.special
  fUpper := P.fUpper
  fLower := P.fLower
  dF := P.df
  dE i a := P.noDSeven i _ (List.get_mem _ a)
  fE i a := P.noLongSeven _ (List.get_mem _ a) i
  cover := by
    rw [get_map_finRange,get_map_finRange]
    exact (List.Perm.append_left S.before P.unpaid_partition.symm).trans (paid_and_unpaid S)

end SweepRoutes
end BHPT.PathCase.StageG.CPanel
