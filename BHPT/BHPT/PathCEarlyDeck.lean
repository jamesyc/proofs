module
public import BHPT.PathChestLaunchInventory
public import BHPT.PathCaseOddActual

@[expose] public section

/-! The literal launch decks after the C sweep. The remaining address
catalogue is independent of any successful D or E payment. Each book
has the very same measured free mask: old free labels less the sweep
visits of that guest and the distinguished host. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep
open CPrecharge

variable {b j q n m g t : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {I : Exterior C b} (S : Sweep I)

def Sweep.bannedSites (i : Fin m) : List (Fin (hostOrder b)) :=
  ((Work.entries S.bills).filter fun p => p.guest == i).flatMap sites

theorem Sweep.mem_bannedSites (i : Fin m) (x : Fin (hostOrder b)) :
    x ∈ S.bannedSites i ↔ S.occupied i x := by
  simp only [Sweep.bannedSites,Sweep.occupied,Work.entries,List.mem_flatMap,
    List.mem_filter,List.mem_map,beq_iff_eq]
  constructor
  · rintro ⟨p,⟨⟨z,zin,rfl⟩,eq⟩,hit⟩
    obtain ⟨a,_,h⟩ := List.mem_map.mp hit
    exact ⟨z,zin,eq,a,h⟩
  · rintro ⟨z,zin,eq,a,rfl⟩
    exact ⟨z.entry,⟨⟨z,zin,rfl⟩,eq⟩,List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩⟩

def Sweep.afterFree (L : SideLayout b) (raw : Fin m → Fin (hostOrder b) → Bool)
    (i : Fin m) (x : Fin (hostOrder b)) : Bool :=
  raw i x && decide (x ∉ S.bannedSites i) && decide (x ≠ L.special)

theorem Sweep.afterFree_true (raw : Fin m → Fin (hostOrder b) → Bool)
    (i : Fin m) (x : Fin (hostOrder b)) :
    S.afterFree L raw i x = true ↔ raw i x = true ∧ ¬S.occupied i x ∧ x ≠ L.special := by
  simp only [Sweep.afterFree,Bool.and_eq_true_iff,decide_eq_true_eq,S.mem_bannedSites]
  exact and_assoc

theorem Sweep.afterFree_closed (raw : Fin m → Fin (hostOrder b) → Bool)
    (closed : ∀ i x, ¬(C i).cutInterior x → raw i (I.image i x)=false)
    (i : Fin m) (x : Fin (Fam i).order) (h : ¬(C i).cutInterior x) :
    S.afterFree L raw i (I.image i x)=false := by
  simp [Sweep.afterFree,closed i x h]

theorem Sweep.afterFree_banned (raw : Fin m → Fin (hostOrder b) → Bool)
    (i : Fin m) (x : Fin (hostOrder b)) (h : S.occupied i x) :
    S.afterFree L raw i x=false := by
  simp [Sweep.afterFree,(S.mem_bannedSites i x).mpr h]

theorem Sweep.afterFree_special (raw : Fin m → Fin (hostOrder b) → Bool) (i : Fin m) :
    S.afterFree L raw i L.special=false := by simp [Sweep.afterFree]

def launchSide (L : SideLayout b) (x : Fin (hostOrder b)) : Bool :=
  decide (∃ y : Fin b,L.right.toFun y=x)

theorem launchSide_left (L : SideLayout b) (i : Fin b) :
    launchSide L (L.left.toFun i)=false := by
  exact decide_eq_false (fun ⟨y,e⟩ => L.separate i y e.symm)

theorem launchSide_right (L : SideLayout b) (i : Fin b) :
    launchSide L (L.right.toFun i)=true := by simp [launchSide]

/-- Remaining genuine address rows before any choices of D indices or E words.
The assumptions here are only the original address partition, row counts,
early free supply and no remaining endpoint at the distinguished label. -/
structure LaunchDeck (L : SideLayout b) (S : Sweep I) (j q g n t : Nat) where
  raw : Fin m → Fin (hostOrder b) → Bool
  rawClosed : ∀ i x,¬(C i).cutInterior x→raw i (I.image i x)=false
  dOwner : Fin j → Fin m
  dOwnerInj : ∀ {a c},dOwner a=dOwner c→a=c
  dAddr : (a : Fin j) → Fin q → Fin (C (dOwner a)).count
  dInj : ∀ i {a c},dAddr i a=dAddr i c→a=c
  dLength : ∀ i a, ((C (dOwner i)).kind (dAddr i a)).length=11
  dSupply : ∀ i,q≤(L.eligible (S.afterFree L raw (dOwner i))).length
  eAddr : Fin t → CropAddress C
  eInj : ∀ {a c},eAddr a=eAddr c→a=c
  eLength : ∀ a,lengthAt (eAddr a)=7
  fOwner : Fin g → Fin m
  fOwnerInj : ∀ {a c},fOwner a=fOwner c→a=c
  fGuest : Fin n → Fin g
  fAddr : Fin n → CropAddress C
  fInj : ∀ {a c},fAddr a=fAddr c→a=c
  fGuestEq : ∀ a,(fAddr a).1=fOwner (fGuest a)
  fLength : ∀ a,lengthAt (fAddr a)=11
  specialPaid : ∀ a,startAt I a=L.special ∨ stopAt I a=L.special → a∈S.before
  fUpper : ∀ a,((List.finRange n).filter fun i => fGuest i==a).length≤g
  fLower : ∀ a,g≤2*((List.finRange n).filter fun i => fGuest i==a).length
  dF : ∀ i a,dOwner i≠fOwner a
  dE : ∀ i a,dOwner i≠(eAddr a).1
  fE : ∀ i a,fOwner i≠(eAddr a).1
  cover : (S.before ++ (((DPair.addresses j q).map fun z =>
    (⟨dOwner z.1,dAddr z.1 z.2⟩ : CropAddress C)) ++ (List.finRange t).map eAddr ++
      (List.finRange n).map fAddr)).Perm (realAddresses C)

namespace LaunchDeck
variable {S} (U : LaunchDeck L S j q g n t)

private theorem real_addresses_nodup : (realAddresses C).Nodup := by
  unfold realAddresses List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun ne eq => ne (eq_of_heq (Sigma.mk.inj (α:=Fin m) (β:=fun z => Fin (C z).count) eq).2)))
  · exact (List.nodup_finRange m).imp (fun ne a ha c hc eq => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
      exact ne (congrArg Sigma.fst eq))

private theorem remaining_away {a : CropAddress C}
    (hit : a ∈ (((DPair.addresses j q).map fun z : Fin j × Fin q =>
      (⟨U.dOwner z.1,U.dAddr z.1 z.2⟩ : CropAddress C)) ++
      (List.finRange t).map U.eAddr ++ (List.finRange n).map U.fAddr)) :
    startAt I a≠L.special ∧ stopAt I a≠L.special := by
  have dis := (List.nodup_append.mp (U.cover.nodup_iff.mpr real_addresses_nodup)).2.2
  exact ⟨fun h => dis a (U.specialPaid a (.inl h)) a hit rfl,
    fun h => dis a (U.specialPaid a (.inr h)) a hit rfl⟩

theorem eAway (i : Fin t) : startAt I (U.eAddr i)≠L.special ∧ stopAt I (U.eAddr i)≠L.special :=
  U.remaining_away (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))

theorem fAway (i : Fin n) : startAt I (U.fAddr i)≠L.special ∧ stopAt I (U.fAddr i)≠L.special :=
  U.remaining_away (List.mem_append_right _
    (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

noncomputable def short : DBook I L S.remainder j q where
  sub := fun _ h => (Hall.mem_without.mp h).1
  guest := U.dOwner
  guestInj := U.dOwnerInj
  crop := U.dAddr
  cropInj := U.dInj
  eleven := U.dLength
  before i := S.afterFree L U.raw (U.dOwner i)
  blocked i := S.afterFree_closed U.raw U.rawClosed (U.dOwner i)
  pick i := Classical.choice (L.chooseDIndices _ q (U.dSupply i))
  dispatch _ := id
  dispatchInj _ := fun h => h

def baseWord (l r : Bool) : EFlip.SevenWord :=
  ⟨l,false,false,false,false,false,false,r⟩

def seven : EBook I S.remainder t where
  sub := fun _ h => (Hall.mem_without.mp h).1
  origin := U.eAddr
  unique := U.eInj
  seven := U.eLength
  free := S.afterFree L U.raw
  oldForbidden := S.afterFree_closed U.raw U.rawClosed
  side := launchSide L
  word a := baseWord (launchSide L (startAt I (U.eAddr a))) (launchSide L (stopAt I (U.eAddr a)))
  startSide _ := rfl
  stopSide _ := rfl

private theorem stop_eq (a : CropAddress C) :
    stopAt I a=OddActual.image I a.1 (a.2,true) := rfl

private theorem start_eq (a : CropAddress C) :
    startAt I a=OddActual.image I a.1 (a.2,false) := rfl

private theorem end_sep (a : CropAddress C) : startAt I a≠stopAt I a := by
  intro eq
  rw [start_eq,stop_eq] at eq
  have bad := congrArg Prod.snd (OddActual.image_inj I a.1 eq)
  contradiction

private theorem crop_ends_unique (a c : CropAddress C) (row : a.1=c.1) (x : Fin (hostOrder b))
    (ha : x∈[startAt I a,stopAt I a]) (hc : x∈[startAt I c,stopAt I c]) : a=c := by
  obtain ⟨i,a⟩ := a
  obtain ⟨k,c⟩ := c
  change i=k at row
  subst k
  simp only [start_eq, stop_eq,List.mem_cons,List.not_mem_nil,or_false] at ha hc
  rcases ha with e|e <;> rcases hc with f|f <;>
    exact congrArg (Sigma.mk i) (congrArg Prod.fst
      (OddActual.image_inj I i (e.symm.trans f)))

def long : FProgram (hostOrder b) g n where
  guest := U.fGuest
  ends a := (startAt I (U.fAddr a),stopAt I (U.fAddr a))
  apart a := end_sep (U.fAddr a)
  free a := S.afterFree L U.raw (U.fOwner a)
  old_injective := by
    intro a c ne rows x h k
    exact ne (U.fInj (crop_ends_unique _ _
      ((U.fGuestEq a).trans ((congrArg U.fOwner rows).trans (U.fGuestEq c).symm)) x h k))
  ends_occupied := by
    intro i x hx
    let a := U.fAddr i
    have h := U.fGuestEq i
    change a.1=U.fOwner (U.fGuest i) at h
    change x ∈ [startAt I a,stopAt I a] at hx
    rw [←h]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h
    · subst x
      exact S.afterFree_closed U.raw U.rawClosed a.1 _ ((C a.1).keeps_endpoints a.2).1
    · subst x
      exact S.afterFree_closed U.raw U.rawClosed a.1 _ ((C a.1).keeps_endpoints a.2).2

def longRows : LongRows U.long I where
  owner := U.fOwner
  inj := U.fOwnerInj
  addr := U.fAddr
  guest := U.fGuestEq
  eleven := U.fLength
  ends _ := .inl ⟨rfl,rfl⟩
  closed i := S.afterFree_closed U.raw U.rawClosed (U.fOwner i)

theorem inventory : LaunchInventory S U.short U.seven U.longRows where
  names := U.cover
  shortLong := U.dF
  shortSeven := U.dE
  longSeven := U.fE
  wallD i x := S.afterFree_banned U.raw (U.dOwner i) x
  wallE i x := S.afterFree_banned U.raw i x
  wallF i x := S.afterFree_banned U.raw (U.fOwner i) x
  sl := launchSide_left L
  sr := launchSide_right L
  ends := U.fAway
  wall i := S.afterFree_special U.raw (U.fOwner i)
  quota := U.fUpper
  lower := U.fLower

end LaunchDeck
end BHPT.PathCase.StageG
