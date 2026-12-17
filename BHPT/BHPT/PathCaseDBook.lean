module
public import BHPT.PathCaseDPairChange
public import BHPT.PathCasePaidPieces

@[expose] public section

/-! True D arms. Each job is obtained from a surviving original
eleven-edge crop, and its newly fixed pair of labels is the choice
from that exact J0 row. The two arms pay distinct edges and sites;
the untouched three-edge request retains that crop ID. -/

namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.SmallCore

variable {n m j q : Nat} {L : SideLayout n}
  {G : Graph (hostOrder n)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C n}

structure DBook (A : Exterior C n) (L : SideLayout n) (G : Graph (hostOrder n)) (j q : Nat) where
  sub : G.edges⊆A.residual.edges
  guest : Fin j→Fin m
  guestInj : ∀ {i k},guest i=guest k→i=k
  crop : (i : Fin j)→Fin q→Fin (C (guest i)).count
  cropInj : ∀ i {a b},crop i a=crop i b→a=b
  eleven : ∀ i a,((C (guest i)).kind (crop i a)).length=11
  before : Fin j→Fin (hostOrder n)→Bool
  blocked : ∀ i x,¬(C (guest i)).cutInterior x → before i (A.image (guest i) x)=false
  pick : ∀ i,L.DIndexReceipt (before i) q
  dispatch : Fin j→Fin q→Fin q
  dispatchInj : ∀ i {a b},dispatch i a=dispatch i b→a=b

namespace DBook
variable (D : DBook A L G j q)

def old (i : Fin j) (a : Fin q) (s : Bool) : Fin (hostOrder n) :=
  A.image (D.guest i) (if s then ((C (D.guest i)).request (D.crop i a)).site
    (Fin.last ((C (D.guest i)).kind (D.crop i a)).length)
    else ((C (D.guest i)).request (D.crop i a)).site 0)

def idx (i : Fin j) (a : Fin q) : Fin n := (D.pick i).pick (D.dispatch i a)

def new (i : Fin j) (a : Fin q) (s : Bool) : Fin (hostOrder n) :=
  DPair.Projection.site L s (D.idx i a)

theorem idx_inj (i : Fin j) {a b : Fin q} (eq : D.idx i a=D.idx i b) : a=b :=
  D.dispatchInj i ((D.pick i).unique _ _ eq)

theorem old_closed (i : Fin j) (a : Fin q) (s : Bool) : D.before i (D.old i a s)=false := by
  cases s
  · exact D.blocked i _ ((C (D.guest i)).keeps_endpoints (D.crop i a)).1
  · exact D.blocked i _ ((C (D.guest i)).keeps_endpoints (D.crop i a)).2

theorem old_separate (i : Fin j) (a : Fin q) : D.old i a false≠D.old i a true := by
  intro eq
  let t := (C (D.guest i)).request (D.crop i a)
  have h := (C (D.guest i)).keeps_endpoints (D.crop i a)
  have e : t.site 0=t.site (Fin.last ((C (D.guest i)).kind (D.crop i a)).length) :=
    A.injective _ _ _ h.1 h.2 eq
  have z := congrArg Fin.val (t.inj e)
  change 0=((C (D.guest i)).kind (D.crop i a)).length at z
  rw [D.eleven] at z
  omega

theorem new_open (i : Fin j) (a : Fin q) (s : Bool) : D.before i (D.new i a s)=true := by
  cases s
  · exact (D.pick i).leftFree _
  · exact (D.pick i).rightFree _

theorem new_blocked (i : Fin j) (a : Fin q) (s : Bool) :
    D.new i a s∈(D.pick i).all := by
  unfold new
  rw [(D.pick i).names,DPair.Projection.pairSlot_site]
  exact List.mem_map.mpr ⟨D.dispatch i a,List.mem_finRange _,rfl⟩

theorem old_new (i : Fin j) (a b : Fin q) (s t : Bool) : D.old i a s≠D.new i b t := by
  intro e
  have u := D.old_closed i a s
  have v := D.new_open i b t
  rw [e,v] at u
  contradiction

def free (i : Fin j) (x : Fin (hostOrder n)) : Bool :=
  (D.pick i).remaining x && decide (x≠L.special)

theorem free_before {i : Fin j} {x : Fin (hostOrder n)} (h : D.free i x=true) :
    D.before i x=true ∧ x∉(D.pick i).all ∧ x≠L.special := by
  obtain ⟨h,no⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨((D.pick i).after_free x |>.mp h).1,((D.pick i).after_free x |>.mp h).2,
    of_decide_eq_true no⟩

abbrev Key (j q : Nat) := (Fin j×Fin q)×Bool

def keys (j q : Nat) : List (Key j q) :=
  (DPair.addresses j q).flatMap fun a => [(a,false),(a,true)]

theorem keys_nd : (keys j q).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => by simp, DPair.addresses_nodup.imp ?_⟩
  intro a b ne x hx y hy e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> exact ne (congrArg Prod.fst e)

@[simp] theorem mem_keys (a : Key j q) : a∈keys j q := by
  obtain ⟨a,s⟩ := a
  apply List.mem_flatMap.mpr
  exact ⟨a,DPair.mem_addresses _,by cases s <;> simp⟩

@[simp] theorem keys_length : (keys j q).length=2*j*q := by
  unfold keys
  rw [List.length_flatMap]
  change ((DPair.addresses j q).map fun _ => 2).sum=_
  rw [DegreeLedger.sum_map_const]
  simp [DPair.addresses,List.length_flatMap,DegreeLedger.sum_map_const,Nat.mul_comm q j,
    Nat.mul_assoc]

def ord (a : Key j q) : Fin (keys j q).length :=
  ⟨(keys j q).idxOf a,List.idxOf_lt_length_of_mem (mem_keys a)⟩

@[simp] theorem key_ord (a : Key j q) : (keys j q).get (ord a)=a :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_keys a))

theorem ord_inj {a b : Key j q} (h : ord a=ord b) : a=b := by
  simpa only [key_ord] using congrArg (keys j q).get h

def arm (k : Key j q) : Piece G m 3 where
  guest := D.guest k.1.1
  start := if k.2 then D.new k.1.1 k.1.2 true else D.old k.1.1 k.1.2 false
  stop := if k.2 then D.old k.1.1 k.1.2 true else D.new k.1.1 k.1.2 false
  apart := by
    cases h : k.2
    · simpa only [h,Bool.false_eq_true,ite_false] using D.old_new k.1.1 k.1.2 k.1.2 false false
    · simpa only [h,ite_true] using (D.old_new k.1.1 k.1.2 k.1.2 true true).symm
  free := D.free k.1.1
  position := fun _ _ => true

def roster : PieceRoster G m (keys j q).length where
  free := fun _ => 3
  job a := D.arm ((keys j q).get a)

def pending : List (Fin j × Fin n) :=
  (DPair.addresses j q).map fun a => (a.1,D.idx a.1 a.2)

theorem pending_nodup : D.pending.Nodup := by
  apply List.pairwise_map.mpr
  refine DPair.addresses_nodup.imp ?_
  rintro ⟨i,a⟩ ⟨k,b⟩ ne h
  have x := congrArg Prod.fst h
  change i=k at x
  subst k
  have e : D.idx i a=D.idx i b := congrArg Prod.snd h
  exact ne (congrArg (Prod.mk i) (D.idx_inj i e))

theorem pending_length : D.pending.length=j*q := by
  simp [pending,DPair.addresses,List.length_flatMap,DegreeLedger.sum_map_const,Nat.mul_comm]

theorem roster_position (x : AtomChoice D.roster.templates) : D.roster.positionLegal x := by
  intro z
  rfl

end DBook
end BHPT.PathCase
