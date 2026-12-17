module
public import BHPT.SmallCoreExceptionalSpreadPay

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open Assisted DiffuseOwner

variable {m w : Nat} {F : Family m} {H : Graph w}
variable {live : (i : Fin m)→List (Fin (F i).order)}
variable (f : (i : Fin m)→PartialEmbedding (F i).graph H (live i))
variable (sites : (i : Fin m)→List (Fin (F i).order))
variable (label : Fin m→Fin w)

abbrev OriginalAux (F : Family m) := (i : Fin m) × (Fin (F i).order×Fin (F i).order)

def auxRows (i : Fin m) : List (Fin (F i).order×Fin (F i).order) :=
  ticketRoster (F i) (live i) (fun u => tipCount (F i) u) (sites i)

def auxTape : List (OriginalAux F) :=
  (List.finRange m).flatMap (fun i => (auxRows (live:=live) sites i).map (Sigma.mk i))

theorem aux_exact {e : OriginalAux F} :
    e∈auxTape (live:=live) sites ↔ e.2∈auxRows (live:=live) sites e.1 := by
  obtain ⟨i,v⟩ := e
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨a,am,e⟩ := List.mem_map.mp hj
    have eq : j=i := congrArg Sigma.fst e
    subst j
    cases e
    exact am
  · intro h
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨v,h,rfl⟩⟩

theorem aux_distinct (sND : ∀ i,(sites i).Nodup) : (auxTape (live:=live) sites).Nodup := by
  unfold auxTape
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map _ (fun _ _ ne eq => ne (eq_of_heq (Sigma.mk.inj eq).2))
      (tickets_nodup (F i) (live i) _ (sND i))
  · apply (List.nodup_finRange m).imp
    intro i j no a ah b bh eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ah
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp bh
    exact no (congrArg Sigma.fst eq)

abbrev auxAt (e : Fin (auxTape (live:=live) sites).length) : OriginalAux F :=
  (auxTape (live:=live) sites).get e

theorem aux_at_rows (e : Fin (auxTape (live:=live) sites).length) :
    (auxAt sites e).2∈auxRows (live:=live) sites (auxAt sites e).1 :=
  (aux_exact sites).mp (List.get_mem _ _)

theorem aux_at_spec (e : Fin (auxTape (live:=live) sites).length) :
    (auxAt sites e).2.1∈sites (auxAt sites e).1 ∧
    (auxAt sites e).2.2∈withheldLeaves (F (auxAt sites e).1).graph (auxAt sites e).2.1 ∧
    (auxAt sites e).2.2∉live (auxAt sites e).1 :=
  ticket_spec (aux_at_rows sites e)

variable (address : (i : Fin m)→{u : Fin (F i).order // u∈sites i}→Fin m)

def nativeAuxGraph : BipartiteCopies m m (auxTape (live:=live) sites).length :=
  ⟨fun e => (auxAt sites e).1,
   fun e => address (auxAt sites e).1 ⟨(auxAt sites e).2.1,(aux_at_spec sites e).1⟩⟩

private def sourceAt (i : Fin m) (e : {e : Fin (auxTape (live:=live) sites).length //
    (nativeAuxGraph (live:=live) sites address).left e=i}) :
    Fin (F i).order×Fin (F i).order :=
  e.property ▸ (auxAt sites e.val).2

private theorem sourceAt_exact (i : Fin m) (e : {e : Fin (auxTape (live:=live) sites).length //
    (nativeAuxGraph (live:=live) sites address).left e=i}) :
    (⟨i,sourceAt (live:=live) sites address i e⟩ : OriginalAux F)=auxAt sites e.val := by
  obtain ⟨e,eq⟩ := e
  change (auxAt sites e).1=i at eq
  subst i
  rfl

/-- Enumerate the actual unused original tips at the already placed
spread auxiliary sites. Every parallel copy is exactly one native
original leaf, with its literal physical right address. -/
def actual_spread_tape (sND : ∀ i,(sites i).Nodup) (old : ∀ i u,u∈sites i→u∈live i)
    (placed : ∀ i (u : {x : Fin (F i).order // x∈sites i}),
      (f i).image u.val=label (address i u)) :
    NativeTape (G:=nativeAuxGraph (live:=live) sites address) f label where
  source := sourceAt (live:=live) sites address
  ownerLive := by
    intro i e
    have a := sourceAt_exact (live:=live) sites address i e
    have hit := aux_at_spec sites e.val
    rw [←a] at hit
    exact old i _ hit.1
  originalTip := by
    intro i e
    have a := sourceAt_exact (live:=live) sites address i e
    have hit := aux_at_spec sites e.val
    rw [←a] at hit
    exact hit.2.1
  unusedTip := by
    intro i e
    have a := sourceAt_exact (live:=live) sites address i e
    have hit := aux_at_spec sites e.val
    rw [←a] at hit
    exact hit.2.2
  uniqueTip := by
    intro i e k same
    have l := sourceAt_exact (live:=live) sites address i e
    have r := sourceAt_exact (live:=live) sites address i k
    have a := aux_at_spec sites e.val
    have b := aux_at_spec sites k.val
    rw [←l] at a
    rw [←r] at b
    have src := original_tip_injective a.2.1 b.2.1 same
    have eq := l.symm.trans ((congrArg (Sigma.mk i) src).trans r)
    exact Subtype.ext (Fin.ext ((aux_distinct sites sND).eq_of_getElem_eq _ _ eq))
  placed := by
    intro i e
    have eq := sourceAt_exact (live:=live) sites address i e
    have pp := placed (auxAt sites e.val).1 ⟨_,(aux_at_spec sites e.val).1⟩
    change (f (auxAt sites e.val).1).image (auxAt sites e.val).2.1=
      label ((nativeAuxGraph (live:=live) sites address).right e.val) at pp
    exact (congrArg (fun u : OriginalAux F => (f u.1).image u.2.1) eq).trans pp

end BHPT.SmallCore.ExceptionalSpread
