module
public import BHPT.PathChestChainRole

@[expose] public section

/-! Exact slot price on either side of a real fixed-path table.
A zero quote occurs only when its own pool, or an incident fixed
anchor edge, excludes the site. -/
namespace BHPT.PathCase.StageG.Chain
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {v g k : Nat} {G : Graph v} (C : Piece G g (k+3))
open BHPT.AtomPrep.BulkPattern

variable (i : Fin (k+3)) (x : Fin v)

def slotLock := [(Piece.inside i,x)]

def slotAllowed : Prop :=
  x∈C.pool (Piece.inside i) ∧ (i.val=0 → G.Adj x C.start) ∧
    (i.val=k+2 → G.Adj x C.stop)

def slotRank (i : Fin (k+3)) :=
  (exposed (PathMenu.line (k+4)) [Piece.inside i] [0,Fin.last (k+4)]).length

theorem slot_read (R : AtomRealization C.template) :
    fits (single (k+3) i.val x) R.tuple = decide ((C.run R).site (Piece.inside i)=x) := by
  have s : R.tuple.length=(k+3) := R.tuple_length
  have h : i.val<R.tuple.length := by rw [s]; exact i.isLt
  have e := fits_single R.tuple i.val x h
  rw [List.getElem?_eq_getElem h] at e
  have k : R.tuple[i.val]=(C.run R).site (Piece.inside i) := by
    simp only [AtomRealization.tuple,List.getElem_ofFn]
    have z : lineLabel (k+3) (Piece.inside i) = Fin.castAdd 2 i := by
      have iv : (Piece.inside i).val=i.val+1 := rfl
      rw [lineLabel,dite_eq_right (by omega),dite_eq_right (by omega)]
      exact Fin.ext (show i.val+1-1=i.val by omega)
    change _ = R.embedding.toFun (lineLabel (k+3) (Piece.inside i))
    rw [z]
  rw [k,s] at e
  simpa only [Option.some.injEq] using e

theorem slot_count :
    ((C.actualCandidates (by omega)).countP fun R => fits (single (k+3) i.val x) R.tuple) =
      (C.schedule (by omega)).table.countP (fun E => fitsLock (slotLock i x) E.toFun) := by
  let p := fun P : Edge.Embedding (k+5) v => fitsLock (slotLock i x) P.toFun
  rw [Piece.actualCandidates,List.countP_map]
  have q := List.countP_attach (l:=(C.schedule (by omega)).table) (p:=p)
  rw [←q]
  apply List.countP_congr
  intro k _
  simp only [Function.comp_def,p,slot_read,Piece.tableAtom_label,slotLock,fitsLock,
    List.all_cons,List.all_nil,Bool.and_true]

theorem slot_gate (U : Edge.Embedding (k+5) v) (m : U∈(C.schedule (by omega)).table)
    (hit : fitsLock (slotLock i x) U.toFun=true) : slotAllowed C i x := by
  obtain ⟨p,e,t⟩ := ((C.schedule (by omega)).table_spec _).mp m
  simp only [slotLock,fitsLock,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq] at hit
  subst x
  refine ⟨p _,?_,?_⟩
  · intro h
    have a : U.toFun 0=C.start := t (0,C.start) (by simp [Piece.schedule,Piece.outerSites])
    have eq : Piece.inside i = (0:Fin (k+4)).succ := Fin.ext (by change i.val+1=1; omega)
    rw [←a,eq]
    exact G.adj_symm (e _ _ (PathMenu.line_step _ 0))
  · intro h
    have a : U.toFun (Fin.last (k+4))=C.stop :=
      t (Fin.last (k+4),C.stop) (by simp [Piece.schedule,Piece.outerSites])
    have eq : Piece.inside i = (Fin.last (k+3)).castSucc := Fin.ext
      (by change i.val+1=k+3; omega)
    rw [←a,eq]
    exact e _ _ (PathMenu.line_step _ (Fin.last (k+3)))

open Classical in
noncomputable def slotQuote (w d l h : Rat) :=
  if slotAllowed C i x then lockPrice k w d l h 1 (slotRank i) else 0

theorem slot_band {w d l h : Rat} (H : PoolWindow C w d l h) (s : sealedEnds C) :
    slotQuote C i x w d l h ≤ lockMass C (slotLock i x) ∧
    lockMass C (slotLock i x) ≤ slotQuote C i x w d h l := by
  unfold slotQuote
  by_cases ok : slotAllowed C i x
  · have own : (slotLock i x).map Prod.fst⊆(C.schedule (by omega)).next := by
      intro f k
      have eq : f=Piece.inside i := List.mem_singleton.mp k
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,eq.symm⟩
    have iv : (Piece.inside i).val=i.val+1 := rfl
    have legal := extend_old C s ok.1 (by omega) (by omega)
      (fun j => ok.2.1 (by omega)) (fun j => ok.2.2 (by omega))
    rw [ite_eq_left ok,ite_eq_left ok]
    exact lock_band C H _ own legal
  · have e : (C.schedule (by omega)).table.countP
        (fun U => fitsLock (slotLock i x) U.toFun)=0 :=
      List.countP_eq_zero.mpr (fun U m h => ok (slot_gate C i x U m h))
    simp only [ite_eq_right ok,lockMass,Schedule.uniform,e,Rat.natCast_ofNat,Rat.div_def,
      Rat.zero_mul,Rat.le_refl,and_self]

end BHPT.PathCase.StageG.Chain
