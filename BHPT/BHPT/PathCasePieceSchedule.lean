module
public import BHPT.PathCasePieceInverse

@[expose] public section

/-! From the measured line pools and original immutable endpoints to
the exact admissible native atom menu used by both matching tables. -/

namespace BHPT.PathCase.Piece
open BHPT.AtomPrep
open PathEnumeration

variable {v g u : Nat} {G : Graph v} (C : Piece G g u)

def inside (i : Fin u) : Fin (u+2) := ⟨i.val+1,by have h := i.isLt; omega⟩

def pool (i : Fin (u+2)) : List (Fin v) :=
  if h0 : i.val=0 then [C.start]
  else if hn : i.val=u+1 then [C.stop]
  else (List.finRange v).filter fun x =>
    C.free x && C.position ⟨i.val-1,by have h := i.isLt; omega⟩ x

theorem pool_distinct (i : Fin (u+2)) : (C.pool i).Nodup := by
  unfold pool
  split
  · simp
  · split
    · simp
    · exact (List.nodup_finRange _).filter _

@[simp] theorem pool_start : C.pool 0=[C.start] := by simp [pool]
@[simp] theorem pool_stop : C.pool (Fin.last (u+1))=[C.stop] := by simp [pool]

theorem pool_inside (i : Fin u) (x : Fin v) :
    x∈C.pool (inside i) ↔ C.free x=true ∧ C.position i x=true := by
  have h0 : (inside i).val≠0 := by change i.val+1≠0; omega
  have h1 : (inside i).val≠u+1 := by change i.val+1≠u+1; have h := i.isLt; omega
  rw [pool,dite_eq_right h0,dite_eq_right h1]
  simp only [List.mem_filter,List.mem_finRange,Bool.and_eq_true,true_and]
  rfl

def outerSites : List (Fin (u+2)×Fin v) := [(0,C.start),(Fin.last (u+1),C.stop)]

theorem outer_good (u0 : 0<u) :
    Good (PathMenu.line (u+1)) G C.pool C.outerSites := by
  have q : (0:Fin (u+2))≠Fin.last (u+1) := fun h => by
    have e := congrArg Fin.val h
    change 0=u+1 at e
    omega
  refine ⟨by simp [outerSites,q],by simp [outerSites,C.apart],?_,?_⟩
  · intro x h
    simp only [outerSites,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp
  · intro x hx y hy e
    simp only [outerSites,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      have z := PathMenu.line_adj e <;> simp at z <;> omega

def schedule (u0 : 0<u) : Schedule (PathMenu.line (u+1)) G C.pool where
  next := (List.finRange u).map inside
  fixed := C.outerSites
  legal := C.outer_good u0
  positions := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_),?_,?_⟩
    · intro a b neq e
      exact neq (Fin.ext (Nat.add_right_cancel (congrArg Fin.val e)))
    · have z : (0:Fin (u+2))≠Fin.last (u+1) := fun h => by
        have e := congrArg Fin.val h
        change 0=u+1 at e
        omega
      simp [outerSites,z]
    · intro a ha b hb eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      simp only [outerSites,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl <;> have e := congrArg Fin.val eq <;>
        have l := x.isLt <;> simp [inside] at e <;> omega
  complete := by
    intro a
    have l := a.isLt
    by_cases e : a.val=0
    · exact List.mem_append_right _ (by have x : a=0 := Fin.ext e; simp [x,outerSites])
    · by_cases z : a.val=u+1
      · exact List.mem_append_right _ (by have x : a=Fin.last (u+1) := Fin.ext z; simp [x,outerSites])
      · have k : a.val-1<u := by omega
        exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨a.val-1,k⟩,List.mem_finRange _,Fin.ext (by
          change a.val-1+1=a.val; omega)⟩)

def scheduledRun (E : Edge.Embedding (u+2) v)
    (h : ∀ x y,(PathMenu.line (u+1)).Adj x y → G.Adj (E.toFun x) (E.toFun y)) :
    Run G (u+1) := ⟨E.toFun,E.injective,fun i => h _ _ (PathMenu.line_step _ i)⟩

def tableAtom (u0 : 0<u) (E : Edge.Embedding (u+2) v) (h : (C.schedule u0).Fits E) :
    AtomRealization C.template :=
  C.ofRun (scheduledRun E h.2.1)
    (h.2.2 (0,C.start) (by simp [schedule,outerSites]))
    (h.2.2 (Fin.last (u+1),C.stop) (by simp [schedule,outerSites]))
    (fun i => (C.pool_inside i _).mp (h.1 (inside i)) |>.1)

theorem tableAtom_valid (u0 : 0<u) (E : Edge.Embedding (u+2) v) (h : (C.schedule u0).Fits E) :
    C.positionLegal (C.tableAtom u0 E h) :=
  C.ofRun_position _ _ _ _ (fun i => (C.pool_inside i _).mp (h.1 (inside i)) |>.2)

theorem tableAtom_label (u0 : 0<u) (E : Edge.Embedding (u+2) v) (h : (C.schedule u0).Fits E)
    (i : Fin (u+2)) : (C.run (C.tableAtom u0 E h)).site i=E.toFun i := by
  exact C.ofRun_site _ _ _ _ i

noncomputable def actualCandidates (u0 : 0<u) : List (AtomRealization C.template) :=
  (C.schedule u0).table.attach.map fun E => C.tableAtom u0 E.val ((C.schedule u0).table_spec E.val |>.mp E.property)

theorem actualCandidates_length (u0 : 0<u) :
    (C.actualCandidates u0).length=(C.schedule u0).table.length := by simp [actualCandidates]

theorem actualCandidates_nodup (u0 : 0<u) :
    (C.actualCandidates u0).Nodup := by
  let S := C.schedule u0
  have t : S.table.Nodup := S.table_nodup C.pool_distinct
  have e : (S.table.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have d : S.table.attach.Nodup :=
    (List.pairwise_map.mp e).imp fun ne h => ne (congrArg Subtype.val h)
  refine List.pairwise_map.mpr (d.imp ?_)
  intro E E' ne z
  apply ne
  apply Subtype.ext
  have h (i : Fin (u+2)) : E.val.toFun i=E'.val.toFun i := by
    have w := congrArg (fun a => (C.run a).site i) z
    simpa only [tableAtom_label] using w
  have ext {a b : Nat} (L R : Edge.Embedding a b) (h : ∀ i,L.toFun i=R.toFun i) : L=R := by
    cases L
    cases R
    congr
    exact funext h
  exact ext _ _ h

theorem all_candidates_legal (u0 : 0<u) (R : AtomRealization C.template)
    (h : R∈C.actualCandidates u0) : C.positionLegal R := by
  obtain ⟨E,_,rfl⟩ := List.mem_map.mp h
  exact C.tableAtom_valid _ _ _

end BHPT.PathCase.Piece
