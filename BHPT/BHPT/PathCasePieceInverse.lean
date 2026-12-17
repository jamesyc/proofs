module
public import BHPT.PathCasePathQuotient
public import BHPT.PathCaseFMenu
public import BHPT.PathCasePiece

@[expose] public section

/-! Convert the ordered line to the exact native atom footprint:
interior roles and actual edges, with two original fixed anchors. -/

namespace BHPT.PathCase
open BHPT.AtomPrep

def timeLabel (u : Nat) (i : Fin (u+2)) : Fin (u+2) :=
  if h : i.val<u then ⟨i.val+1,by omega⟩
  else if e : i.val=u then 0
  else Fin.last (u+1)

@[simp] theorem time_lineLabel (u : Nat) (i : Fin (u+2)) :
    timeLabel u (lineLabel u i)=i := by
  have z := i.isLt
  by_cases a : i.val=0 <;> by_cases b : i.val=u+1
  · omega
  · apply Fin.ext
    simp [lineLabel,timeLabel,a,Nat.lt_irrefl]
  · apply Fin.ext
    have h : ¬u+1<u := by omega
    have e : u+1≠u := by omega
    simp [lineLabel,timeLabel,b,h]
  · apply Fin.ext
    have e : i.val-1<u := by omega
    simp [lineLabel,timeLabel,a,b,e]
    omega

@[simp] theorem line_timeLabel (u : Nat) (i : Fin (u+2)) :
    lineLabel u (timeLabel u i)=i := by
  have z := i.isLt
  by_cases a : i.val<u
  · have nz : i.val+1≠0 := by omega
    have nt : i.val+1≠u+1 := by omega
    unfold timeLabel
    rw [dite_eq_left a]
    apply Fin.ext
    simp [lineLabel,Nat.ne_of_lt a]
  · by_cases b : i.val=u
    · unfold timeLabel
      rw [dite_eq_right a,dite_eq_left b]
      apply Fin.ext
      simp [lineLabel,b]
    · have e : i.val=u+1 := by omega
      unfold timeLabel
      rw [dite_eq_right a,dite_eq_right b]
      apply Fin.ext
      simp [lineLabel,e]

namespace Piece
variable {u v g : Nat} {G : Graph v} (C : Piece G g u)

theorem time_free (i : Fin u) :
    timeLabel u (Fin.castAdd 2 i)=⟨i.val+1,by have a := i.isLt; omega⟩ := by
  unfold timeLabel
  have b : (Fin.castAdd 2 i).val<u := i.isLt
  rw [dite_eq_left b]
  rfl

theorem time_anchor (i : Fin 2) :
    timeLabel u (Fin.natAdd u i) = if i.val=0 then 0 else Fin.last (u+1) := by
  have upper := i.isLt
  have a : ¬(Fin.natAdd u i).val<u := by change ¬u+i.val<u; omega
  have b : (Fin.natAdd u i).val=u ↔ i.val=0 := by change u+i.val=u↔i.val=0; omega
  by_cases e : i.val=0
  · rw [timeLabel,dite_eq_right a,dite_eq_left (b.mpr e),ite_eq_left e]
  · rw [timeLabel,dite_eq_right a,dite_eq_right (fun h => e (b.mp h)),ite_eq_right e]

def ofRun (R : Run G (u+1)) (start : R.site 0=C.start)
    (finish : R.site (Fin.last (u+1))=C.stop)
    (free : ∀ i : Fin u,C.free (R.site ⟨i.val+1,by have h := i.isLt; omega⟩)=true) :
    AtomRealization C.template where
  embedding := ⟨fun i => R.site (timeLabel u i), fun eq => by
    have h := R.inj eq
    simpa only [line_timeLabel] using congrArg (lineLabel u) h⟩
  attends := by
    intro i
    change R.site (timeLabel u (Fin.natAdd u i))=(if i.val=0 then C.start else C.stop)
    rw [time_anchor]
    by_cases e : i.val=0
    · simpa only [ite_eq_left e] using start
    · simpa only [ite_eq_right e] using finish
  slotsAllowed := by
    intro i
    change C.free (R.site (timeLabel u (Fin.castAdd 2 i)))=true
    rw [time_free]
    exact free i
  edgesAllowed := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    apply decide_eq_true
    rw [line_emb_edge]
    simpa only [time_lineLabel,Run.edge] using R.edge_mem_graph i

theorem ofRun_site (R : Run G (u+1)) (start finish free) (i : Fin (u+2)) :
    (C.run (C.ofRun R start finish free)).site i=R.site i := by
  change R.site (timeLabel u (lineLabel u i))=R.site i
  rw [time_lineLabel]

theorem ofRun_position (R : Run G (u+1)) (start finish free)
    (mask : ∀ i : Fin u,C.position i (R.site ⟨i.val+1,by have h := i.isLt; omega⟩)=true) :
    C.positionLegal (C.ofRun R start finish free) := by
  intro i
  change C.position i (R.site (timeLabel u (Fin.castAdd 2 i)))=true
  rw [time_free]
  exact mask i

theorem run_free (R : AtomRealization C.template) (i : Fin u) :
    C.free ((C.run R).site ⟨i.val+1,by have h := i.isLt; omega⟩)=true := by
  have e : (⟨i.val+1,by have h := i.isLt; omega⟩:Fin (u+2))=timeLabel u (Fin.castAdd 2 i) :=
    (time_free i).symm
  rw [e]
  change C.free (R.embedding.toFun (lineLabel u (timeLabel u (Fin.castAdd 2 i))))=true
  rw [line_timeLabel]
  exact R.slotsAllowed i

theorem run_role (R : AtomRealization C.template) (ok : C.positionLegal R) (i : Fin u) :
    C.position i ((C.run R).site ⟨i.val+1,by have h := i.isLt; omega⟩)=true := by
  have e : (⟨i.val+1,by have h := i.isLt; omega⟩:Fin (u+2))=timeLabel u (Fin.castAdd 2 i) :=
    (time_free i).symm
  rw [e]
  change C.position i (R.embedding.toFun (lineLabel u (timeLabel u (Fin.castAdd 2 i))))=true
  rw [line_timeLabel]
  exact ok i

end Piece
end BHPT.PathCase
