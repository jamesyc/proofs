module
public import BHPT.SmallCoreSelectedJointLoad

@[expose] public section
namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner RegularGreedy
variable {T : Tree} {H : Graph w} {L : List (Fin T.order)} {f : PartialEmbedding T.graph H L}

theorem paid_cells {steps : List (CoreMove T.order)} (R : CoreRun T H L f steps)
    (sel aux : List (Fin T.order)) (cell : Fin T.order→List (Fin w)) (stayed : inCells cell R)
    (tr : List (Fin w)) (es : List (NamedEvent T w)) (out : Placed f steps)
    (read : (CoreRun.lightTape sel aux R).read tr=some (es,out)) :
    ∀ u∈sampled steps,out.frame.image u∈cell u := by
  induction R generalizing tr es with
  | finish => exact fun _ h=>False.elim (List.not_mem_nil h)
  | @donor old f rest x a new free edge next ih =>
    let move := Placed.extend (rest:=rest) new free edge false
    change (((CoreRun.lightTape sel aux next).mapFinal move).read tr)=some (es,out) at read
    rw [Tape.map_read move (CoreRun.lightTape sel aux next) tr] at read
    cases eq : (CoreRun.lightTape sel aux next).read tr with
    | none => simp [eq] at read
    | some p =>
      obtain ⟨events,fin⟩ := p
      simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
      rcases read with ⟨rfl,rfl⟩
      exact ih stayed tr events fin eq
  | @center old f rest x A new pos nd legal next ih =>
    cases tr with
    | nil => contradiction
    | cons a tail =>
      by_cases h : a∈A
      · let k : {x // x∈A} := ⟨a,h⟩
        let move := Placed.extend (rest:=rest) new (legal k).1 (legal k).2 true
        let ev : NamedEvent T w := ⟨x,a,tipCount T x,siteBook f sel aux⟩
        change (if h : a∈A then _ else none)=some (es,out) at read
        simp only [dite_eq_left h] at read
        change Option.map (fun (q : List (NamedEvent T w) × Placed f ((x,true)::rest)) => (ev::q.1,q.2))
          (((CoreRun.lightTape sel aux (next k)).mapFinal move).read tail)=some (es,out) at read
        rw [Tape.map_read move (CoreRun.lightTape sel aux (next k)) tail] at read
        cases eq : (CoreRun.lightTape sel aux (next k)).read tail with
        | none => simp [eq] at read
        | some p =>
          obtain ⟨events,fin⟩ := p
          simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
          rcases read with ⟨rfl,rfl⟩
          intro u um
          change u∈x::sampled rest at um
          rcases List.mem_cons.mp um with rfl|mem
          · have seen := fin.kept u List.mem_cons_self
            change fin.frame.image u∈cell u
            rw [seen]
            simpa using (show a∈cell u from stayed.1 h)
          exact ih k (stayed.2 k) tail events fin eq u mem
      · change (if h : a∈A then _ else none)=some (es,out) at read
        simp only [dite_eq_right h] at read
        contradiction

theorem greedy_cells {S : Fin w→Nat} {floor : Nat} {moves : List (Move w)}
    {sel : List (Fin T.order)} {cell : Fin T.order→List (Fin w)}
    (bill : HeavyCellMatch (T:=T) cell floor moves sel) (law : Legal S moves)
    (image : Fin T.order→Fin w) (exact : sel.map image=moves.map Move.host) :
    ∀ u∈sel,image u∈cell u := by
  induction bill generalizing S with
  | nil => exact fun _ h=>False.elim (List.not_mem_nil h)
  | @cons e x L xs init tail ih =>
    cases law with
    | step _ _ _ mem _ lt =>
      have eq := List.cons.inj exact
      intro u um
      rcases List.mem_cons.mp um with rfl|later
      · rw [eq.1]
        exact init.1 mem
      exact ih lt eq.2 u later
end BHPT.SmallCore.ExceptionalSelected.Light
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch BalancedSchedule

variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
    {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n Paper.R Paper.δ β p qual)
    (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "q₀" => (A.U.length+Z.exceptionPassive.length)

namespace SelectedInputFamily
variable (V : Z.SelectedInputFamily A)
local notation "K" => (A.U.length)
local notation "U" => A.U
local notation "W" => Z.restLabels
local notation "Ix" => (Fin A.U.length)
local notation "T" => (fun i : Fin A.U.length => Z.exceptionalFamily (A.U.get i))
local notation "J" => (10^33:Nat)

open HeavyDateRoster ExceptionalSelected.Light
variable {paint : (i : Fin A.U.length)→Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3} {floor : Nat}
    {first last : Z.HeavyWorld A.U.length} {start stop : Z.LightWorld (t:=A.U.length)}
    (H : TracedRun Z (V.roster Z A paint) (cells Z A) A.U Z.restLabels floor (V.heavyIds Z A) first last)
    (L : Z.LightRun (jobs Z (V.roster Z A paint) (cells Z A)) A.U Z.restLabels (V.lightIds Z A) start stop)

local notation "Rows" => (Σ i,CompletedRow Z (V.roster Z A paint) (cells Z A) U W i)

open RegularGreedy

def Oriented (r : Rows) : Prop :=
    ∀ u∈(V.row r.1).date.selected,r.2.placed.image u∈cells Z A (paint r.1 u)

theorem heavy_oriented : ∀ r∈H.completed Z,V.Oriented Z A r := by
  generalize V.heavyIds Z A = I at H
  induction H with
  | done => exact fun _ h=>False.elim (List.not_mem_nil h)
  | @add i I S U₁ ban row rest ih =>
    rw [TracedRun.completed]
    intro r rm
    rcases List.mem_cons.mp rm with rfl|later
    · intro u um
      exact greedy_cells row.paid.framed row.paid.greedy row.paid.placement.image row.paid.readback
        u ((V.row i).date.sampled_todo.mem_iff.mpr um)
    exact ih r later

theorem light_oriented : ∀ r∈L.completedRows Z last.pairs,V.Oriented Z A r := by
  generalize V.lightIds Z A = I at L
  induction L with
  | done => exact fun _ h=>False.elim (List.not_mem_nil h)
  | @step i I S U₁ qBan wBan C B rest ih =>
    rw [LightRun.completedRows]
    intro r rm
    rcases List.mem_cons.mp rm with rfl|later
    · intro u um
      let job := jobs Z (V.roster Z A paint) (cells Z A) i
      exact paid_cells C.walk job.originalSelected job.originalAux job.cell C.namedCells
        B.original.draws B.original.events B.original.last B.original.read
        u ((V.row i).date.sampled_todo.mem_iff.mpr um)
    exact ih r later

variable {k : Nat} (X : Z.OriginalSelectedCompletion A V.row k)
    (f : ∀ i,CompletedRow Z (V.roster Z A paint) (cells Z A) A.U Z.restLabels i)
    (member : ∀ i,⟨i,f i⟩∈V.joinedDone Z A H L)
    (same : ∀ i u,(X.placed i).image u=(f i).placed.image u)



include member same in
theorem joined_oriented (i u) (um : u∈(V.row i).date.selected) (x : Ix)
    (atx : (X.placed i).image u=(U).get x) : paint i u=physicalCell x := by
  have h : V.Oriented Z A ⟨i,f i⟩ := (List.mem_append.mp (member i)).elim
    (V.heavy_oriented Z A H _) (V.light_oriented Z A (last:=last) L _)
  have mem : (f i).placed.image u∈cells Z A (paint i u) := h u um
  rw [←same,atx] at mem
  obtain ⟨y,ym,eq⟩ := List.mem_map.mp mem
  have nd := (List.nodup_append.mp (active_geometry Z A.peel).1).1
  have ey : y=x := Fin.ext (nd.eq_of_getElem_eq y.isLt x.isLt eq)
  subst y
  exact (mem_cellRoster.mp ym).symm

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
