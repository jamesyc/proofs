module
public import BHPT.SmallCoreAssistedGuardReplay

@[expose] public section

namespace BHPT.SmallCore.Assisted

def noLoops (E : DirectedSystem w) : Prop := ∀ a∈E,a.1≠a.2

def orientedDebit (E : DirectedSystem w) (no : noLoops E) : List (Edge w) :=
  E.attach.map (fun a => Edge.ofDistinct a.val.1 a.val.2 (no a.val a.property))

theorem paid_arc {E : DirectedSystem w} (no : noLoops E) {x y : Fin w}
    (arc : (x,y)∈E) : Edge.ofDistinct x y (no (x,y) arc)∈orientedDebit E no :=
  List.mem_map.mpr ⟨⟨(x,y),arc⟩,List.mem_attach _ _,rfl⟩

theorem incident_debit_name {E : DirectedSystem w} (no : noLoops E) {x y : Fin w} :
    Orientation.name (x,y)∈(orientedDebit E no).map Subtype.val↔incidentTo E x y := by
  constructor
  · intro paid
    obtain ⟨e,em,eq⟩ := List.mem_map.mp paid
    obtain ⟨a,_,same⟩ := List.mem_map.mp em
    have eq' : Orientation.name (a.val.1,a.val.2)=Orientation.name (x,y) :=
      (Leaf.name_ofDistinct _).symm.trans ((congrArg Subtype.val same).trans eq)
    rcases Leaf.sorted_name_inj eq' with ⟨p,q⟩|⟨p,q⟩
    · have k : a.val=(x,y) := Prod.ext p q
      exact .inl (k ▸ a.property)
    · have k : a.val=(y,x) := Prod.ext p q
      exact .inr (k ▸ a.property)
  · intro h
    rcases h with h|h
    · exact List.mem_map.mpr ⟨_,paid_arc no h,Leaf.name_ofDistinct _⟩
    · exact List.mem_map.mpr ⟨_,paid_arc no h,(Leaf.name_ofDistinct _).trans
        (Orientation.name_swap (x,y))⟩

theorem true_adapter_fresh {E : DirectedSystem w} (no : noLoops E)
    {B : Graph w} {paid : List (Edge w)} (sub : orientedDebit E no⊆paid)
    {x y : Fin w} (h : (debitForest B paid).Adj x y) : ¬incidentTo E x y := by
  intro incident
  obtain ⟨e,em,eq⟩ := List.mem_map.mp ((incident_debit_name no).mpr incident)
  have name : (Edge.ofDistinct x y ((debitForest B paid).adj_ne h)).val=Orientation.name (x,y) :=
    Leaf.name_ofDistinct _
  have exactE : Edge.ofDistinct x y ((debitForest B paid).adj_ne h)=e :=
    Subtype.ext (name.trans eq.symm)
  exact (mem_debitForest.mp (Graph.mem_edge_of_adj _ h)).2 (exactE.symm ▸ sub em)

private theorem paid_degree_literal {E : DirectedSystem w} (no : noLoops E) (x : Fin w) :
    (debitTargets (orientedDebit E no) x).length=outDegree E x+inDegree E x := by
  classical
  have ep (r : {r // r∈E}) :
      Graph.incident x (Edge.ofDistinct r.val.1 r.val.2 (no r.val r.property)) =
        decide (x=r.val.1 ∨ x=r.val.2) := by
    apply Bool.eq_iff_iff.mpr
    unfold Graph.incident Edge.ofDistinct
    split <;> simp only [Edge.low,Edge.high,decide_eq_true_eq] <;> grind
  have h : (debitTargets (orientedDebit E no) x).length=
      (E.filter (fun r => decide (x=r.1 ∨ x=r.2))).length := by
    rw [debitTargets,List.length_map,orientedDebit,List.filter_map,List.length_map]
    have e := List.filter_congr (l:=E.attach) (fun r _ => ep r)
    change (List.filter (fun a : {r // r∈E} => Graph.incident x
      (Edge.ofDistinct a.val.1 a.val.2 (no _ a.property))) E.attach).length=_
    rw [e]
    have h := congrArg List.length
      (List.filter_map (f:=Subtype.val) (l:=E.attach) (p:=fun r : Fin w×Fin w => decide (x=r.1 ∨ x=r.2)))
    simpa only [List.attach_map_subtype_val,List.length_map,Function.comp_def] using h.symm
  rw [h]
  unfold inDegree outDegree usage
  have part : ∀ L : DirectedSystem w, noLoops L →
      (List.filter (fun r => decide (x=r.1 ∨ x=r.2)) L).length=
        (List.filter (fun r => decide (r.1=x)) L).length+
          (List.filter (fun r => decide (r.2=x)) L).length := by
    intro L hp
    induction L with
    | nil => rfl
    | cons a R ih =>
      have chunk := ih (fun z zm => hp z (List.mem_cons_of_mem _ zm))
      by_cases l : a.1=x <;> by_cases r : a.2=x
      · exact False.elim (hp a List.mem_cons_self (l.trans r.symm))
      · have ok : x=a.1 ∨ x=a.2 := .inl l.symm
        simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left ok,ite_eq_left l,
          ite_eq_right r,List.length_cons]
        omega
      · have ok : x=a.1 ∨ x=a.2 := .inr r.symm
        simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left ok,ite_eq_right l,
          ite_eq_left r,List.length_cons]
        omega
      · have ok : ¬(x=a.1 ∨ x=a.2) := fun h => h.elim (fun h => l h.symm) (fun h => r h.symm)
        simp only [List.filter_cons,decide_eq_true_eq,ite_eq_right ok,ite_eq_right l,ite_eq_right r]
        exact chunk
  exact part E no

theorem guard_physical_degrees {pending : List (Fin w×Fin w)} {E : DirectedSystem w}
    {q r : Nat} (state : GuardRun pending E q r) (no : noLoops E) :
    (∀ x,(debitTargets (orientedDebit E no) x).length≤q/3+q/1000+r) ∧
      (∀ s∈pending,(debitTargets (orientedDebit E no) s.1).length≤r ∧
        (debitTargets (orientedDebit E no) s.2).length≤r) := by
  constructor
  · intro x
    rw [paid_degree_literal no x]
    have o := state.outgoing x
    have i := state.incoming x
    omega
  · intro s sm
    have n := state.never s sm
    have p (x : Fin w) (quiet : neverCenter E x) :
        (debitTargets (orientedDebit E no) x).length≤r := by
      rw [paid_degree_literal no x]
      have z : outDegree E x=0 := zero_usage E x quiet
      rw [z,Nat.zero_add]
      exact state.incoming x
    exact ⟨p s.1 n.1,p s.2 n.2⟩

end BHPT.SmallCore.Assisted
