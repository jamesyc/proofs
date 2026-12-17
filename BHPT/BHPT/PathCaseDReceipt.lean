module
public import BHPT.PathCaseDBook

@[expose] public section

/-! Real Stage D payment and residual debit. The two four-edge arms
can be put around the original three-edge chest request, with all
their sites in the actual forbidden mask for the later middle piece. -/

namespace BHPT.PathCase.DBook
open BHPT.AtomPrep BHPT.SmallCore

variable {n m j q : Nat} {L : SideLayout n}
  {G : Graph (hostOrder n)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C n}
  (D : DBook A L G j q) (P : PaidOrdinaryAtoms D.roster.templates)

noncomputable def route (i : Fin j) (a : Fin q) (s : Bool) : Run G 4 :=
  D.roster.paidRun P (ord ((i,a),s))

@[simp] theorem left_start (i : Fin j) (a : Fin q) :
    (D.route P i a false).site 0=D.old i a false := by
  refine (D.roster.paid_start P (ord ((i,a),false))).trans ?_
  change (D.arm ((keys j q).get (ord ((i,a),false)))).start=_
  rw [key_ord]
  rfl
@[simp] theorem left_finish (i : Fin j) (a : Fin q) :
    (D.route P i a false).site (Fin.last 4)=D.new i a false := by
  refine (D.roster.paid_stop P (ord ((i,a),false))).trans ?_
  change (D.arm ((keys j q).get (ord ((i,a),false)))).stop=_
  rw [key_ord]
  rfl
@[simp] theorem right_start (i : Fin j) (a : Fin q) :
    (D.route P i a true).site 0=D.new i a true := by
  refine (D.roster.paid_start P (ord ((i,a),true))).trans ?_
  change (D.arm ((keys j q).get (ord ((i,a),true)))).start=_
  rw [key_ord]
  rfl
@[simp] theorem right_finish (i : Fin j) (a : Fin q) :
    (D.route P i a true).site (Fin.last 4)=D.old i a true := by
  refine (D.roster.paid_stop P (ord ((i,a),true))).trans ?_
  change (D.arm ((keys j q).get (ord ((i,a),true)))).stop=_
  rw [key_ord]
  rfl

theorem actual_fresh (i : Fin j) (a : Fin q) (s : Bool) {x : Fin (hostOrder n)}
    (h : (D.route P i a s).interior x) : D.free i x=true := by
  obtain u := D.roster.preserves_mask P (ord ((i,a),s)) x h
  simpa only [roster,arm,key_ord] using u

theorem actual_new_slot (i : Fin j) (a : Fin q) (s : Bool) {x : Fin (hostOrder n)}
    (h : (D.route P i a s).interior x) :
    (D.guest i,x)∈P.choices.flatMap AtomChoice.slots := by
  let k := ord ((i,a),s)
  refine List.mem_flatMap.mpr ⟨⟨k,P.pick k⟩,P.pick_mem k,?_⟩
  have z := D.roster.actualSlot_mem P k h
  simpa only [k,roster,arm,key_ord] using z

theorem interior_disjoint (i : Fin j) (a b : Fin q) (s t : Bool)
    (ne : ((i,a),s) ≠ ((i,b),t))
    {x : Fin (hostOrder n)} (h1 : (D.route P i a s).interior x)
    (h2 : (D.route P i b t).interior x) : False := by
  refine D.roster.actualSlot_disjoint P (fun h => ne (ord_inj h)) ?_ h1 h2
  change (D.arm ((keys j q).get (ord ((i,a),s)))).guest =
    (D.arm ((keys j q).get (ord ((i,b),t)))).guest
  rw [key_ord,key_ord]
  rfl

private theorem run_cases (r : Run G 4) (a : Fin 5) :
    r.site a=r.site 0 ∨ r.site a=r.site (Fin.last 4) ∨ r.interior (r.site a) := by
  rcases Nat.eq_zero_or_pos a.val with h|h
  · exact .inl (congrArg r.site (Fin.ext h))
  · by_cases w : a.val=4
    · exact .inr (.inl (congrArg r.site (Fin.ext w)))
    · exact .inr (.inr ⟨a,h,by have aa := a.isLt; omega,rfl⟩)

theorem apart (i : Fin j) (a : Fin q) (x y : Fin 5) :
    (D.route P i a false).site x≠(D.route P i a true).site y := by
  rcases run_cases (D.route P i a false) x with o|p|l <;>
    rcases run_cases (D.route P i a true) y with u|v|r
  · rw [o,u,D.left_start,D.right_start]
    exact D.old_new i a a false true
  · rw [o,v,D.left_start,D.right_finish]
    exact D.old_separate i a
  · rw [o,D.left_start]
    intro e
    have f := D.free_before (D.actual_fresh P i a true r)
    exact Bool.noConfusion (f.1.symm.trans (e ▸ D.old_closed i a false))
  · rw [p,u,D.left_finish,D.right_start]
    exact L.separate _ _
  · rw [p,v,D.left_finish,D.right_finish]
    exact (D.old_new i a a true false).symm
  · rw [p,D.left_finish]
    intro e
    exact (D.free_before (D.actual_fresh P i a true r)).2.1 (e ▸ D.new_blocked i a false)
  · rw [u,D.right_start]
    intro e
    exact (D.free_before (D.actual_fresh P i a false l)).2.1 (e.symm ▸ D.new_blocked i a true)
  · rw [v,D.right_finish]
    intro e
    have f := D.free_before (D.actual_fresh P i a false l)
    exact Bool.noConfusion (f.1.symm.trans (e.symm ▸ D.old_closed i a true))
  · intro e
    exact D.interior_disjoint P i a a false true (fun h => Bool.noConfusion (congrArg Prod.snd h))
      l (e.symm ▸ r)

noncomputable def outer (i : Fin j) (a : Fin q) : OuterEleven G :=
  ⟨D.route P i a false,D.route P i a true,D.apart P i a⟩

def paidEdges : List (Edge (hostOrder n)) := P.choices.flatMap AtomChoice.edges

def afterGraph : Graph (hostOrder n) := GraphRemainder G (D.paidEdges P)

theorem paidEdges_nodup : (D.paidEdges P).Nodup := P.edgesDistinct

theorem paidEdges_sub : D.paidEdges P⊆G.edges := by
  intro e he
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp he
  exact ((D.arm ((keys j q).get a.1)).run a.2).edges_sub
    ((Piece.run_edges _ _).symm ▸ h)

theorem paidEdges_count : (D.paidEdges P).length=8*j*q := by
  unfold paidEdges
  rw [List.length_flatMap]
  have e (a : AtomChoice D.roster.templates) : a.edges.length=4 := by
    change a.2.edges.length=4
    have p := Piece.run_edges (D.arm ((keys j q).get a.1)) a.2
    exact (congrArg List.length p).symm.trans (Run.edges_length _)
  have sz := P.allJobs.length_eq
  simp only [List.length_map,List.length_finRange,keys_length] at sz
  rw [List.map_congr_left (fun a _ => e a),DegreeLedger.sum_map_const,sz]
  simp only [←Nat.mul_assoc]

theorem exact_graph : ((D.paidEdges P)++(D.afterGraph P).edges).Perm G.edges :=
  Hall.perm_without G.nodup P.edgesDistinct (D.paidEdges_sub P)

theorem real_edge_debit : (D.afterGraph P).edges.length+8*j*q=G.edges.length := by
  have h := (D.exact_graph P).length_eq
  rw [List.length_append,D.paidEdges_count,Nat.add_comm] at h
  exact h

def afterFree (i : Fin j) (x : Fin (hostOrder n)) : Bool :=
  D.free i x && !(decide ((D.guest i,x)∈P.choices.flatMap AtomChoice.slots))

theorem site_forbidden (i : Fin j) (a : Fin q) (s : Bool) (b : Fin 5) :
    D.afterFree P i ((D.route P i a s).site b)=false := by
  have h := run_cases (D.route P i a s) b
  rcases h with x|x|x
  · cases s
    · rw [x,D.left_start]
      simp [afterFree,free,SideLayout.DIndexReceipt.remaining,D.old_closed]
    · rw [x,D.right_start]
      simp [afterFree,free,SideLayout.DIndexReceipt.remaining,D.new_blocked]
  · cases s
    · rw [x,D.left_finish]
      simp [afterFree,free,SideLayout.DIndexReceipt.remaining,D.new_blocked]
    · rw [x,D.right_finish]
      simp [afterFree,free,SideLayout.DIndexReceipt.remaining,D.old_closed]
  · simp [afterFree,D.actual_new_slot P i a s x]

theorem task_mem (F : FStock L j) (kept : F.pending.Perm D.pending) (i : Fin j) (a : Fin q) :
    (i,D.idx i a)∈F.pending :=
  kept.mem_iff.mpr (List.mem_map.mpr ⟨(i,a),DPair.mem_addresses _,rfl⟩)

def actualTask (F : FStock L j) (kept : F.pending.Perm D.pending) (i : Fin j) (a : Fin q) : F.Task :=
  ⟨(i,D.idx i a),D.task_mem F kept i a⟩

noncomputable def anchoredOuter (F : FStock L j) (kept : F.pending.Perm D.pending)
    (guard : ∀ i x,D.afterFree P i x=false → x∈F.forbidden i)
    (i : Fin j) (a : Fin q) : F.AnchoredOuter (D.actualTask F kept i a) G where
  arm := D.outer P i a
  start := D.left_finish P i a
  finish := D.right_start P i a
  leftStored b := guard i _ (D.site_forbidden P i a false b)
  rightStored b := guard i _ (D.site_forbidden P i a true b)

end BHPT.PathCase.DBook
