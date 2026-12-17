module
public import BHPT.PathCBindingAppend

@[expose] public section

/-! Real length-seven matched menus: positions 2 and 3 name precisely
the live diagonal endpoints. Their original pins and each reserved
endpoint are checked against the very same post-odd guest mask. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge OddMenuRecipe

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

theorem matched_named
    (raw : Fin m→Fin (hostOrder b)→Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (a : CropAddress C) (len : originalLength a=7)
    (away : startAt A a≠L.special ∧ stopAt A a≠L.special)
    (i : Fin b) (active : i∈S.diagonals L)
    (vacant : S.afterFree L raw a.1 (L.left.toFun i)=true ∧
      S.afterFree L raw a.1 (L.right.toFun i)=true) :
    ∃ N : Named A,N.addr=a ∧ N.raw=(fun _ => S.afterFree L raw N.addr.1) ∧
      N.menu.heldEdges.Perm [L.arc (i,i)] ∧
      N.menu.fixed.map N.menu.names=[leftEnd A a,L.left.toFun i,L.right.toFun i,rightEnd A a] ∧
      (∀ j∈N.menu.fixed,N.menu.names j≠L.special) := by
  let x := L.left.toFun i
  let y := L.right.toFun i
  let f := S.afterFree L raw
  let l : Fin (originalLength a+1) := ⟨2,by omega⟩
  let r : Fin (originalLength a+1) := ⟨3,by omega⟩
  have oldClosed (i : Fin m) (x : Fin (Fam i).order) (hx : ¬(C i).cutInterior x) :
      f i (A.image i x)=false := S.afterFree_closed raw closed i x hx
  have left : f a.1 (leftEnd A a)=false := oldClosed _ _ ((C a.1).keeps_endpoints a.2).1
  have right : f a.1 (rightEnd A a)=false := oldClosed _ _ ((C a.1).keeps_endpoints a.2).2
  have sep : leftEnd A a≠rightEnd A a := by
    intro e
    change OddActual.image A a.1 (a.2,false)=OddActual.image A a.1 (a.2,true) at e
    exact Bool.noConfusion (congrArg Prod.snd (OddActual.image_inj A a.1 e))
  have lf (z) (h : f a.1 z=true) : leftEnd A a≠z := fun e => Bool.noConfusion (h.symm.trans (e ▸ left))
  have rt (z) (h : f a.1 z=true) : z≠rightEnd A a := fun e => Bool.noConfusion (h.symm.trans (e.symm ▸ right))
  let R : OddMenuRecipe A a f := {
    inner := [(l,x),(r,y)]
    pos := by
      intro p h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨by change 0<2; decide,by change 2<originalLength a; omega⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨by change 0<3; decide,by change 3<originalLength a; omega⟩
    posNodup := by
      change [l,r].Nodup
      have ne : l≠r := fun h => by
        have e := congrArg Fin.val h
        change 2=3 at e
        omega
      simp [ne]
    siteNodup := by
      change [leftEnd A a,x,y,rightEnd A a].Nodup
      have xy : x≠y := L.separate i i
      simp [lf x vacant.1,lf y vacant.2,sep,xy,rt x vacant.1,rt y vacant.2]
    available := by
      intro p h
      rcases List.mem_cons.mp h with rfl|h
      · exact vacant.1
      · obtain rfl := List.mem_singleton.mp h
        exact vacant.2
  }
  have long : 0<originalLength a := by omega
  let M := R.menu long
  have fixes : M.fixed=[0,l,r,Fin.last (originalLength a)] := rfl
  have hx := R.writes long (l,x) (List.mem_cons_of_mem _ (List.mem_append_left _
    (show (l,x)∈R.inner from List.mem_cons_self ..)))
  have hy := R.writes long (r,y) (List.mem_cons_of_mem _ (List.mem_append_left _
    (show (r,y)∈R.inner from List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have only2 (j : Fin (originalLength a)) (s : j.castSucc∈M.fixed) (t : j.succ∈M.fixed) :
      j.val=2 := by
    rw [fixes] at s t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at s t
    rcases s with s|s|s|s <;> rcases t with t|t|t|t <;>
      have h := congrArg Fin.val s <;> have h' := congrArg Fin.val t <;>
      simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_zero,Fin.val_last,l,r] at h h' <;> omega
  have wr (j : Fin (originalLength a)) (z : j.val=2) :
      M.names j.castSucc=x ∧ M.names j.succ=y := by
    have lo : j.castSucc=l := Fin.ext z
    have hi : j.succ=r := Fin.ext (by change j.val+1=3; omega)
    exact ⟨lo.symm ▸ hx.2,hi.symm ▸ hy.2⟩
  have diag : S.remainder.Adj x y := by
    have e := (S.diag_mem L i).mp active
    refine ⟨L.arc (i,i),e,?_⟩
    unfold SideLayout.arc Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have adj (j : Fin (originalLength a)) (s : j.castSucc∈M.fixed) (t : j.succ∈M.fixed) :
      A.residual.Adj (M.names j.castSucc) (M.names j.succ) := by
    have e := wr j (only2 j s t)
    obtain ⟨k,h,q⟩ := diag
    rw [e.1,e.2]
    exact ⟨k,S.remainder_sub h,q⟩
  let N := R.toNamed long oldClosed adj
  have sites : N.menu.fixed.map N.menu.names=[leftEnd A a,x,y,rightEnd A a] := by
    change M.fixed.map M.names=_
    rw [fixes]
    simp only [List.map_cons,List.map_nil]
    exact congrArg (fun y => [y,x,_,_]) (R.fixed_left long).2 |>.trans (by
      change [leftEnd A a,x,M.names r,M.names (Fin.last (originalLength a))]=_
      rw [show M.names r=y from hy.2,show M.names (Fin.last (originalLength a))=rightEnd A a
        from (R.fixed_right long).2])
  have advertised : L.arc (i,i)∈N.menu.heldEdges := by
    let j : Fin (originalLength a) := ⟨2,by omega⟩
    exact FixedMenu.advertised M j hx.1 hy.1 hx.2 hy.2 (L.separate i i)
  refine ⟨N,rfl,rfl,?_,sites,?_⟩
  · apply List.Perm.symm
    refine perm_of_sub_of_card (by simp) ?_ ?_
    · intro e h
      rw [List.mem_singleton.mp h]
      exact advertised
    · change M.heldEdges.length≤([⟨2,by omega⟩] : List (Fin (originalLength a))).length
      apply FixedMenu.held_count_of_cover
      intro j hj
      exact List.mem_singleton.mpr (Fin.ext (only2 j ((M.fixedEdges_mem j).mp hj).1
        ((M.fixedEdges_mem j).mp hj).2))
  · intro j h
    have w : N.menu.names j∈N.menu.fixed.map N.menu.names := List.mem_map.mpr ⟨j,h,rfl⟩
    rw [sites] at w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with w|w|w|w
    · exact w.symm ▸ away.1
    · exact w.symm ▸ L.left_active i
    · exact w.symm ▸ L.right_active i
    · exact w.symm ▸ away.2

end BHPT.PathCase.StageG
