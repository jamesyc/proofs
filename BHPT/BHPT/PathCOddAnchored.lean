module
public import BHPT.PathCOddExactList

@[expose] public section

/-! Actual Hall head inserted next to either installed endpoint. The old
crop labels are preserved in both orientations. -/
namespace BHPT.PathCase.CPrecharge.OddMenuRecipe
open BHPT.SmallCore
variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {a : CropAddress C}
  {raw : Fin m → Fin (hostOrder b) → Bool}

def nearEnd (k : Nat) (long : 3≤k) (right : Bool) : Fin (k+1) :=
  ⟨if right then k-1 else 1,by cases right <;> simp <;> omega⟩

def anchorRecipe (long : 3≤originalLength a) (right : Bool)
    (head : Fin (hostOrder b))
    (hAvail : raw a.1 head=true)
    (endAvail : raw a.1 (leftEnd A a)=false ∧ raw a.1 (rightEnd A a)=false)
    (sep : leftEnd A a≠rightEnd A a) : OddMenuRecipe A a raw where
  inner := [(nearEnd (originalLength a) long right,head)]
  pos := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    cases right <;> simp [nearEnd] <;> omega
  posNodup := by simp
  siteNodup := by
    have lh : leftEnd A a≠head := fun e => Bool.noConfusion (hAvail.symm.trans (e ▸ endAvail.1))
    have hr : head≠rightEnd A a := fun e => Bool.noConfusion (hAvail.symm.trans (e.symm ▸ endAvail.2))
    simp [lh,hr,sep]
  available := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact hAvail

private theorem anchor_positions (long : 3≤originalLength a) (right : Bool)
    (head : Fin (hostOrder b)) (hAvail : raw a.1 head=true)
    (endAvail : raw a.1 (leftEnd A a)=false ∧ raw a.1 (rightEnd A a)=false)
    (sep : leftEnd A a≠rightEnd A a) :
    ((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).fixed=
      [0,nearEnd (originalLength a) long right,Fin.last (originalLength a)] := rfl

theorem anchor_exclusively_adjacent (long : 3≤originalLength a) (right : Bool)
    (head : Fin (hostOrder b)) (hAvail : raw a.1 head=true)
    (endAvail : raw a.1 (leftEnd A a)=false ∧ raw a.1 (rightEnd A a)=false)
    (sep : leftEnd A a≠rightEnd A a) (i : Fin (originalLength a))
    (l : i.castSucc∈((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).fixed)
    (r : i.succ∈((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).fixed) :
    if right then i.val+1=originalLength a else i.val=0 := by
  simp only [anchor_positions,List.mem_cons,List.not_mem_nil,or_false] at l r
  rcases l with l|l|l <;> rcases r with r|r|r <;>
    have e := congrArg Fin.val l <;> have f := congrArg Fin.val r <;>
    cases right <;> simp only [Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
      nearEnd,Bool.false_eq_true,ite_false,ite_true] at e f ⊢ <;> omega

theorem anchor_writes_head (long : 3≤originalLength a) (right : Bool)
    (head : Fin (hostOrder b)) (hAvail : raw a.1 head=true)
    (endAvail : raw a.1 (leftEnd A a)=false ∧ raw a.1 (rightEnd A a)=false)
    (sep : leftEnd A a≠rightEnd A a) :
    ((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).names
      (nearEnd (originalLength a) long right)=head :=
  ((anchorRecipe long right head hAvail endAvail sep).writes (by omega) (_,head)
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_self ..)))).2

theorem anchor_live (long : 3≤originalLength a) (right : Bool)
    (head : Fin (hostOrder b)) (hAvail : raw a.1 head=true)
    (endAvail : raw a.1 (leftEnd A a)=false ∧ raw a.1 (rightEnd A a)=false)
    (sep : leftEnd A a≠rightEnd A a)
    (adj : A.residual.Adj (if right then rightEnd A a else leftEnd A a) head) :
    ∀ i : Fin (originalLength a),
      i.castSucc∈((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).fixed →
      i.succ∈((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).fixed →
      A.residual.Adj (((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).names i.castSucc)
        (((anchorRecipe long right head hAvail endAvail sep).menu (by omega)).names i.succ) := by
  intro i l r
  have z := anchor_exclusively_adjacent long right head hAvail endAvail sep i l r
  cases h : right
  · simp only [h,Bool.false_eq_true,ite_false] at z adj
    have left : i.castSucc=0 := Fin.ext z
    have right : i.succ=nearEnd (originalLength a) long false := Fin.ext (by
      change i.val+1=1
      omega)
    simpa only [left,right,((anchorRecipe long false head hAvail endAvail sep).fixed_left (by omega)).2,
      anchor_writes_head,h] using adj
  · simp only [h,ite_true] at z adj
    have left : i.castSucc=nearEnd (originalLength a) long true := Fin.ext (by
      change i.val=originalLength a-1
      omega)
    have right : i.succ=Fin.last (originalLength a) := Fin.ext z
    simpa only [left,right,((anchorRecipe long true head hAvail endAvail sep).fixed_right (by omega)).2,
      anchor_writes_head,h] using A.residual.adj_symm adj

end BHPT.PathCase.CPrecharge.OddMenuRecipe

namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge OddMenuRecipe
variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (J : OddRow m)
  {raw : Fin m→Fin (hostOrder b)→Bool}

/-- Choose exactly the immutable original crop addressed by this
anchored Hall role, not an unrelated seven- or eleven-path. -/
theorem anchored_named_raw (P : J.OddReceipt A.residual L.special raw)
    (same : J.anchored=OddActual.anchored A L.special)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin J.anchored.length)
    (length : ∀ a : CropAddress C,3≤originalLength a) :
    ∃ N : Named A, ∃ h : J.roleGuest (.anchored i)∈OddActual.anchored A L.special,
      N.addr=(⟨J.roleGuest (.anchored i),
        (OddActual.uniqueTip A L.special (J.roleGuest (.anchored i)) h).1⟩ : CropAddress C) ∧
      N.raw=(fun _ => raw N.addr.1) ∧
      N.menu.heldEdges.Perm [P.edge (.anchored i)] ∧ N.menu.fixed.length=3 ∧
      (N.offFixed L.special).Perm [P.head (.anchored i),
        if (OddActual.uniqueTip A L.special (J.roleGuest (.anchored i)) h).2
        then leftEnd A N.addr else rightEnd A N.addr] ∧
      ∀ u∉N.menu.fixed,∀ v∈N.menu.fixed,
        (PathMenu.line (originalLength N.addr)).Adj u v→N.menu.names v≠L.special := by
  let j := J.roleGuest (.anchored i)
  have jj : j∈OddActual.anchored A L.special := same ▸ (List.get_mem ..)
  let z := OddActual.uniqueTip A L.special j jj
  let a : CropAddress C := ⟨j,z.1⟩
  let y := P.head (.anchored i)
  have long := length a
  have hAvail : raw a.1 y=true := P.head_free (.anchored i)
  have anchor : (if z.2 then rightEnd A a else leftEnd A a)=L.special := by
    have h := OddActual.unique_tip_here A L.special j jj
    change OddActual.image A j z=L.special at h
    by_cases hz : z.2=true
    · simp only [hz,ite_true]
      have eq : z=(z.1,true) := Prod.ext rfl hz
      rw [eq] at h
      exact h
    · have hz : z.2=false := Bool.eq_false_iff.mpr hz
      simp only [hz,Bool.false_eq_true,ite_false]
      have eq : z=(z.1,false) := Prod.ext rfl hz
      rw [eq] at h
      exact h
  have endAvail : raw a.1 (leftEnd A a)=false ∧ raw a.1 (rightEnd A a)=false :=
    ⟨closed _ _ ((C a.1).keeps_endpoints a.2).1,closed _ _ ((C a.1).keeps_endpoints a.2).2⟩
  have ne : leftEnd A a≠rightEnd A a := by
    intro e
    change OddActual.image A j (z.1,false)=OddActual.image A j (z.1,true) at e
    exact Bool.noConfusion (congrArg Prod.snd (OddActual.image_inj A j e))
  let R := anchorRecipe long z.2 y hAvail endAvail ne
  have adj : A.residual.Adj (if z.2 then rightEnd A a else leftEnd A a) y :=
    anchor.symm ▸ P.head_adj (.anchored i)
  have h0 : 0<originalLength a := by omega
  let N := R.toNamed h0 closed (anchor_live long z.2 y hAvail endAvail ne adj)
  refine ⟨N,jj,rfl,rfl,?_,rfl,?_,?_⟩
  · have advertised : P.edge (.anchored i)∈N.menu.heldEdges := by
      have e := P.identified (.anchored i)
      have yNe : L.special≠y := P.head_away (.anchored i)
      rw [←e]
      have head := anchor_writes_head long z.2 y hAvail endAvail ne
      by_cases hz : z.2=true
      · let k : Fin (originalLength a) := ⟨originalLength a-1,by omega⟩
        have kl : k.castSucc=nearEnd (originalLength a) long z.2 := by
          apply Fin.ext
          change originalLength a-1=(if z.2 then originalLength a-1 else 1)
          simp [hz]
        have kr : k.succ=Fin.last (originalLength a) := Fin.ext (by
          change originalLength a-1+1=originalLength a
          omega)
        have hp : k.castSucc∈N.menu.fixed := by rw [kl]; change _∈(R.menu h0).fixed; rw [anchor_positions]; simp
        have hq : k.succ∈N.menu.fixed := by rw [kr]; exact (R.fixed_right h0).1
        have hx : N.menu.names k.castSucc=y := by rw [kl]; exact head
        have hy : N.menu.names k.succ=L.special := by
          rw [kr]
          exact ((R.fixed_right h0).2).trans (by simpa [hz] using anchor)
        rw [Run.edge_ofDistinct_comm yNe]
        exact FixedMenu.advertised N.menu k hp hq hx hy yNe.symm
      · have hz : z.2=false := Bool.eq_false_iff.mpr hz
        let k : Fin (originalLength a) := ⟨0,by omega⟩
        have kl : k.castSucc=0 := rfl
        have kr : k.succ=nearEnd (originalLength a) long z.2 := by
          apply Fin.ext
          change 1=(if z.2 then originalLength a-1 else 1)
          simp [hz]
        have hp : k.castSucc∈N.menu.fixed := by rw [kl]; exact (R.fixed_left h0).1
        have hq : k.succ∈N.menu.fixed := by rw [kr]; change _∈(R.menu h0).fixed; rw [anchor_positions]; simp
        have hx : N.menu.names k.castSucc=L.special := by
          rw [kl]
          exact ((R.fixed_left h0).2).trans (by simpa [hz] using anchor)
        have hy : N.menu.names k.succ=y := by rw [kr]; exact head
        exact FixedMenu.advertised N.menu k hp hq hx hy yNe
    apply List.Perm.symm
    refine perm_of_sub_of_card (by simp) ?_ ?_
    · intro e h
      rw [List.mem_singleton.mp h]
      exact advertised
    · let k : Fin (originalLength a) :=
        ⟨if z.2 then originalLength a-1 else 0,by cases z.2 <;> simp <;> omega⟩
      change N.menu.heldEdges.length≤[k].length
      apply FixedMenu.held_count_of_cover
      intro i hi
      have s := (N.menu.fixedEdges_mem i).mp hi
      have z0 := anchor_exclusively_adjacent long z.2 y hAvail endAvail ne i s.1 s.2
      apply List.mem_singleton.mpr
      apply Fin.ext
      change i.val=(if z.2 then originalLength a-1 else 0)
      cases hz : z.2 <;> simp [hz] at z0 ⊢ <;> omega
  · have off : ((N.menu.fixed.map N.menu.names).filter (· != L.special)) =
        ([leftEnd A a,y,rightEnd A a].filter (· != L.special)) := by
      change ((R.menu h0).fixed.map (R.menu h0).names).filter _=_
      rw [anchor_positions]
      have w : (R.menu h0).names (nearEnd (originalLength a) long z.2)=y :=
        anchor_writes_head long z.2 y hAvail endAvail ne
      simp only [List.map_cons,List.map_nil,(R.fixed_left h0).2,(R.fixed_right h0).2,w]
    have yNe : y≠L.special := (P.head_away (.anchored i)).symm
    change ((N.menu.fixed.map N.menu.names).filter _).Perm _
    rw [off]
    cases hz : z.2
    · have leftEq : leftEnd A a=L.special := by simpa [hz] using anchor
      have rightNe : rightEnd A a≠L.special := fun e => ne (leftEq.trans e.symm)
      have same : ([leftEnd A a,y,rightEnd A a].filter (· != L.special))=[y,rightEnd A a] := by
        simp [leftEq,yNe,rightNe]
      change ([leftEnd A a,y,rightEnd A a].filter (· != L.special)).Perm [y,rightEnd A a]
      rw [same]
    · have rightEq : rightEnd A a=L.special := by simpa [hz] using anchor
      have leftNe : leftEnd A a≠L.special := fun e => ne (e.trans rightEq.symm)
      have same : ([leftEnd A a,y,rightEnd A a].filter (· != L.special))=[leftEnd A a,y] := by
        simp [leftNe,yNe,rightEq]
      change ([leftEnd A a,y,rightEnd A a].filter (· != L.special)).Perm [y,leftEnd A a]
      rw [same]
      exact List.Perm.swap _ _ []
  · intro u hu v hv edge matchOdd
    change (PathMenu.line (originalLength a)).Adj u v at edge
    have t : (if z.2 then Fin.last (originalLength a) else 0)∈N.menu.fixed ∧
      N.menu.names (if z.2 then Fin.last (originalLength a) else 0)=L.special := by
      change (if z.2 then Fin.last (originalLength a) else 0)∈(R.menu h0).fixed ∧
        (R.menu h0).names (if z.2 then Fin.last (originalLength a) else 0)=L.special
      cases hz : z.2
      · simp only [Bool.false_eq_true,ite_false]
        exact ⟨(R.fixed_left h0).1,(R.fixed_left h0).2.trans (by simpa [hz] using anchor)⟩
      · simp only [ite_true]
        exact ⟨(R.fixed_right h0).1,(R.fixed_right h0).2.trans (by simpa [hz] using anchor)⟩
    have ev := N.menu.injective hv t.1 (matchOdd.trans t.2.symm)
    have near : u=nearEnd (originalLength a) long z.2 := by
      apply Fin.ext
      have vval := congrArg Fin.val ev
      have p := PathMenu.line_adj edge
      have uSize : u.val<originalLength a+1 := u.isLt
      cases hz : z.2
      · have v0 : v.val=0 := by simpa only [hz,Bool.false_eq_true,ite_false,Fin.val_zero] using vval
        change u.val=1
        omega
      · have vk : v.val=originalLength a := by simpa only [hz,ite_true,Fin.val_last] using vval
        change u.val=originalLength a-1
        omega
    apply hu
    rw [near]
    change _∈(R.menu h0).fixed
    rw [anchor_positions]
    simp

theorem anchored_named_exact (P : J.OddReceipt A.residual L.special raw)
    (same : J.anchored=OddActual.anchored A L.special)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin J.anchored.length)
    (length : ∀ a : CropAddress C,3≤originalLength a) :
    ∃ N : Named A, ∃ h : J.roleGuest (.anchored i)∈OddActual.anchored A L.special,
      N.addr=(⟨J.roleGuest (.anchored i),
        (OddActual.uniqueTip A L.special (J.roleGuest (.anchored i)) h).1⟩ : CropAddress C) ∧
      N.menu.heldEdges.Perm [P.edge (.anchored i)] ∧ N.menu.fixed.length=3 ∧
      (N.offFixed L.special).Perm [P.head (.anchored i),
        if (OddActual.uniqueTip A L.special (J.roleGuest (.anchored i)) h).2
        then leftEnd A N.addr else rightEnd A N.addr] ∧
      ∀ u∉N.menu.fixed,∀ v∈N.menu.fixed,
        (PathMenu.line (originalLength N.addr)).Adj u v→N.menu.names v≠L.special := by
  obtain ⟨N,h,addr,rawEq,held,small,sites,clear⟩ := anchored_named_raw J P same closed i length
  exact ⟨N,h,addr,held,small,sites,clear⟩

theorem anchored_named (P : J.OddReceipt A.residual L.special raw)
    (same : J.anchored=OddActual.anchored A L.special)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin J.anchored.length)
    (length : ∀ a : CropAddress C,3≤originalLength a) :
    ∃ N : Named A, ∃ h : J.roleGuest (.anchored i)∈OddActual.anchored A L.special,
      N.addr=(⟨J.roleGuest (.anchored i),
        (OddActual.uniqueTip A L.special (J.roleGuest (.anchored i)) h).1⟩ : CropAddress C) ∧
      P.edge (.anchored i)∈N.menu.heldEdges ∧ N.menu.fixed.length=3 ∧
      ∀ u∉N.menu.fixed,∀ v∈N.menu.fixed,
        (PathMenu.line (originalLength N.addr)).Adj u v→N.menu.names v≠L.special := by
  obtain ⟨N,h,addr,held,small,_,clear⟩ := anchored_named_exact J P same closed i length
  exact ⟨N,h,addr,held.symm.subset (by simp),small,clear⟩

end BHPT.PathCase.StageG
