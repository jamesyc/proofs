module
public import BHPT.PathCOddAnchored

@[expose] public section

/-! Replace the passing-guest template by the actual two Hall neighbours
of the odd host and a genuinely vacant center. -/
namespace BHPT.PathCase.CPrecharge.OddMenuRecipe
open BHPT.SmallCore
variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {a : CropAddress C}
  {raw : Fin m → Fin (hostOrder b) → Bool} {mid : Nat}

def passingRecipe (lo : 3≤mid) (hi : mid+3≤originalLength a)
    (x o y : Fin (hostOrder b))
    (free : raw a.1 x=true ∧ raw a.1 o=true ∧ raw a.1 y=true)
    (nd : [leftEnd A a,x,o,y,rightEnd A a].Nodup) : OddMenuRecipe A a raw where
  inner := [(⟨mid-1,by omega⟩,x),(⟨mid,by omega⟩,o),(⟨mid+1,by omega⟩,y)]
  pos := by
    intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e|e|e <;> subst p <;> dsimp <;> omega
  posNodup := by
    change ([⟨mid-1,by omega⟩,⟨mid,by omega⟩,⟨mid+1,by omega⟩] :
      List (Fin (originalLength a+1))).Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    repeat' first | apply And.intro
    all_goals first | trivial | (intro h; have e := congrArg Fin.val h; dsimp at e; omega)
  siteNodup := nd
  available := by
    intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact free.1
    · exact free.2.1
    · exact free.2.2

variable (lo : 3≤mid) (hi : mid+3≤originalLength a)
    (x o y : Fin (hostOrder b))
    (free : raw a.1 x=true ∧ raw a.1 o=true ∧ raw a.1 y=true)
    (nd : [leftEnd A a,x,o,y,rightEnd A a].Nodup)

def passingMenu : FixedMenu (hostOrder b) (originalLength a) :=
  (passingRecipe lo hi x o y free nd).menu (by omega)

theorem passing_positions : (passingMenu lo hi x o y free nd).fixed =
    [0,⟨mid-1,by omega⟩,⟨mid,by omega⟩,⟨mid+1,by omega⟩,Fin.last (originalLength a)] := rfl

theorem passing_writes :
    (passingMenu lo hi x o y free nd).names ⟨mid-1,by omega⟩=x ∧ (passingMenu lo hi x o y free nd).names ⟨mid,by omega⟩=o ∧
      (passingMenu lo hi x o y free nd).names ⟨mid+1,by omega⟩=y := by
  let R : OddMenuRecipe A a raw := passingRecipe lo hi x o y free nd
  let l : Fin (originalLength a+1) := ⟨mid-1,by omega⟩
  let p : Fin (originalLength a+1) := ⟨mid,by omega⟩
  let r : Fin (originalLength a+1) := ⟨mid+1,by omega⟩
  have hl : (l,x)∈R.inner := List.mem_cons_self ..
  have hm : (p,o)∈R.inner := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hr : (r,y)∈R.inner := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨(R.writes (by omega) _ (List.mem_cons_of_mem _ (List.mem_append_left _ hl))).2,
    (R.writes (by omega) _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))).2,
    (R.writes (by omega) _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))).2⟩

theorem passing_only (i : Fin (originalLength a)) (l : i.castSucc∈(passingMenu lo hi x o y free nd).fixed) (r : i.succ∈(passingMenu lo hi x o y free nd).fixed) :
    i.val=mid-1 ∨ i.val=mid := by
  simp only [passing_positions,List.mem_cons,List.not_mem_nil,or_false] at l r
  rcases l with l|l|l|l|l <;> rcases r with r|r|r|r|r <;>
    have e := congrArg Fin.val l <;> have f := congrArg Fin.val r <;>
    simp only [Fin.val_zero,Fin.val_last,Fin.val_castSucc,Fin.val_succ] at e f <;> omega

theorem passing_live (lx : A.residual.Adj o x) (ry : A.residual.Adj o y)
    (i : Fin (originalLength a)) (l : i.castSucc∈(passingMenu lo hi x o y free nd).fixed) (r : i.succ∈(passingMenu lo hi x o y free nd).fixed) :
    A.residual.Adj ((passingMenu lo hi x o y free nd).names i.castSucc) ((passingMenu lo hi x o y free nd).names i.succ) := by
  have w := passing_writes lo hi x o y free nd
  rcases passing_only lo hi x o y free nd i l r with e|e
  · have il : i.castSucc=⟨mid-1,by omega⟩ := Fin.ext e
    have ir : i.succ=⟨mid,by omega⟩ := Fin.ext (by change i.val+1=mid; omega)
    rw [il,ir,w.1,w.2.1]
    exact A.residual.adj_symm lx
  · have il : i.castSucc=⟨mid,by omega⟩ := Fin.ext e
    have ir : i.succ=⟨mid+1,by omega⟩ := Fin.ext (by change i.val+1=mid+1; omega)
    rwa [il,ir,w.2.1,w.2.2]

theorem passing_clear (u : Fin (originalLength a+1)) (hu : u∉(passingMenu lo hi x o y free nd).fixed)
    (v : Fin (originalLength a+1)) (hv : v∈(passingMenu lo hi x o y free nd).fixed)
    (edge : (PathMenu.line (originalLength a)).Adj u v) : (passingMenu lo hi x o y free nd).names v≠o := by
  intro h
  let p : Fin (originalLength a+1) := ⟨mid,by omega⟩
  have pv : p∈(passingMenu lo hi x o y free nd).fixed := by rw [passing_positions]; simp [p]
  have eq := (passingMenu lo hi x o y free nd).injective hv pv (h.trans (passing_writes lo hi x o y free nd).2.1.symm)
  have e : v.val=mid := congrArg Fin.val eq
  have adj := PathMenu.line_adj edge
  have z : u=⟨mid-1,by omega⟩ ∨ u=⟨mid+1,by omega⟩ := by
    rcases adj with adj|adj
    · exact .inl (Fin.ext (by change u.val=mid-1; omega))
    · exact .inr (Fin.ext (by change u.val=mid+1; omega))
  exact hu (z.elim (fun e => by rw [e,passing_positions]; simp)
    (fun e => by rw [e,passing_positions]; simp))

end BHPT.PathCase.CPrecharge.OddMenuRecipe

namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge OddMenuRecipe
variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (J : OddRow m)
  {raw : Fin m→Fin (hostOrder b)→Bool}

theorem passing_named_raw (P : J.OddReceipt A.residual L.special raw)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin J.passing.length) (a : CropAddress C) (row : a.1=J.roleGuest (.passing (i,false)))
    (centerFree : raw a.1 L.special=true)
    (mid : Nat) (lo : 3≤mid) (hi : mid+3≤originalLength a) :
    ∃ N : Named A,N.addr=a ∧ N.raw=(fun _ => raw N.addr.1) ∧ N.menu.heldEdges.Perm [P.edge (.passing (i,false)),P.edge (.passing (i,true))] ∧
      N.menu.fixed.length=5 ∧
      N.offFixed L.special=[leftEnd A a,P.head (.passing (i,false)),
        P.head (.passing (i,true)),rightEnd A a] ∧
      ∀ u∉N.menu.fixed,∀ v∈N.menu.fixed,
        (PathMenu.line (originalLength N.addr)).Adj u v→N.menu.names v≠L.special := by
  let x := P.head (.passing (i,false))
  let y := P.head (.passing (i,true))
  have x0 : raw a.1 x=true := row.symm ▸ P.head_free (.passing (i,false))
  have row' : a.1=J.roleGuest (.passing (i,true)) := row
  have y0 : raw a.1 y=true := row'.symm ▸ P.head_free (.passing (i,true))
  have ofree := centerFree
  have free : raw a.1 x=true ∧ raw a.1 L.special=true ∧ raw a.1 y=true := ⟨x0,ofree,y0⟩
  have left : raw a.1 (leftEnd A a)=false := closed _ _ ((C a.1).keeps_endpoints a.2).1
  have right : raw a.1 (rightEnd A a)=false := closed _ _ ((C a.1).keeps_endpoints a.2).2
  have sep : leftEnd A a≠rightEnd A a := by
    intro e
    change OddActual.image A a.1 (a.2,false)=OddActual.image A a.1 (a.2,true) at e
    exact Bool.noConfusion (congrArg Prod.snd (OddActual.image_inj A a.1 e))
  have lf (z) (h : raw a.1 z=true) : leftEnd A a≠z :=
    fun e => Bool.noConfusion (h.symm.trans (e ▸ left))
  have rt (z) (h : raw a.1 z=true) : z≠rightEnd A a :=
    fun e => Bool.noConfusion (h.symm.trans (e.symm ▸ right))
  have lx : L.special≠x := P.head_away (.passing (i,false))
  have ly : L.special≠y := P.head_away (.passing (i,true))
  have xy : x≠y := P.pass_heads_distinct i
  have nd : [leftEnd A a,x,L.special,y,rightEnd A a].Nodup := by
    simp [lf _ x0,lf _ ofree,lf _ y0,rt _ x0,rt _ ofree,rt _ y0,lx.symm,ly,xy,sep]
  let R := passingRecipe lo hi x L.special y free nd
  have h0 : 0<originalLength a := by omega
  let N := R.toNamed h0 closed (passing_live lo hi x L.special y free nd
    (P.head_adj (.passing (i,false))) (P.head_adj (.passing (i,true))))
  have off : N.offFixed L.special=[leftEnd A a,x,y,rightEnd A a] := by
    have le : leftEnd A a≠L.special := lf _ ofree
    have re : rightEnd A a≠L.special := (rt _ ofree).symm
    have w := passing_writes lo hi x L.special y free nd
    change (((passingMenu lo hi x L.special y free nd).fixed.map
      (passingMenu lo hi x L.special y free nd).names).filter _) = _
    have lp : (passingMenu lo hi x L.special y free nd).names 0=leftEnd A a := (R.fixed_left h0).2
    have rp : (passingMenu lo hi x L.special y free nd).names (Fin.last (originalLength a))=rightEnd A a :=
      (R.fixed_right h0).2
    rw [passing_positions]
    simp [lp,rp,w.1,w.2.1,w.2.2,lx.symm,ly.symm,le,re]
  refine ⟨N,rfl,rfl,?_,rfl,off,passing_clear lo hi x L.special y free nd⟩
  have advertised : ∀ d : Bool,P.edge (.passing (i,d))∈N.menu.heldEdges := by
    intro d
    have w := passing_writes lo hi x L.special y free nd
    cases d
    · let k : Fin (originalLength a) := ⟨mid-1,by omega⟩
      have kl : k.castSucc=⟨mid-1,by omega⟩ := rfl
      have kr : k.succ=⟨mid,by omega⟩ := Fin.ext (by change mid-1+1=mid; omega)
      have l : k.castSucc∈(passingMenu lo hi x L.special y free nd).fixed := by
        rw [kl,passing_positions]; simp
      have r : k.succ∈(passingMenu lo hi x L.special y free nd).fixed := by
        rw [kr,passing_positions]; simp
      have hx : N.menu.names k.castSucc=x := by rw [kl]; exact w.1
      have hy : N.menu.names k.succ=L.special := by rw [kr]; exact w.2.1
      rw [←P.identified (.passing (i,false)),Run.edge_ofDistinct_comm lx]
      exact FixedMenu.advertised N.menu k l r hx hy lx.symm
    · let k : Fin (originalLength a) := ⟨mid,by omega⟩
      have kl : k.castSucc=⟨mid,by omega⟩ := rfl
      have kr : k.succ=⟨mid+1,by omega⟩ := rfl
      have l : k.castSucc∈(passingMenu lo hi x L.special y free nd).fixed := by
        rw [kl,passing_positions]; simp
      have r : k.succ∈(passingMenu lo hi x L.special y free nd).fixed := by
        rw [kr,passing_positions]; simp
      have hx : N.menu.names k.castSucc=L.special := by rw [kl]; exact w.2.1
      have hy : N.menu.names k.succ=y := by rw [kr]; exact w.2.2
      rw [←P.identified (.passing (i,true))]
      exact FixedMenu.advertised N.menu k l r hx hy ly
  apply List.Perm.symm
  refine perm_of_sub_of_card ?_ ?_ ?_
  · have ne : P.edge (.passing (i,false))≠P.edge (.passing (i,true)) := fun e =>
      xy (congrArg (OddRow.other L.special) e)
    simp [ne]
  · intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact advertised false
    · exact advertised true
  · let l : Fin (originalLength a) := ⟨mid-1,by omega⟩
    let r : Fin (originalLength a) := ⟨mid,by omega⟩
    change N.menu.heldEdges.length≤[l,r].length
    apply FixedMenu.held_count_of_cover
    intro i hi
    have q := (N.menu.fixedEdges_mem i).mp hi
    rcases passing_only lo ‹mid+3≤originalLength a› x L.special y free nd i q.1 q.2 with e|e
    · exact List.mem_cons.mpr (.inl (Fin.ext e))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (Fin.ext e)))

theorem passing_named_exact (P : J.OddReceipt A.residual L.special raw)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin J.passing.length) (a : CropAddress C) (row : a.1=J.roleGuest (.passing (i,false)))
    (centerFree : raw a.1 L.special=true)
    (mid : Nat) (lo : 3≤mid) (hi : mid+3≤originalLength a) :
    ∃ N : Named A,N.addr=a ∧ N.menu.heldEdges.Perm [P.edge (.passing (i,false)),P.edge (.passing (i,true))] ∧
      N.menu.fixed.length=5 ∧
      N.offFixed L.special=[leftEnd A a,P.head (.passing (i,false)),
        P.head (.passing (i,true)),rightEnd A a] ∧
      ∀ u∉N.menu.fixed,∀ v∈N.menu.fixed,
        (PathMenu.line (originalLength N.addr)).Adj u v→N.menu.names v≠L.special := by
  obtain ⟨N,addr,_,held,small,sites,clear⟩ := passing_named_raw J P closed i a row centerFree mid lo hi
  exact ⟨N,addr,held,small,sites,clear⟩

theorem passing_named (P : J.OddReceipt A.residual L.special raw)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin J.passing.length) (a : CropAddress C) (row : a.1=J.roleGuest (.passing (i,false)))
    (centerFree : raw a.1 L.special=true)
    (mid : Nat) (lo : 3≤mid) (hi : mid+3≤originalLength a) :
    ∃ N : Named A,N.addr=a ∧ (∀ d : Bool,P.edge (.passing (i,d))∈N.menu.heldEdges) ∧
      N.menu.fixed.length=5 ∧ ∀ u∉N.menu.fixed,∀ v∈N.menu.fixed,
        (PathMenu.line (originalLength N.addr)).Adj u v→N.menu.names v≠L.special := by
  obtain ⟨N,addr,held,small,_,clear⟩ := passing_named_exact J P closed i a row centerFree mid lo hi
  exact ⟨N,addr,fun d => held.symm.subset (by cases d <;> simp),small,clear⟩

end BHPT.PathCase.StageG
