module
public import BHPT.PathCaseCOwned

@[expose] public section

/-! Fixed physical labels for C: same-index seven-path, odd endpoint,
and a passage through the odd vertex. No unsupported label is added
and the set of required fixed edges is the actual source adjacency. -/

namespace BHPT.PathCase.CPrecharge.FixedMenu
open BHPT.SmallCore

variable {v k : Nat}

private theorem lookup_exact (W : List (Fin (k+1)×Fin v))
    (nd : (W.map Prod.fst).Nodup) (a : Fin (k+1)) (x : Fin v) (m : (a,x)∈W) :
    W.lookup a=some x := by
  induction W with
  | nil => cases m
  | cons b W ih =>
    have s := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with e|m
    · subst b
      simp
    · have ne : b.1≠a := fun h => s.1 (List.mem_map.mpr ⟨(a,x),m,h.symm⟩)
      have w := ih s.2 m
      have t : (a == b.1)=false := beq_eq_false_iff_ne.mpr ne.symm
      simp [List.lookup,t,w]

def ofPairs (d : Fin v) (W : List (Fin (k+1)×Fin v))
    (nd : (W.map Prod.fst).Nodup) (distinct : (W.map Prod.snd).Nodup) : FixedMenu v k where
  names a := (W.lookup a).getD d
  fixed := W.map Prod.fst
  distinct := nd
  injective := by
    intro a b ma mb e
    obtain ⟨x,hx,a0⟩ := List.mem_map.mp ma
    obtain ⟨y,hy,b0⟩ := List.mem_map.mp mb
    subst a
    subst b
    have x0 : (x.1,x.2)∈W := by simpa using hx
    have y0 : (y.1,y.2)∈W := by simpa using hy
    rw [lookup_exact W nd _ _ x0,lookup_exact W nd _ _ y0] at e
    change x.2=y.2 at e
    -- Distinct host names imply that the two entries are one entry.
    have h : ∀ (U : List (Fin (k+1)×Fin v)), (U.map Prod.snd).Nodup →
        ∀ a∈U,∀ b∈U,a.2=b.2→a=b := by
      intro U
      induction U with
      | nil => intro _ a ha; cases ha
      | cons z W ih =>
        intro D a ha b hb w
        have p := List.nodup_cons.mp D
        rcases List.mem_cons.mp ha with ae|ha <;> rcases List.mem_cons.mp hb with be|hb
        · exact ae.trans be.symm
        · exact False.elim (p.1 (List.mem_map.mpr ⟨b,hb,w.symm.trans (congrArg Prod.snd ae)⟩))
        · exact False.elim (p.1 (List.mem_map.mpr ⟨a,ha,w.trans (congrArg Prod.snd be)⟩))
        · exact ih p.2 a ha b hb w
    exact congrArg Prod.fst (h W distinct x hx y hy e)

theorem ofPairs_name (d : Fin v) (W : List (Fin (k+1)×Fin v))
    (nd : (W.map Prod.fst).Nodup) (distinct : (W.map Prod.snd).Nodup)
    (a : Fin (k+1)) (x : Fin v) (m : (a,x)∈W) :
    (ofPairs d W nd distinct).names a=x := by
  simp [ofPairs,lookup_exact W nd a x m]

def sameIndex (a x y z : Fin v) (d : [a,x,y,z].Nodup) : FixedMenu v 7 :=
  ofPairs a [(0,a),(2,x),(3,y),(7,z)] (by change ([0,2,3,7]:List (Fin 8)).Nodup; decide) d

theorem sameIndex_edges (a x y z : Fin v) (d : [a,x,y,z].Nodup) (G : Graph v)
    (xy : G.Adj x y) : (sameIndex a x y z d).heldEdges=[Edge.ofDistinct x y (G.adj_ne xy)] := by
  let M := sameIndex a x y z d
  have branches : M.fixedEdges=[(2:Fin 7)] := by
    change ((List.finRange 7).filter fun i => decide (i.castSucc∈([0,2,3,7]:List (Fin 8)) ∧
      i.succ∈([0,2,3,7]:List (Fin 8))))=[2]
    decide
  let i : {i // i∈M.fixedEdges} := ⟨2,by simp [branches]⟩
  have e : M.fixedEdges.attach=[i] := by
    apply List.ext_getElem
    · simp [branches]
    · intro a h h'
      have q : a=0 := by simpa [branches] using h
      subst a
      apply Subtype.ext
      have z := (M.fixedEdges.attach[0]'h).property
      change (M.fixedEdges.attach[0]'h).val=2
      simpa only [branches,List.mem_singleton] using z
  have l : M.names (i.val.castSucc)=x := ofPairs_name _ _ _ _ 2 x (by simp)
  have r : M.names (i.val.succ)=y := ofPairs_name _ _ _ _ 3 y (by simp)
  change M.heldEdges=_
  rw [heldEdges,e,List.map_singleton]
  apply congrArg (fun x => [x])
  apply Subtype.ext
  unfold edgeName Edge.ofDistinct
  simp only [l,r]

def oddStart (k : Nat) (k0 : 2≤k) (o y z : Fin v) (d : [o,y,z].Nodup) : FixedMenu v k :=
  ofPairs o [(0,o),(⟨1,by omega⟩,y),(Fin.last k,z)] (by
    change ([(0:Fin (k+1)),⟨1,by omega⟩,Fin.last k]).Nodup
    have h1 : (0:Fin (k+1))≠Fin.last k := fun e => by
      have g := congrArg Fin.val e; change 0=k at g; omega
    have h2 : (⟨1,by omega⟩:Fin (k+1))≠Fin.last k := fun e => by
      have g := congrArg Fin.val e; change 1=k at g; omega
    have h3 : (0:Fin (k+1))≠⟨1,by omega⟩ := fun e => by
      have g := congrArg Fin.val e; change 0=1 at g; omega
    simp [h1,h2,h3]) d

def oddPass (k mid : Nat) (lo : 3≤mid) (hi : mid+3≤k)
    (a x o y z : Fin v) (d : [a,x,o,y,z].Nodup) : FixedMenu v k :=
  ofPairs a [(0,a),(⟨mid-1,by omega⟩,x),(⟨mid,by omega⟩,o),
     (⟨mid+1,by omega⟩,y),(Fin.last k,z)] (by
    let q : Fin (k+1) := ⟨mid-1,by omega⟩
    let r : Fin (k+1) := ⟨mid,by omega⟩
    let s : Fin (k+1) := ⟨mid+1,by omega⟩
    change ([0,q,r,s,Fin.last k]:List (Fin (k+1))).Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,
      List.nodup_nil,and_true,not_or]
    repeat' first | apply And.intro
    all_goals intro e; have f := congrArg Fin.val e; dsimp [q,r,s] at f; omega) d

end BHPT.PathCase.CPrecharge.FixedMenu
