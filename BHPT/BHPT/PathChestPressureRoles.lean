module
public import BHPT.PathChestPoolPrices

@[expose] public section

/-! The seven ordered physical edge witnesses of one E job. Admissibility
is tested entirely on the original two masks, actual anchored neighbours
and actual edge, not on a randomly completed path. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins PathEnumeration

variable {v g : Nat} {G : Graph v} (C : Piece G g 6)

def sealedEnds : Prop := C.free C.start=false ∧ C.free C.stop=false

/-- A particular directed traversal x→y of edge i.  The outer sites
are already installed; they are not charged a free-site factor. -/
def edgeLock (i : Fin 7) (x y : Fin v) : List (Fin 8 × Fin v) :=
  if i.val=0 then [(i.succ,y)] else if i.val=6 then [(i.castSucc,x)]
  else [(i.castSucc,x),(i.succ,y)]

def edgeHit (i : Fin 7) (x y : Fin v) (p : Fin 8→Fin v) :=
  decide (p i.castSucc=x ∧ p i.succ=y)

def edgeAllowed (i : Fin 7) (x y : Fin v) : Prop :=
  x∈C.pool i.castSucc ∧ y∈C.pool i.succ ∧
  (i.val=1 → G.Adj x C.start) ∧ (i.val=5 → G.Adj y C.stop)

def edgeArity (i : Fin 7) : Nat := if i.val=0 ∨ i.val=6 then 1 else 2
def edgeRank (i : Fin 7) : Nat := if i.val=1 ∨ i.val=5 then 2 else 1

theorem edgeLock_size (i : Fin 7) (x y : Fin v) :
    (edgeLock i x y).length=edgeArity i ∧ freeRank (edgeLock i x y)=edgeRank i := by
  let I (j : Fin 7) := if j.val=0 then [j.succ] else if j.val=6 then [j.castSucc]
    else [j.castSucc,j.succ]
  have size : ∀ j : Fin 7, (I j).length=edgeArity j ∧
      (exposed (PathMenu.line 7) (I j) [0,Fin.last 7]).length=edgeRank j := by decide
  have same : (edgeLock i x y).map Prod.fst=I i := by unfold I edgeLock; split <;> first | rfl | split <;> rfl
  rw [freeRank,same,← List.length_map (f:=Prod.fst) (as:=edgeLock i x y),same]
  exact size i

private theorem pool_free {a : Fin 8} {x : Fin v} (h : x∈C.pool a)
    (mn : 0<a.val) (mx : a.val<7) : C.free x=true := by
  unfold Piece.pool at h
  rw [dite_eq_right (by omega),dite_eq_right (by omega)] at h
  exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1

private theorem extend_old (s : sealedEnds C)
    {a : Fin 8} {x : Fin v} (h : x∈C.pool a) (mn : 0<a.val) (mx : a.val<7)
    (left : a.val=1 → G.Adj x C.start) (right : a.val=6 → G.Adj x C.stop) :
    Good (PathMenu.line 7) G C.pool ((a,x)::C.outerSites) := by
  have z := pool_free C h mn mx
  have q : a≠0 := fun e => by have f := congrArg Fin.val e; simp at f; omega
  have r : a≠Fin.last 7 := fun e => by have f := congrArg Fin.val e; simp at f; omega
  apply (C.outer_good (by decide)).grow
  · simp only [Piece.outerSites,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    exact fun h => h.elim q r
  apply (legalChoices_mem _ _ _ _ _ _).mpr
  have nx : x≠C.start := fun e => by have := s.1; grind only
  have ny : x≠C.stop := fun e => by have := s.2; grind only
  refine ⟨h,by simp [Piece.outerSites,nx,ny],?_⟩
  intro p hp e
  have ad := PathMenu.line_adj e
  simp only [Piece.outerSites,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · apply left; simp at ad; omega
  · apply right; simp at ad; omega

private theorem owns_interior {a : Fin 8} (mn : 0<a.val) (mx : a.val<7) :
    a∈(C.schedule (by decide)).next := by
  exact List.mem_map.mpr ⟨⟨a.val-1,by omega⟩,List.mem_finRange _,Fin.ext (by
    change a.val-1+1=a.val; omega)⟩

theorem edgeLock_good (s : sealedEnds C) (i : Fin 7) {x y : Fin v}
    (adj : G.Adj x y) (ok : edgeAllowed C i x y) :
    (edgeLock i x y).map Prod.fst⊆(C.schedule (by decide)).next ∧
    Good (PathMenu.line 7) G C.pool (edgeLock i x y++C.outerSites) := by
  obtain ⟨hx,hy,left,right⟩ := ok
  have i0 : i.castSucc.val=i.val := rfl
  have i1 : i.succ.val=i.val+1 := rfl
  have i7 := i.isLt
  unfold edgeLock
  split
  · rename_i j
    have e : i.castSucc=0 := Fin.ext j
    rw [e,C.pool_start,List.mem_singleton] at hx
    subst x
    exact ⟨(by intro a h; change a∈[i.succ] at h; rw [List.mem_singleton] at h; subst a
               exact owns_interior C (a:=i.succ) (by omega) (by omega)),
      extend_old C s hy (by omega) (by omega) (fun _ => G.adj_symm adj) (by omega)⟩
  split
  · rename_i j
    have e : i.succ=Fin.last 7 := Fin.ext (by change i.succ.val=7; omega)
    rw [e,C.pool_stop,List.mem_singleton] at hy
    subst y
    exact ⟨(by intro a h; change a∈[i.castSucc] at h; rw [List.mem_singleton] at h; subst a
               exact owns_interior C (a:=i.castSucc) (by omega) (by omega)),
      extend_old C s hx (by omega) (by omega) (by omega) (fun _ => adj)⟩
  refine ⟨?_,?_⟩
  · intro a ha
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact owns_interior C (by omega) (by omega)
  have e := extend_old C s hy (by omega) (by omega) (by omega) (fun h => right (by omega))
  have f := extend_old C s hx (by omega) (by omega) left (by omega)
  apply e.grow
  · have u := (List.nodup_cons.mp f.uniqueSource).1
    simp only [List.map_cons,List.mem_cons]
    exact fun h => h.elim (fun r => (show i.castSucc≠i.succ from by
      intro a; have := congrArg Fin.val a; omega) r) u
  apply (legalChoices_mem _ _ _ _ _ _).mpr
  refine ⟨hx,?_,?_⟩
  · have u := (List.nodup_cons.mp f.uniqueHost).1
    simp only [List.map_cons,List.mem_cons]
    exact fun h => h.elim (Graph.adj_ne adj) u
  intro p hp ep
  rcases List.mem_cons.mp hp with rfl|hr
  · exact adj
  exact f.preserve (i.castSucc,x) (by simp) _ (List.mem_cons_of_mem _ hr) ep


theorem edgeHit_allowed (i : Fin 7) (x y : Fin v) (E : Edge.Embedding 8 v)
    (m : E∈(C.schedule (by decide)).table) (hit : edgeHit i x y E.toFun=true) :
    edgeAllowed C i x y := by
  obtain ⟨p,e,t⟩ := ((C.schedule (by decide)).table_spec _).mp m
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
  refine ⟨p _,p _,?_,?_⟩
  · intro j
    have a : E.toFun 0=C.start := t (0,C.start) (by simp [Piece.schedule,Piece.outerSites])
    rw [←a,show i.castSucc=1 from Fin.ext j]
    exact G.adj_symm (e _ _ (PathMenu.line_step 7 0))
  · intro j
    have a : E.toFun (Fin.last 7)=C.stop :=
      t (Fin.last 7,C.stop) (by simp [Piece.schedule,Piece.outerSites])
    rw [←a,show i.succ=6 from Fin.ext (by change i.val+1=6; omega)]
    exact e _ _ (PathMenu.line_step 7 6)

noncomputable def directedMass (i : Fin 7) (x y : Fin v) :=
  (C.schedule (by decide)).uniform (fun E => edgeHit i x y E.toFun)

theorem directed_lock (i : Fin 7) (x y : Fin v) (ok : edgeAllowed C i x y) :
    directedMass C i x y = lockMass C (edgeLock i x y) := by
  unfold directedMass lockMass Schedule.uniform
  apply congrArg (fun k : Nat => (k:Rat)/((C.schedule (by decide)).table.length:Rat))
  apply List.countP_congr
  intro E m
  have t := (((C.schedule (by decide)).table_spec E).mp m).2.2
  unfold edgeLock
  split
  · rename_i p
    have a : E.toFun 0=C.start := t (0,C.start) (by simp [Piece.schedule,Piece.outerSites])
    have h := ok.1
    have b : i.castSucc=0 := Fin.ext p
    rw [b,C.pool_start,List.mem_singleton] at h
    simp only [edgeHit,b,a,h,decide_eq_true_eq,true_and,fitsLock,List.all_cons,List.all_nil,
      Bool.and_true]
  split
  · rename_i p
    have a : E.toFun (Fin.last 7)=C.stop :=
      t (Fin.last 7,C.stop) (by simp [Piece.schedule,Piece.outerSites])
    have h := ok.2.1
    have b : i.succ=Fin.last 7 := Fin.ext (by change i.val+1=7; omega)
    rw [b,C.pool_stop,List.mem_singleton] at h
    simp only [edgeHit,b,a,h,decide_eq_true_eq,and_true,fitsLock,List.all_cons,List.all_nil,
      Bool.and_true]
  simp only [edgeHit,decide_eq_true_eq,fitsLock,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_eq_true]

open Classical in
noncomputable def directedQuote (w d l h : Rat) (i : Fin 7) (x y : Fin v) :=
  if edgeAllowed C i x y then lockPrice w d l h (edgeArity i) (edgeRank i) else 0

theorem directed_band {w d l h : Rat} (H : PoolWindow C w d l h)
    (s : sealedEnds C) (i : Fin 7) {x y : Fin v} (adj : G.Adj x y) :
    directedQuote C w d l h i x y ≤ directedMass C i x y ∧
    directedMass C i x y ≤ directedQuote C w d h l i x y := by
  unfold directedQuote
  by_cases ok : edgeAllowed C i x y
  · have p := edgeLock_good C s i adj ok
    obtain ⟨size,rank⟩ := edgeLock_size i x y
    rw [ite_eq_left ok,ite_eq_left ok,directed_lock C i x y ok,←size,←rank]
    exact lock_band C H (edgeLock i x y) p.1 p.2
  · have e : (C.schedule (by decide)).table.countP (fun E => edgeHit i x y E.toFun)=0 :=
      List.countP_eq_zero.mpr (fun E m q => ok (edgeHit_allowed C i x y E m q))
    simp only [ite_eq_right ok,directedMass,Schedule.uniform,e,Rat.natCast_ofNat,Rat.div_def,
      Rat.zero_mul,Rat.le_refl,and_self]

end BHPT.PathCase.StageG
