module
public import Pivot.Chain.Contraction

/-! # Entry into the rows using the closing label

If there is an internal exit, use a prefix through that exit. We retain
the first edge in the first prefix listing. If the two ends agree away
from the last coordinate this edge opens the resulting cycle at a
different pair of rows. The first edge cannot undo the last left step
without creating a two-cycle.
-/
@[expose] public section
namespace Pivot

/-- A marked edge at the first crossing of a cut. -/
theorem Hamilton.crossing {α : Type} {S : α → Prop} {R : α → α → Prop} {x y : α}
    (p : Hamilton S R x y) (test : α → Prop) (start : test x)
    (outside : ∃ z, S z ∧ ¬test z) :
    ∃ u v, test u ∧ ¬test v ∧ Marked S R x y u v := by
  refine p.inductRows (fun T a b => test a → (∃ z, T z ∧ ¬test z) →
    ∃ u v, test u ∧ ¬test v ∧ Marked T R a b u v) ?_ ?_ start outside
  · rintro a ha ⟨_,rfl,ne⟩; exact (ne ha).elim
  · rintro a b c T nt e tail ih ha ⟨z,hz,ne⟩
    have ds : ∀ u, u = a → T u → False := by rintro _ rfl h; exact nt h
    by_cases hb : test b
    · obtain ⟨u,v,hu,hv,m⟩ := ih hb ⟨z,hz.resolve_left (fun eq => ne (eq.symm ▸ ha)),ne⟩
      exact ⟨u,v,hu,hv,(Hamilton.singleton a R).joinMarked m ds e⟩
    · exact ⟨a,b,ha,hb,(Hamilton.singleton a R).markJoin tail ds e⟩

namespace Line
variable {n k m : Nat}

/-- A row snake retaining an edge out of its first vertex in the
first row, regardless of the number of exterior states. -/
theorem firstMarked {A B V : Type} (D : Split A B V) (G : Net V)
    {s t : B → Nat} {a b : A → Nat}
    (out : Hamilton (G.exterior D).Valid Flip s t) (ne : a ≠ b)
    (rows : ∀ y, (G.exterior D).Valid y → Hamilton (G.interior D y).Valid Flip a b) :
    ∃ w z, (w = a ∨ w = b) ∧ Flip a z ∧
      Marked G.Valid Flip (D.paste a s) (D.paste w t) (D.paste a s) (D.paste z s) := by
  let F := fun y => (G.interior D y).Valid
  have first := rows s out.ends.1
  obtain ⟨z,e,tail⟩ := first.uncons ne
  have path := D.row_path (F := fun y x => F y x ∧ x ≠ a) (y := s) tail
  have p : Marked (D.row F s) Flip (D.paste a s) (D.paste b s) (D.paste a s)
      (D.paste z s) := by
    have m := (Hamilton.singleton (D.paste a s) Flip).markJoin path
      (by rintro _ rfl ⟨i,⟨_,ni⟩,eq⟩; exact ni (D.paste_inj eq).1) (D.flip_lo s e)
    apply m.congr
    intro v
    constructor
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨a,first.ends.1,rfl⟩
      · exact ⟨i,hi.1,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases eq : i = a
      · exact .inl (by rw [eq])
      · exact .inr ⟨i,⟨hi,eq⟩,rfl⟩
  by_cases eq : s = t
  · subst t
    refine ⟨b,z,.inr rfl,e,p.congr ?_⟩
    intro v
    rw [← G.rows_valid D v]
    exact ⟨fun h => ⟨s,out.ends.1,h⟩,by
      rintro ⟨i,hi,hv⟩
      have ei := out.sole i hi
      subst i; exact hv⟩
  obtain ⟨y,ed,rest⟩ := out.uncons eq
  have hp := rows t out.ends.2
  obtain ⟨w,hw,right⟩ := D.weave (F := F) (T := fun w => w = a ∨ w = b) rest
    (fun u hu _ => (rows u hu.1).rev Flip.symm) ⟨a,.inl rfl,hp.rev Flip.symm⟩ ⟨b,.inr rfl,hp⟩
  have full := p.joinRight right (by
    rintro _ ⟨i,_,rfl⟩ ⟨j,⟨_,nj⟩,u,_,eq⟩
    exact nj (D.paste_inj eq).2) (D.flip_hi b ed)
  refine ⟨w,z,hw,e,full.congr ?_⟩
  intro v
  rw [← G.rows_valid D v]
  constructor
  · rintro (h | ⟨i,hi,h⟩)
    · exact ⟨s,out.ends.1,h⟩
    · exact ⟨i,hi.1,h⟩
  · rintro ⟨i,hi,h⟩
    by_cases e : i = s
    · subst i; exact .inl h
    · exact .inr ⟨i,⟨hi,e⟩,h⟩

def CoreEq (x y : State n) : Prop := ∀ i : Fin n, i.val + 1 < n → x i = y i

theorem core_iff {x y : State (k+1)} :
    CoreEq x y ↔ x ∘ Fin.castAdd 1 = y ∘ Fin.castAdd 1 := by
  constructor
  · intro e
    exact funext fun i => e (i.castAdd 1) (by simp)
  · intro e i hi
    exact congrFun e ⟨i.val,by omega⟩

theorem close_edge {x y : State n} (core : CoreEq x y) (ne : x ≠ y)
    (hn : 0 < n) : Flip x y := by
  apply Fold.oneChange ne (lastPos n hn)
  intro i hi
  have : i.val + 1 ≠ n := fun e => hi ((lastPos_unique _).mp e)
  exact core i (by omega)

theorem firstNeighbour (G : Line n) {l c p : State n}
    (hn : 2 < n) (hl : Left G l) (hf : Forward G c) (hp : G.Valid p)
    (f : Flip l p) (change : ¬ CoreEq p l) :
    FreeFirst G p ∧ ¬ CoreEq p (firstBreak l c) := by
  obtain ⟨i,ne,eq⟩ := f
  have hi : i.val + 1 < n := by
    apply Classical.byContradiction
    intro bad
    exact change (fun j hj => (eq j (by intro e; subst j; omega)).symm)
  constructor
  · intro y same j hj
    apply Escapes.exit
    rw [Net.parent,same j (by omega)]
    by_cases ji : j = i
    · obtain ⟨a,ha⟩ := hasExit G hp j
      by_cases aj : a = j
      · subst a; exact ha.2
      · have g := ha.2
        rw [← eq a (by rw [← ji]; exact aj),(hl _).2] at g
        simp [leftHead,show 0<a.val by omega] at g
    · rw [← eq j ji,(hl _).2]
      simp [leftHead,hj]
  · intro bad
    let j : Fin n := ⟨n-2,by omega⟩
    let t : Fin n := ⟨n-1,by omega⟩
    have hj : j.val + 1 < n := by simp [j]; omega
    have ht : t.val + 1 = n := by simp [t]; omega
    have e1 : G.parent p j = some t := by
      rw [Net.parent,bad j hj,firstBreak,ite_eq_right (show j.val ≠ 0 by simp [j]; omega),
        (hf _ hj).2]
      simp [rightHead,hj,t,j,Fin.ext_iff]
      omega
    have e2 : G.parent p t = some j := by
      rw [Net.parent,← eq t (by omega),(hl _).2]
      simp [leftHead,t,j,Fin.ext_iff,show 0<n-1 by omega]
      omega
    suffices ∀ v, Escapes (G.parent p) v → v ≠ j ∧ v ≠ t from (this j (hp.2 j)).1 rfl
    intro v hv
    induction hv with
    | exit e =>
      exact ⟨fun h => by rw [h,e1] at e; contradiction,
        fun h => by rw [h,e2] at e; contradiction⟩
    | @step u v e _ ih =>
      exact ⟨fun h => ih.2 (Option.some.inj (e.symm.trans (by rw [h,e1]))),
        fun h => ih.1 (Option.some.inj (e.symm.trans (by rw [h,e2])))⟩

/-- If an internal exit is present, the listing can be ended at a
different prefix from either the all-left prefix or the first break. -/
theorem internalEntrySplit (G : Line (k+m)) {l c : State (k+m)}
    (h : ∀ j, j ≤ k+m → H j) (hl : Left G l) (hf : Forward G c)
    (diff : ∀ i, l i ≠ c i) (hk : 1 < k) (hm : 0 < m)
    {a : Nat} (ha : Exit G ((lastPos k (by omega)).castAdd m) a) :
    ∃ y, FreeFirst G y ∧ ¬ CoreEq y l ∧ ¬ CoreEq y (firstBreak l c) ∧
      Hamilton G.Valid Flip l y := by
  let D := interval k m
  let u := l ∘ Fin.castAdd m
  let t := turn (k := k) (m := m) c a
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have e : t i = c (D.lo i) := ite_eq_right (by simp [i]; omega)
  have ne : u ≠ t := fun eq => diff _ ((congrFun eq i).trans e)
  obtain ⟨b,out⟩ := oneEndedA (n := m) (fun j hj => h _ (by omega))
    (G.exterior D) _ _ (ext_left G hl) (ext_forward G hf)
  obtain ⟨w,z,em,f,mk⟩ := firstMarked D G out ne
    (fun y _ => prefixLists G hl hf hk ha (h k (by omega)) y)
  have start : D.paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd k) = l := D.paste_eta l
  rw [start] at mk
  let y := D.paste w b
  let q := D.paste z (l ∘ Fin.natAdd k)
  have first : Flip l q := by
    have e := D.flip_lo (l ∘ Fin.natAdd k) f
    rw [start] at e
    exact e
  have fresh : ¬ CoreEq q l := by
    intro same
    have eq : z = u := by
      funext p
      have e := same (D.lo p) (by simp [D]; omega)
      rw [show q (D.lo p) = z p from D.paste_lo _ _ _] at e
      exact e
    exact f.ne eq.symm
  have safe : FreeFirst G y := by
    rcases em with em | em
    · unfold y; rw [em]
      intro v eq p hp
      have low : p = D.lo i := Fin.ext hp
      apply Escapes.exit
      rw [Net.parent,eq p (by omega),low,D.paste_lo]
      exact (hl _).2.trans (by simp [leftHead,D,i])
    · unfold y; rw [em]
      exact freeRight G hf hk hm ha b
  by_cases endEq : CoreEq y l
  · have zl : l ≠ y := by
      intro ey
      have all : ∀ v, G.Valid v → v = l := (ey.symm ▸ mk.path : Hamilton G.Valid Flip l l).sole
      obtain ⟨A,B,_,p,_,cover,_⟩ := mk
      exact first.ne (all q ((cover q).mp (.inr p.ends.1))).symm
    have rotated := mk.rotate (close_edge endEq (Ne.symm zl) (by omega))
    have features := firstNeighbour G (by omega) hl hf rotated.ends.1 first fresh
    exact ⟨q,features.1,fresh,features.2,rotated.rev Flip.symm⟩
  · refine ⟨y,safe,endEq,?_,mk.path⟩
    intro bad
    rcases em with em | em
    · have h := bad (D.lo j) (by simp [D,j]; omega)
      unfold y at h
      rw [D.paste_lo,em,firstBreak,ite_eq_right (show (D.lo j).val ≠ 0 by simp [D,j])] at h
      exact diff _ h
    · have h := bad (D.lo i) (by simp [D,i]; omega)
      have ev : y (D.lo i) = c (D.lo i) := by
        unfold y; rw [D.paste_lo,em]; exact e
      rw [ev,firstBreak,ite_eq_left (show (D.lo i).val = 0 from rfl)] at h
      exact diff _ h.symm

theorem internalEntry (G : Line n) {l c : State n} (h : ∀ j, j ≤ n → H j)
    (hl : Left G l) (hf : Forward G c) (diff : ∀ i, l i ≠ c i)
    (internal : InternalExit G) :
    ∃ y, FreeFirst G y ∧ ¬ CoreEq y l ∧ ¬ CoreEq y (firstBreak l c) ∧
      Hamilton G.Valid Flip l y := by
  obtain ⟨i,hi,hj,a,ha⟩ := internal
  suffices ∀ k m, k+m=n → i.val+1=k →
      ∃ y, FreeFirst G y ∧ ¬ CoreEq y l ∧ ¬ CoreEq y (firstBreak l c) ∧
        Hamilton G.Valid Flip l y from this _ _ (by exact Nat.add_sub_of_le (Nat.le_of_lt hj)) rfl
  intro k m eq he
  subst n
  have hk : 1 < k := by omega
  have hm : 0 < m := by omega
  have e : i = (lastPos k (by omega)).castAdd m := Fin.ext (by simp [lastPos]; omega)
  rw [e] at ha; exact internalEntrySplit G h hl hf diff hk hm ha

theorem firstOnlyEntry (G : Line n) {l c : State n} (hn : 1<n)
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hf : Forward G c) (_only : onlyFirst G)
    (third : ∃ z, G.Valid z ∧ ¬ CoreEq z l) :
    ∃ x y, CoreEq x l ∧ ¬ CoreEq y l ∧ Hamilton G.Valid Flip x y := by
  obtain ⟨w,p⟩ := oneEndedA h G l c hl hf
  by_cases eq : CoreEq w l
  · have ne : w ≠ l := by
      intro e
      subst w
      obtain ⟨z,hz,nz⟩ := third
      exact nz (fun i _ => congrFun (p.sole _ hz) i)
    obtain ⟨u,v,hu,hv,m⟩ := p.crossing (fun z => CoreEq z l) (fun _ _ => rfl) third
    exact ⟨u,v,hu,hv,(m.rotate (close_edge eq ne (by omega))).rev Flip.symm⟩
  · exact ⟨l,w,fun _ _ => rfl,eq,p⟩

theorem firstOnlyFree (G : Line n) {x : State n} (hn : 1 < n)
    (only : onlyFirst G) (hx : G.Valid x) : FreeFirst G x := by
  obtain ⟨j,ex⟩ := hasExit G hx ⟨0,by omega⟩
  have e := only j _ ex
  intro y eq i hi
  have same := Fin.ext (hi.trans e.symm)
  subst i
  exact Escapes.exit (by rw [Net.parent,eq j (by omega),ex.2])

theorem closeLast (G : Line (k+1)) {c w : State (k+1)}
    (hc : Closing G c) (hw : G.Valid w) (safe : FreeFirst G w) :
    G.Valid (addLast (w ∘ Fin.castAdd 1) (c (Fin.last k))) := by
  let y := addLast (w ∘ Fin.castAdd 1) (c (Fin.last k))
  have hv : G.Valid (addLast (w ∘ Fin.castAdd 1) (w (Fin.last k))) := by
    rw [addLast_eta]; exact hw
  refine replaceLast G hv (hc (Fin.last k) rfl).1 (.step (j := 0) ?_ ?_)
  · simp [Net.parent,(hc (Fin.last k) rfl).2]
  · apply safe y _ _ rfl
    intro i hi
    exact addLast_low _ _ ⟨i.val,by omega⟩


/-- Nonclosing rows and their entry and exit points at the interface. -/
def Nonclosing (G : Line (k+1)) (c x : State (k+1)) : Prop :=
  G.Valid x ∧ x (Fin.last k) ≠ c (Fin.last k)

theorem nonclosingPath (G : Line (k+1)) {l c : State (k+1)}
    (hk : 0 < k) (h : ∀ j, j ≤ k+1 → H j)
    (hl : Left G l) (hf : Forward G c) (hc : Closing G c)
    (diff : ∀ i, l i ≠ c i)
    (choice : InternalExit G ∨ (onlyFirst G ∧ ∃ z, Nonclosing G c z ∧ ¬CoreEq z l)) :
    ∃ a b, CoreEq a l ∧ ¬ CoreEq b l ∧ (onlyFirst G ∨ ¬ CoreEq b (firstBreak l c)) ∧
    G.Valid (addLast (b ∘ Fin.castAdd 1) (c (Fin.last k))) ∧
    Hamilton (Nonclosing G c) Flip a b := by
  let i := Fin.last k
  let P := exclude G i (c i)
  have hp : Left P l := by
    intro j
    exact ⟨(exclude_mem _ _ _ _ _).mpr ⟨(hl j).1,by rintro rfl; exact diff _⟩,(hl j).2⟩
  have hq : Forward P c := by
    intro j hj
    exact ⟨(exclude_mem _ _ _ _ _).mpr ⟨(hf j hj).1,by intro e; rw [e] at hj; simp [i] at hj⟩,
      (hf j hj).2⟩
  have em : ∀ z, P.Valid z ↔ Nonclosing G c z := exclude_valid _ _ _
  rcases choice with internal | ⟨only,third⟩
  · have internal' : InternalExit P := by
      obtain ⟨j,hj,hj',a,ha⟩ := internal
      exact ⟨j,hj,hj',a,(exclude_mem _ _ _ _ _).mpr
        ⟨ha.1,by intro e; rw [e] at hj'; simp [i] at hj'⟩,ha.2⟩
    obtain ⟨y,free,fresh,other,p⟩ := internalEntry P h hp hq diff internal'
    have q := p.congr em
    exact ⟨l,y,fun _ _ => rfl,fresh,.inr other,closeLast G hc q.ends.2.1 free,q⟩
  · have only' : onlyFirst P := by
      intro j a ha
      exact only j a ⟨((exclude_mem _ _ _ _ _).mp ha.1).1,ha.2⟩
    obtain ⟨z,hz,ne⟩ := third
    obtain ⟨a,b,core,fresh,p⟩ := firstOnlyEntry P (by omega) h hp hq only' ⟨z,(em _).mpr hz,ne⟩
    have q := p.congr em
    have free := firstOnlyFree G (by omega) only q.ends.2.1
    exact ⟨a,b,core,fresh,.inl only,closeLast G hc q.ends.2.1 free,q⟩

end Line
end Pivot
