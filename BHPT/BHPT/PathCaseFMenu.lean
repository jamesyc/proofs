module
public import BHPT.PathCaseFDelete
public import BHPT.PathCaseSidePatterns
public import BHPT.SmallCorePartial
public import BHPT.PathCaseRouting

@[expose] public section

/-! Deterministic fixed-position routing in a length-k real path.
The eligible menu uses precisely the already assigned neighbours of
the current position (at most two) and excludes all already-used
physical labels, including fixed labels prescribed later in the word. -/

namespace BHPT.PathCase.PathMenu
open SmallCore TerminalMoments

def consecutiveEdge (k : Nat) (i : Fin k) : Edge (k+1) :=
  Edge.ofDistinct i.castSucc i.succ (by intro h; have q := congrArg (fun j : Fin (k+1) => j.val) h; change i.val=i.val+1 at q; omega)

theorem consecutive_ends (k : Nat) (i : Fin k) :
    ((consecutiveEdge k i).low=i.castSucc ∧ (consecutiveEdge k i).high=i.succ) ∨
      ((consecutiveEdge k i).low=i.succ ∧ (consecutiveEdge k i).high=i.castSucc) := by
  unfold consecutiveEdge Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

theorem consecutive_inj (k : Nat) {i j : Fin k} (h : consecutiveEdge k i=consecutiveEdge k j) : i=j := by
  have a := consecutive_ends k i
  rw [h] at a
  have c := consecutive_ends k j
  rcases a with a|a <;> rcases c with c|c
  · exact Fin.ext (congrArg (fun z : Fin (k+1) => z.val) (a.1.symm.trans c.1))
  · have q := congrArg (fun z : Fin (k+1) => z.val) (a.1.symm.trans c.1)
    have r := congrArg (fun z : Fin (k+1) => z.val) (a.2.symm.trans c.2)
    change i.val=j.val+1 at q
    change i.val+1=j.val at r
    omega
  · have q := congrArg (fun z : Fin (k+1) => z.val) (a.1.symm.trans c.1)
    have r := congrArg (fun z : Fin (k+1) => z.val) (a.2.symm.trans c.2)
    change i.val+1=j.val at q
    change i.val=j.val+1 at r
    omega
  · apply Fin.ext
    have q := congrArg (fun z : Fin (k+1) => z.val) (a.1.symm.trans c.1)
    change i.val+1=j.val+1 at q
    omega

def line (k : Nat) : Graph (k+1) :=
  ⟨(List.finRange k).map (consecutiveEdge k),List.pairwise_map.mpr
    ((List.nodup_finRange _).imp fun ne e => ne (consecutive_inj k e))⟩

theorem line_step (k : Nat) (i : Fin k) : (line k).Adj i.castSucc i.succ := by
  refine ⟨consecutiveEdge k i,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,?_⟩
  rcases consecutive_ends k i with q|q
  · exact .inl ⟨q.1.symm,q.2.symm⟩
  · exact .inr ⟨q.2.symm,q.1.symm⟩

theorem line_witness {k : Nat} {x y : Fin (k+1)} (h : (line k).Adj x y) :
    ∃ i : Fin k, (x=i.castSucc ∧ y=i.succ) ∨ (x=i.succ ∧ y=i.castSucc) := by
  obtain ⟨e,hm,h⟩ := h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  refine ⟨i,?_⟩
  rcases consecutive_ends k i with a|a <;> rcases h with h|h
  · exact .inl ⟨h.1.trans a.1,h.2.trans a.2⟩
  · exact .inr ⟨h.1.trans a.2,h.2.trans a.1⟩
  · exact .inr ⟨h.1.trans a.1,h.2.trans a.2⟩
  · exact .inl ⟨h.1.trans a.2,h.2.trans a.1⟩

theorem line_adj {k : Nat} {x y : Fin (k+1)} (h : (line k).Adj x y) :
    x.val+1=y.val ∨ y.val+1=x.val := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := line_witness h
  · exact .inl rfl
  · exact .inr rfl

theorem at_most_two {k : Nat} (x : Fin (k+1)) (U : List (Fin (k+1))) (d : U.Nodup) :
    (U.filter (AdjBit (line k) x)).length≤2 := by
  let p (y : Fin (k+1)) := decide (x.val+1=y.val)
  let q (y : Fin (k+1)) := decide (y.val+1=x.val)
  have e (W : List (Fin (k+1))) :
      (W.filter (fun y => p y||q y)).length≤(W.filter p).length+(W.filter q).length := by
    induction W with
    | nil => simp
    | cons a W ih => cases hx : p a <;> cases hy : q a <;> simp [hx,hy] <;> omega
  have inc : U.filter (AdjBit (line k) x)⊆U.filter (fun y => p y||q y) := by
    intro y hy
    obtain ⟨w,h⟩ := List.mem_filter.mp hy
    have z := line_adj ((adjBit_true ..).mp h)
    exact List.mem_filter.mpr ⟨w,Bool.or_eq_true_iff.mpr (z.imp decide_eq_true decide_eq_true)⟩
  have a : (U.filter p).length≤1 := singleton_count_by_unique U d p (fun y z _ _ a b =>
    Fin.ext ((decide_eq_true_eq.mp a).symm.trans (decide_eq_true_eq.mp b)))
  have b : (U.filter q).length≤1 := singleton_count_by_unique U d q (fun y z _ _ a b => by
    have a' : y.val+1=x.val := decide_eq_true_eq.mp a
    have b' : z.val+1=x.val := decide_eq_true_eq.mp b
    exact Fin.ext (by omega))
  have n : (U.filter (AdjBit (line k) x)).Nodup := d.filter _
  have c := n.length_le_of_subset inc
  have f := e U
  omega

variable {v k : Nat} (G : Graph v)

noncomputable def eligible (good : Fin (k+1)→Fin v→Bool) (i : Fin (k+1)) (X : List (Fin v)) :
    List (Fin v) :=
  (List.finRange v).filter fun x => good i x && X.all (fun y => AdjBit G x y)

theorem mem_eligible (good : Fin (k+1)→Fin v→Bool) (i : Fin (k+1)) (X : List (Fin v)) (x : Fin v) :
    x∈eligible G good i X ↔ good i x=true ∧ ∀ y∈X,G.Adj x y := by
  simp [eligible,List.all_eq_true,adjBit_true]

private theorem nodup_images {S : List (Fin (k+1))}
    (f : PartialEmbedding (line k) G S) (T : List (Fin (k+1))) (sub : T⊆S) (td : T.Nodup) :
    (T.map f.image).Nodup := by
  induction T with
  | nil => simp
  | cons a T ih =>
    have h := List.nodup_cons.mp td
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun _ q => sub (List.mem_cons_of_mem _ q)) h.2⟩
    intro m
    obtain ⟨x,xm,e⟩ := List.mem_map.mp m
    have y := f.injectiveOn (sub (List.mem_cons_of_mem _ xm)) (sub (by simp)) e
    exact h.1 (y ▸ xm)

theorem complete_fill (good : Fin (k+1)→Fin v→Bool) (todo old : List (Fin (k+1)))
    (N : (todo++old).Nodup) (f : PartialEmbedding (line k) G old)
    (room : ∀ i∈todo,∀ X : List (Fin v), X.Nodup → X.length≤2 →
       k+1<(eligible G good i X).length) :
    ∃ A : List (Fin (k+1)), ∃ u : PartialEmbedding (line k) G A,
      A.Perm (todo++old) ∧
      (∀ i∈old,u.image i=f.image i) ∧ (∀ i∈todo,good i (u.image i)=true) := by
  induction todo generalizing old with
  | nil => exact ⟨old,f,by simp,fun _ _ => rfl,by simp⟩
  | cons i todo ih =>
    have i0 : i∉old := fun q => (List.nodup_cons.mp N).1 (List.mem_append_right _ q)
    have oldD := (List.nodup_append.mp (List.nodup_cons.mp N).2).2.1
    let Z := old.filter (AdjBit (line k) i)
    let Y := Z.map f.image
    have Yd : Y.Nodup := nodup_images G f Z
      (fun _ h => (List.mem_filter.mp h).1) (oldD.filter _)
    have Yl : Y.length≤2 := by simpa only [Y,Z,List.length_map] using at_most_two i old oldD
    have oLen := oldD.length_le_of_subset (show old⊆List.finRange (k+1) from fun _ _ => List.mem_finRange _)
    rw [List.length_finRange] at oLen
    have candidates := room i (by simp) Y Yd Yl
    have big : (old.map f.image).length<(eligible G good i Y).length := by
      rw [List.length_map]
      exact Nat.lt_of_le_of_lt oLen candidates
    have nd : (eligible G good i Y).Nodup := (List.nodup_finRange _).filter _
    obtain ⟨x,xm,x0⟩ := fresh_of_length_lt nd big
    have h := (mem_eligible G good i Y x).mp xm
    have edges : ∀ z∈old,(line k).Adj i z → G.Adj x (f.image z) := by
      intro z zm iz
      exact h.2 _ (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨zm,(adjBit_true ..).mpr iz⟩,rfl⟩)
    let a := f.grow i x i0 x0 edges
    obtain ⟨A,u,per,keep,g1⟩ := ih (i::old)
      ((List.perm_middle (a:=i)).nodup_iff.mpr N) a (fun i mi => room i (List.mem_cons_of_mem _ mi))
    refine ⟨A,u,per.trans (List.perm_middle (a:=i)),?_,?_⟩
    · intro j hj
      exact (keep j (List.mem_cons_of_mem _ hj)).trans (f.grow_old i0 x0 edges hj)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|r
      · rw [keep j (by simp),f.grow_self]
        exact h.1
      · exact g1 j r

/-- Extend named fixed positions of a true path, preserving all old
labels and using the appropriate currently free site for every
new position. In the application k=11; the theorem also applies to
shorter reserved pieces in C–E. -/
theorem realize (good : Fin (k+1)→Fin v→Bool) (S : List (Fin (k+1)))
    (sd : S.Nodup) (f : PartialEmbedding (line k) G S)
    (room : ∀ i∉S,∀ X : List (Fin v), X.Nodup → X.length≤2 →
       k+1<(eligible G good i X).length) :
    ∃ R : Run G k, (∀ i∈S,R.site i=f.image i) ∧ (∀ i∉S,good i (R.site i)=true) := by
  let T := Hall.without (List.finRange (k+1)) S
  have per : (T++S).Perm (List.finRange (k+1)) :=
    (List.perm_append_comm.trans (Hall.perm_without (List.nodup_finRange _) sd
      (fun _ _ => List.mem_finRange _)))
  obtain ⟨A,u,e,old,new⟩ := complete_fill G good T S
    (per.nodup_iff.mpr (List.nodup_finRange _)) f
    (fun i hi => room i (Hall.mem_without.mp hi).2)
  have cover (x : Fin (k+1)) : x∈A := (e.trans per).symm.subset (List.mem_finRange _)
  let R : Run G k :=
    ⟨u.image,fun e => u.injectiveOn (cover _) (cover _) e,
      fun i => u.adjacent (cover _) (cover _) (line_step k i)⟩
  exact ⟨R,old,fun i hi => new i (Hall.mem_without.mpr ⟨List.mem_finRange _,hi⟩)⟩

end BHPT.PathCase.PathMenu

namespace BHPT.PathCase.FPattern
open SmallCore
variable {v : Nat} (p : FPattern) (G : Graph v)

def fixedList : List (Fin 12) := (List.finRange 12).filter p.fixed

@[simp] theorem fixed_mem (i : Fin 12) : i∈p.fixedList ↔ p.fixed i=true := by simp [fixedList]

def seed (a : Fin 12→Fin v)
    (inj : ∀ x∈p.fixedList,∀ y∈p.fixedList,a x=a y→x=y) :
    PartialEmbedding (PathMenu.line 11) G p.fixedList where
  image := a
  injectiveOn := fun x y e => inj _ x _ y e
  adjacent := by
    intro x y hx hy q
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := PathMenu.line_witness q
    · have h := p.no_adjacent_fixed i
      rw [(p.fixed_mem _).mp hx,(p.fixed_mem _).mp hy] at h
      exact False.elim (Bool.noConfusion h)
    · have h := p.no_adjacent_fixed i
      rw [(p.fixed_mem _).mp hy,(p.fixed_mem _).mp hx] at h
      exact False.elim (Bool.noConfusion h)

def legalFree (free : Fin v→Bool) (side : Fin v→Bool) (swap : Bool) (i : Fin 12)
    (x : Fin v) := free x && (side x == (p.side i != swap))

theorem select_walk (a : Fin 12→Fin v)
    (inj : ∀ x∈p.fixedList,∀ y∈p.fixedList,a x=a y→x=y)
    (free side : Fin v→Bool) (swap : Bool)
    (fixedSide : ∀ i∈p.fixedList,side (a i)=(p.side i != swap))
    (room : ∀ i∉p.fixedList,∀ Y : List (Fin v), Y.Nodup → Y.length≤2 →
      12 < (PathMenu.eligible G (p.legalFree free side swap) i Y).length) :
    ∃ R : Run G 11,
      (∀ i∈p.fixedList,R.site i=a i) ∧
      (∀ i∉p.fixedList,free (R.site i)=true) ∧
      (∀ i,side (R.site i)=(p.side i != swap)) := by
  obtain ⟨R,x,y⟩ := PathMenu.realize G (p.legalFree free side swap) p.fixedList
    ((List.nodup_finRange _).filter _) (p.seed G a inj) room
  exact ⟨R,x,fun i h => (Bool.and_eq_true_iff.mp (y i h)).1,fun i => by
    by_cases h : i∈p.fixedList
    · rw [x i h]; exact fixedSide i h
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (y i h)).2⟩

end BHPT.PathCase.FPattern
