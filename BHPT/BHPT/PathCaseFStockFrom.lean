module
public import BHPT.PathCaseFPartition

@[expose] public section

/-! Construct FStock from the literal completed F graph. The
two exact balance equations are read out from zero discrepancy
on the actual active labels. -/

namespace BHPT.PathCase.SideLayout
variable {n : Nat} (L : SideLayout n)
variable (s : Fin (hostOrder n)→Bool)

private theorem as_int_count (A : List α) (p : α→Bool) :
    (A.map fun a => if p a then (1:Int) else 0).sum=((A.countP p):Int) := by
  induction A with
  | nil => rfl
  | cons a A ih => cases h : p a <;> simp [h,ih] <;> omega

private theorem as_neg_count (A : List α) (p : α→Bool) :
    (A.map fun a => if p a then (-1:Int) else 0).sum= -((A.countP p):Int) := by
  induction A with
  | nil => rfl
  | cons a A ih => cases h : p a <;> simp [h,ih] <;> omega

private theorem mapPerm {A B : List α} (h : A.Perm B) (f : α→Int) :
    (A.map f).sum=(B.map f).sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b L => simp [Int.add_left_comm]
  | trans a b ih jh => exact ih.trans jh

private theorem adj_mapEnds (A : Edge.Embedding n (hostOrder n)) (e : Edge n) :
    ((Edge.map A e).low=A.toFun e.low ∧ (Edge.map A e).high=A.toFun e.high) ∨
      ((Edge.map A e).low=A.toFun e.high ∧ (Edge.map A e).high=A.toFun e.low) := by
  unfold Edge.map Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

private theorem all_signed_map (A : Edge.Embedding n (hostOrder n)) (G : Graph n)
    (t : Bool) (same : ∀ y,s (A.toFun y)=t) (x : Fin (hostOrder n)) :
    signedStock s x (G.edges.map (Edge.map A)) =
      ((G.edges.countP fun e => decide (x=A.toFun e.low ∨ x=A.toFun e.high)):Int) := by
  unfold signedStock
  rw [List.map_map,←as_int_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  dsimp only [Function.comp_def]
  rcases adj_mapEnds A a with z|z
  · simp [signedEndpoints,z.1,z.2,same]
  · simp [signedEndpoints,z.1,z.2,same,or_comm]

private theorem side_signed (A : Edge.Embedding n (hostOrder n)) (G : Graph n)
    (t : Bool) (same : ∀ y,s (A.toFun y)=t) (i : Fin n) :
    signedStock s (A.toFun i) (G.edges.map (Edge.map A))=(G.degree i:Int) := by
  rw [all_signed_map s A G t same]
  unfold Graph.degree
  rw [List.countP_eq_length_filter]
  apply congrArg (fun W : List (Edge n) => (W.length:Int))
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact or_congr ⟨A.injective,congrArg A.toFun⟩ ⟨A.injective,congrArg A.toFun⟩

private theorem other_signed (A : Edge.Embedding n (hostOrder n)) (G : Graph n)
    (t : Bool) (same : ∀ y,s (A.toFun y)=t) (x : Fin (hostOrder n))
    (away : ∀ y,x≠A.toFun y) :
    signedStock s x (G.edges.map (Edge.map A))=0 := by
  rw [all_signed_map s A G t same]
  simp [away]

private theorem arc_ends' (z : Fin n×Fin n) :
    ((L.arc z).low=L.left.toFun z.1 ∧ (L.arc z).high=L.right.toFun z.2) ∨
      ((L.arc z).low=L.right.toFun z.2 ∧ (L.arc z).high=L.left.toFun z.1) := by
  unfold SideLayout.arc Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

private theorem left_cross_signed (C : List (Fin n×Fin n))
    (l : ∀ y,s (L.left.toFun y)=false) (r : ∀ y,s (L.right.toFun y)=true) (x : Fin n) :
    signedStock s (L.left.toFun x) (C.map L.arc)=-((C.countP fun e => e.1==x):Int) := by
  unfold signedStock
  rw [List.map_map,←as_neg_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  dsimp only [Function.comp_def]
  have b : L.left.toFun x=L.left.toFun a.1 ↔ x=a.1 := ⟨L.left.injective,congrArg L.left.toFun⟩
  by_cases hx : x=a.1
  · subst x
    rcases L.arc_ends' a with z|z <;> simp [signedEndpoints,z.1,z.2,L.separate,l,r]
  · have hy := Ne.symm hx
    rcases L.arc_ends' a with z|z <;> simp [signedEndpoints,z.1,z.2,b,L.separate,hx,hy]

private theorem right_cross_signed (C : List (Fin n×Fin n))
    (l : ∀ y,s (L.left.toFun y)=false) (r : ∀ y,s (L.right.toFun y)=true) (x : Fin n) :
    signedStock s (L.right.toFun x) (C.map L.arc)=-((C.countP fun e => e.2==x):Int) := by
  unfold signedStock
  rw [List.map_map,←as_neg_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  dsimp only [Function.comp_def]
  have b : L.right.toFun x=L.right.toFun a.2 ↔ x=a.2 := ⟨L.right.injective,congrArg L.right.toFun⟩
  have h : L.right.toFun x≠L.left.toFun a.1 := (L.separate a.1 x).symm
  by_cases hx : x=a.2
  · subst x
    have h' := (L.separate a.1 a.2).symm
    rcases L.arc_ends' a with z|z <;> simp [signedEndpoints,z.1,z.2,h',l,r]
  · have hy := Ne.symm hx
    rcases L.arc_ends' a with z|z <;> simp [signedEndpoints,z.1,z.2,b,h,hx,hy]

def pendingPairs (A : List (Fin j×Fin n)) : List (Fin (hostOrder n)×Fin (hostOrder n)) :=
  A.map fun z => (L.left.toFun z.2,L.right.toFun z.2)

theorem left_duties (A : List (Fin j×Fin n)) (x : Fin n) :
    endIncidence (L.left.toFun x) (L.pendingPairs A)=(A.countP fun z => z.2==x) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have h := L.separate x a.2
    have q : L.left.toFun x=L.left.toFun a.2 ↔ x=a.2 := ⟨L.left.injective,congrArg L.left.toFun⟩
    unfold pendingPairs endIncidence at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [ih]
    by_cases e : x=a.2
    · subst x
      simp [point,h,Nat.add_comm]
    · have f := Ne.symm e
      simp [point,h,q,e,f]

theorem right_duties (A : List (Fin j×Fin n)) (x : Fin n) :
    endIncidence (L.right.toFun x) (L.pendingPairs A)=(A.countP fun z => z.2==x) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have h := (L.separate a.2 x).symm
    have q : L.right.toFun x=L.right.toFun a.2 ↔ x=a.2 := ⟨L.right.injective,congrArg L.right.toFun⟩
    unfold pendingPairs endIncidence at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [ih]
    by_cases e : x=a.2
    · subst x
      simp [point,h,Nat.add_comm]
    · have f := Ne.symm e
      simp [point,h,q,e,f]

theorem final_exact_budget {G H : Graph (hostOrder n)} {g : Nat}
    (U : List (FRoute G g)) (lengths : ∀ R∈U,R.length=11)
    (job3 job11 : Nat) (cnt : U.length=job11)
    (pre : G.edges.length=3*job3+11*job11)
    (paid : G.edges.Perm (H.edges++FRoute.usage U)) :
    H.edges.length=3*job3 := by
  have aux (W : List (FRoute G g)) (l : ∀ R∈W,R.length=11) : (FRoute.usage W).length=11*W.length := by
    induction W with
    | nil => rfl
    | cons a W ih =>
      have q := l a (by simp)
      have w := ih (fun a z => l a (List.mem_cons_of_mem _ z))
      simp only [FRoute.usage,List.flatMap_cons,List.length_append,Run.edges_length,List.length_cons,Nat.mul_succ]
      rw [q]
      change (W.flatMap _).length=11*W.length at w
      omega
  have k := paid.length_eq
  rw [List.length_append,aux U lengths,cnt,pre] at k
  omega

/-- The final interval uses an actual paired stock with no
individual odd site or parallel mate-edge. -/
def finalStock (G : Graph (hostOrder n)) (A : List (Fin j×Fin n))
    (no : ∀ e∈G.edges,e.low≠L.special ∧ e.high≠L.special)
    (notPair : ∀ x,L.arc (x,x)∉G.edges)
    (l : ∀ x,s (L.left.toFun x)=false) (r : ∀ x,s (L.right.toFun x)=true)
    (uniq : A.Nodup) (mask : Fin j→List (Fin (hostOrder n)))
    (size : G.edges.length=3*A.length)
    (zero : ∀ x,FDiscrepancy s G (L.pendingPairs A) [] x=0) :
    FStock L j := by
  let M := induced G L.left
  let P := induced G L.right
  let C := L.crossing G
  have stock := L.actual_partition G no
  change ((M.edges.map (Edge.map L.left)++P.edges.map (Edge.map L.right))++C.map L.arc).Perm G.edges at stock
  have split (x : Fin (hostOrder n)) :
      signedStock s x G.edges =
        signedStock s x (M.edges.map (Edge.map L.left))+
        signedStock s x (P.edges.map (Edge.map L.right))+
        signedStock s x (C.map L.arc) := by
    have e := mapPerm stock (fun a => signedEndpoints s x a.low a.high)
    simpa only [signedStock,List.map_append,List.sum_append] using e.symm
  refine ⟨G,C,L.crossing_nd G,?_,M,P,stock,A,uniq,mask,size,?_,?_⟩
  · rintro ⟨a,b⟩ h e
    change a=b at e
    subst b
    exact notPair a ((L.crossing_mem G _).mp h)
  · intro x
    have h := zero (L.left.toFun x)
    rw [FDiscrepancy,split,side_signed s _ M false l,
      other_signed s _ P true r _ (fun y => L.separate x y),
      left_cross_signed L s _ l r,L.left_duties] at h
    change (M.degree x:Int)+0+-((C.countP fun a => a.1==x):Int)-
      ((A.countP fun a => a.2==x):Int)+0=0 at h
    omega
  · intro x
    have h := zero (L.right.toFun x)
    rw [FDiscrepancy,split,
      other_signed s _ M false l _ (fun y => (L.separate y x).symm),
      side_signed s _ P true r,right_cross_signed L s _ l r,L.right_duties] at h
    change 0+(P.degree x:Int)+-((C.countP fun a => a.2==x):Int)-
      ((A.countP fun a => a.2==x):Int)+0=0 at h
    omega

end BHPT.PathCase.SideLayout
