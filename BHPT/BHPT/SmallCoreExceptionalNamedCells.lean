module
public import BHPT.SmallCoreExceptionalCellRoster
public import BHPT.SmallCoreCapacity
public import BHPT.OriginalStock

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open SmallCore
variable {g : Nat} {α : Fin g→Type}

private theorem three_total (f : Fin 3→Nat) : Series f=f 0+f 1+f 2 := by
  simp [series_succ,series_zero,Nat.add_assoc] 

private theorem three_span_exact (w : Fin 3→Nat) (a : Nat) (span : ∀ i j,w i≤w j+a) :
    ∀ j,3*w j≤Series w+2*a ∧ Series w≤3*w j+2*a := by
  intro j
  rw [three_total]
  have h := j.isLt
  have e : j=0∨j=1∨j=2 := by
    have e : j.val=0∨j.val=1∨j.val=2 := by omega
    exact e.elim (fun p=>.inl (Fin.ext p)) (fun p=>p.elim (fun q=>.inr (.inl (Fin.ext q)))
      (fun q=>.inr (.inr (Fin.ext q))))
  rcases e with rfl|rfl|rfl
  · have a := span 0 1;have b := span 0 2;have c := span 1 0;have d := span 2 0
    omega
  · have a := span 1 0;have b := span 1 2;have c := span 0 1;have d := span 2 1
    omega
  · have a := span 2 0;have b := span 2 1;have c := span 0 2;have d := span 1 2
    omega

private theorem weighted_get (L : List β) (w : β→Nat) :
    Series (fun x : Fin L.length=>w (L.get x))=mass L w := by
  change (List.ofFn (w ∘ L.get)).sum=(L.map w).sum
  rw [←List.map_ofFn,show List.ofFn L.get=L from List.ofFn_getElem]

private theorem filtered_series (L : List β) (w : β→Nat) (mask : β→Bool) :
    Series (fun x : Fin L.length=>if mask (L.get x) then w (L.get x) else 0)=mass (L.filter mask) w := by
  rw [weighted_get L (fun u=>if mask u then w u else 0)]
  unfold mass
  exact (DegreeLedger.sum_filter_as_weight L mask w).symm

private theorem classified_series (kind : Fin g→Bool) (b : Bool) (w : Fin g→Nat) :
    Series (fun i=>if kind i=b then w i else 0)=mass ((List.finRange g).filter (fun i=>kind i==b)) w := by
  rw [show mass ((List.finRange g).filter (fun i=>kind i==b)) w =
        mass (List.finRange g) (fun i=>if kind i=b then w i else 0) from by
      unfold mass; rw [DegreeLedger.sum_filter_as_weight]; simp only [beq_iff_eq]]
  simp only [mass,Series,List.finRange,List.map_ofFn,Function.comp_def]

private theorem relabeled_bin {d : Nat} (w : Fin d→Nat) (c : Fin d→Fin 3) (E : Relabel 3) (j : Fin 3) :
    binLoad w (fun i=>E.back (c i)) j=binLoad w c (E.to j) := by
  unfold binLoad
  congr 1
  funext i
  have h : E.back (c i)=j↔c i=E.to j :=
    ⟨fun eq=>by simpa only [E.rightInv] using congrArg E.to eq,fun eq=>by rw [eq,E.leftInv]⟩
  simp only [h]

/-- The same named original sites are assigned once to physical cells.
Every row and both cumulative weights are exact sums, not densities. -/
structure NamedCellBook (L : (i : Fin g)→List (α i)) (w : (i : Fin g)→α i→Nat)
    (kind : Fin g→Bool) (m : Nat) where
  place : (i : Fin g)→α i→Fin 3
  total : ∀ i, Series (fun j=>mass ((L i).filter (fun u=>place i u==j)) (w i))=mass (L i) (w i)
  spread : ∀ i j k,mass ((L i).filter (fun u=>place i u==j)) (w i)≤
    mass ((L i).filter (fun u=>place i u==k)) (w i)+9*m
  pair : ∀ i j k,j≠k→mass ((L i).filter (fun u=>place i u==j)) (w i)+
    mass ((L i).filter (fun u=>place i u==k)) (w i)<6800*m
  balance : ∀ b j k,
    mass ((List.finRange g).filter (fun i=>kind i==b)) (fun i=>mass ((L i).filter (fun u=>place i u==j)) (w i))≤
    mass ((List.finRange g).filter (fun i=>kind i==b)) (fun i=>mass ((L i).filter (fun u=>place i u==k)) (w i))+9*m

namespace NamedCellBook
variable {L : (i : Fin g)→List (α i)} {w : (i : Fin g)→α i→Nat} {kind : Fin g→Bool}
  {m : Nat} (A : NamedCellBook L w kind m)

def namedWeight (i : Fin g) (j : Fin 3) : Nat :=
  mass ((L i).filter (fun u=>A.place i u==j)) (w i)

def classWeight (b : Bool) (j : Fin 3) : Nat :=
  mass ((List.finRange g).filter (fun i=>kind i==b)) (fun i=>A.namedWeight i j)

def classTotal (_A : NamedCellBook L w kind m) (b : Bool) : Nat :=
  mass ((List.finRange g).filter (fun i=>kind i==b)) (fun i=>mass (L i) (w i))

theorem class_total (b : Bool) : Series (A.classWeight b)=A.classTotal b := by
  rw [three_total]
  unfold classWeight classTotal
  rw [←classified_series,←classified_series,←classified_series,←classified_series,←series_add,←series_add]
  apply congrArg Series
  funext i
  by_cases h : kind i=b
  · simpa only [h,ite_true,three_total,namedWeight] using A.total i
  · simp [h]

/-- Two other cells contribute the only two errors: +18m, not +27m. -/
theorem class_window (b : Bool) (j : Fin 3) :
    3*A.classWeight b j≤A.classTotal b+18*m ∧
      A.classTotal b≤3*A.classWeight b j+18*m := by
  have bal : ∀ x y,A.classWeight b x≤A.classWeight b y+9*m := A.balance b
  have p := three_span_exact (A.classWeight b) (9*m) bal j
  rw [A.class_total] at p
  omega

/-- Natural floor means can be used in the physical scheduler without
paying a hidden per-guest rounding error. -/
theorem class_floor_window (b : Bool) (j : Fin 3) (m0 : 0<m) :
    let μ := A.classTotal b/m
    m*μ≤3*A.classWeight b j+18*m ∧ 3*A.classWeight b j≤m*μ+19*m := by
  intro μ
  have r := Nat.mod_add_div (A.classTotal b) m
  have q := Nat.mod_lt (A.classTotal b) m0
  have w := A.class_window b j
  change A.classTotal b % m+m*μ=A.classTotal b at r
  omega

end NamedCellBook

theorem named_cells (L : (i : Fin g)→List (α i)) (w : (i : Fin g)→α i→Nat)
    (kind : Fin g→Bool) (m : Nat) (m0 : 0<m)
    (nd : ∀ i,(L i).Nodup)
    (cap : ∀ i u,u∈L i→w i u≤9*m)
    (tot : ∀ i,mass (L i) (w i)≤10009*m) : Nonempty (NamedCellBook L w kind m) := by
  classical
  let weights (i) (x : Fin (L i).length) := w i ((L i).get x)
  let raw (i) : Fin (L i).length→Fin 3 := allocate (weights i)
  let rows (i) := binLoad (weights i) (raw i)
  have span (i : Fin g) : ∀ a b,rows i a≤rows i b+9*m :=
    allocate_span (weights i) (fun x=>cap i _ (List.get_mem _ _))
  let group (b : Bool) (i : Fin g) (j : Fin 3) := if kind i=b then rows i j else 0
  have groupSpan (b : Bool) : ∀ i a c,group b i a≤group b i c+9*m := by
    intro i a c
    by_cases h : kind i=b
    · simpa only [group,h,ite_true] using span i a c
    · simp [group,h]
  obtain ⟨R₀,eq₀⟩ := balance_cumulative (group false) (fun _=>0) (9*m) (by simp) (groupSpan false)
  obtain ⟨R₁,eq₁⟩ := balance_cumulative (group true) (fun _=>0) (9*m) (by simp) (groupSpan true)
  let rel (i : Fin g) : Relabel 3 := if kind i then R₁ i else R₀ i
  let pos (i : Fin g) (x : Fin (L i).length) := (rel i).back (raw i x)
  let place (i : Fin g) (u : α i) : Fin 3 :=
    if h : u∈L i then pos i (Classical.choose (List.get_of_mem h)) else 0
  have here (i : Fin g) (x : Fin (L i).length) : place i ((L i).get x)=pos i x := by
    let mem := List.get_mem (L i) x
    unfold place
    rw [dite_eq_left mem]
    congr 1
    apply Fin.ext
    exact (nd i).eq_of_getElem_eq (Classical.choose (List.get_of_mem mem)).isLt x.isLt
      (Classical.choose_spec (List.get_of_mem mem))
  let load (i : Fin g) (j : Fin 3) := mass ((L i).filter (fun u=>place i u==j)) (w i)
  have loadEq (i : Fin g) (j : Fin 3) : load i j=binLoad (weights i) (pos i) j := by
    unfold load binLoad
    rw [←filtered_series]
    apply congrArg Series
    funext x
    simp only [here,beq_iff_eq,weights]
  have opposite (i : Fin g) (j : Fin 3) : load i j=rows i ((rel i).to j) :=
    (loadEq i j).trans (relabeled_bin (weights i) (raw i) (rel i) j)
  have conserve (i : Fin g) : Series (load i)=mass (L i) (w i) := by
    rw [show load i=binLoad (weights i) (pos i) from funext (loadEq i),sum_binLoad]
    exact weighted_get (L i) (w i)
  have within (i : Fin g) (a b : Fin 3) : load i a≤load i b+9*m := by
    rw [opposite,opposite]
    exact span i _ _
  refine ⟨⟨place,conserve,within,?_,?_⟩⟩
  · intro i a b _
    change load i a+load i b<6800*m
    have ha := (three_span_exact (load i) (9*m) (within i) a).1
    have hb := (three_span_exact (load i) (9*m) (within i) b).1
    rw [conserve i] at ha hb
    have p := tot i
    omega
  · intro b j k
    change mass ((List.finRange g).filter (fun i=>kind i==b)) (fun i=>load i j)≤
      mass ((List.finRange g).filter (fun i=>kind i==b)) (fun i=>load i k)+9*m
    rw [←classified_series,←classified_series]
    cases b
    · simp only [Nat.zero_add] at eq₀
      have eq (i : Fin g) (c : Fin 3) :
          (if kind i=false then load i c else 0)=group false i ((R₀ i).to c) := by
        cases h : kind i <;> simp [h,group,opposite,rel]
      simpa only [←eq] using eq₀ j k
    · simp only [Nat.zero_add] at eq₁
      have eq (i : Fin g) (c : Fin 3) :
          (if kind i=true then load i c else 0)=group true i ((R₁ i).to c) := by
        cases h : kind i <;> simp [h,group,opposite,rel]
      simpa only [←eq] using eq₁ j k

end BHPT.SmallCore.ExceptionalSelected
