module
public import BHPT.PathCaseBQueries

@[expose] public section

/-! Fixed rank-three menus and rank-two guest stock counts needed by
the two early sweeps. The canonical inventory is fixed before the
raw draw, including all possible adaptive choices of the odd host. -/
namespace BHPT.PathCase
open BHPT.SmallCore BHPT.AtomPrep.PinMerge
variable {v g : Nat}

private theorem bounded_sum (L : List α) (f : α→Nat) (q : Nat)
    (cap : ∀ x∈L,f x≤q) : (L.map f).sum≤L.length*q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h := cap a (by simp)
    have t := ih (fun b hb => cap b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem OneTwo.size [DecidableEq α] (L : List α) :
    (OneTwo L).length≤1+L.length+L.length*L.length := by
  have c (x : α) (_ : x∈L) : ((L.filter (· != x)).map (fun y => [x,y])).length≤L.length := by
    rw [List.length_map]
    exact List.length_filter_le ..
  have h := bounded_sum L _ _ c
  simpa only [OneTwo,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,List.length_map,
    List.length_flatMap] using Nat.add_le_add_left h (1+L.length)

def preBRows (v g : Nat) : List (RawQuery v g) :=
  let K := OneTwo (List.finRange v)
  (List.finRange g).flatMap fun i =>
    K.attach.map (fun X => .neighbors (RawStar.room i X.1 (OneTwo.nd X.2)))

def preBPairs (v g : Nat) : List (RawQuery v g) :=
  (List.finRange v).flatMap fun o =>
    (List.finRange g).flatMap fun i =>
      ((List.finRange g).filter (· != i)).attach.map (fun j =>
        .neighbors (RawStar.codegree o i j.1 (by
          have s := (List.mem_filter.mp j.2).2
          simpa [ne_comm] using s)))

def preBColumns (I : List (Fin g)) (nd : I.Nodup) : List (RawQuery v g) :=
  (List.finRange v).flatMap fun o =>
    .column (RawColumn.one I nd o) ::
    ((List.finRange v).filter (· != o)).attach.map (fun x =>
      .column (RawColumn.two I nd o x.1 (by
        have s := (List.mem_filter.mp x.2).2
        simpa [ne_comm] using s)))

def preBInventory (J J2 : List (Fin g)) (nJ : J.Nodup) (nJ2 : J2.Nodup) : List (RawQuery v g) :=
  (preBRows v g ++ preBPairs v g) ++ (preBColumns J nJ ++ preBColumns J2 nJ2)

theorem preB_room (J J2 : List (Fin g)) (nJ : J.Nodup) (nJ2 : J2.Nodup)
    (i : Fin g) (X : List (Fin v)) (nd : X.Nodup) (k : X.length≤2) :
    RawQuery.neighbors (RawStar.room i X nd)∈preBInventory J J2 nJ nJ2 := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,List.mem_map.mpr ?_⟩
  let A : {t // t∈OneTwo (List.finRange v)} := ⟨X,OneTwo.full (fun _ _ => List.mem_finRange _) nd k⟩
  exact ⟨A,List.mem_attach _ _,rfl⟩

theorem preB_pair (J J2 : List (Fin g)) (nJ : J.Nodup) (nJ2 : J2.Nodup)
    (o : Fin v) (i j : Fin g) (ne : i≠j) :
    RawQuery.neighbors (RawStar.codegree o i j ne)∈preBInventory J J2 nJ nJ2 := by
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨o,List.mem_finRange _,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ?_⟩⟩
  let B : {t // t∈(List.finRange g).filter (· != i)} :=
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using ne.symm⟩⟩
  exact ⟨B,List.mem_attach _ _,rfl⟩

theorem preB_one (I : List (Fin g)) (nd : I.Nodup) (o : Fin v) :
    RawQuery.column (RawColumn.one I nd o)∈preBColumns I nd := by
  exact List.mem_flatMap.mpr ⟨o,List.mem_finRange _,List.mem_cons_self ..⟩

theorem preB_two (I : List (Fin g)) (nd : I.Nodup) (o x : Fin v) (ne : o≠x) :
    RawQuery.column (RawColumn.two I nd o x ne)∈preBColumns I nd := by
  apply List.mem_flatMap.mpr
  refine ⟨o,List.mem_finRange _,List.mem_cons_of_mem _ (List.mem_map.mpr ?_)⟩
  let B : {t // t∈(List.finRange v).filter (· != o)} :=
    ⟨x,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using ne.symm⟩⟩
  exact ⟨B,List.mem_attach _ _,rfl⟩

private theorem columns_rank (I : List (Fin g)) (nd : I.Nodup)
    (t : RawQuery v g) (h : t∈preBColumns I nd) : t.rank≤2 := by
  obtain ⟨o,_,ho⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp ho with rfl | hm
  · change 1≤2
    decide
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    change 2≤2
    decide

theorem preB_rank (J J2 : List (Fin g)) (nJ : J.Nodup) (nJ2 : J2.Nodup)
    (t : RawQuery v g) (h : t∈preBInventory J J2 nJ nJ2) : t.rank≤3 := by
  simp only [preBInventory,List.mem_append] at h
  rcases h with (ha | hb) | (hc | hd)
  · obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp hm
    have r := OneTwo.rank X.2
    change X.1.length+1≤3
    omega
  · obtain ⟨o,_,hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    change 3≤3
    decide
  · exact Nat.le_trans (columns_rank _ _ t hc) (by decide)
  · exact Nat.le_trans (columns_rank _ _ t hd) (by decide)

theorem preB_size (J J2 : List (Fin g)) (nJ : J.Nodup) (nJ2 : J2.Nodup) :
    (preBInventory (v:=v) J J2 nJ nJ2).length≤g*(1+v+v*v)+v*(g*g)+2*(v*(1+v)) := by
  have a : (preBRows v g).length≤g*(1+v+v*v) := by
    unfold preBRows
    rw [List.length_flatMap]
    simpa only [List.length_finRange] using bounded_sum (List.finRange g)
      (fun i => (((OneTwo (List.finRange v)).attach).map fun X =>
        RawQuery.neighbors (RawStar.room i X.1 (OneTwo.nd X.2))).length)
      (1+v+v*v) (fun _ _ => by simpa only [List.length_map,List.length_attach,List.length_finRange]
        using (OneTwo.size (List.finRange v)))
  have b : (preBPairs v g).length≤v*(g*g) := by
    unfold preBPairs
    simp only [List.length_flatMap]
    simpa only [List.length_finRange] using bounded_sum (List.finRange v) _ (g*g) (fun _ _ => by
      simpa only [List.length_finRange] using bounded_sum (List.finRange g) _ g (fun i _ => by
        simpa only [List.length_map,List.length_attach,List.length_finRange] using
          (List.length_filter_le (l:=List.finRange g) (p:=(· != i)))))
  have col (I : List (Fin g)) (nd : I.Nodup) : (preBColumns (v:=v) I nd).length≤v*(1+v) := by
    unfold preBColumns
    rw [List.length_flatMap]
    simpa only [List.length_finRange] using bounded_sum (List.finRange v) _ (1+v) (fun o _ => by
      simp only [List.length_cons,List.length_map,List.length_attach,Nat.add_comm 1 v]
      have t := List.length_filter_le (l:=List.finRange v) (p:=(· != o))
      rw [List.length_finRange] at t
      omega)
  have c := col J nJ
  have d := col J2 nJ2
  simp only [preBInventory,List.length_append]
  omega

/-- The sampler can choose this whole family at a fixed exponent. -/
theorem preB_sample_size (J J2 : List (Fin g)) (nJ : J.Nodup) (nJ2 : J2.Nodup)
    (big : 16≤v) (gcap : g≤2*v) :
    (preBInventory (v:=v) J J2 nJ nJ2).length+v≤(sampleScale v)^32 := by
  have m := preB_size (v:=v) J J2 nJ nJ2
  let q := v*v
  let r := v*q
  have qv : v≤q := by
    have z := Nat.mul_le_mul_right v (show 1≤v by omega)
    simpa [q] using z
  have qr : q≤r := by
    change q≤v*q
    have z := Nat.mul_le_mul_right q (show 1≤v by omega)
    simpa using z
  have a : 1+v+v*v≤3*q := by change 1+v+q≤3*q; omega
  have b : g*(1+v+v*v)≤6*r := by
    refine Nat.le_trans (Nat.mul_le_mul gcap a) ?_
    exact Nat.le_of_eq (by dsimp [r]; ac_rfl)
  have c : v*(g*g)≤4*r := by
    refine Nat.le_trans (Nat.mul_le_mul_left v (Nat.mul_le_mul gcap gcap)) ?_
    exact Nat.le_of_eq (by dsimp [r,q]; ac_rfl)
  have d : 2*(v*(1+v))≤4*q := by
    have e := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left v (show 1+v≤2*v by omega))
    exact Nat.le_trans e (Nat.le_of_eq (by dsimp [q]; ac_rfl))
  have four : 16*r≤v^4 := by
    have e := Nat.mul_le_mul_right r big
    exact Nat.le_trans e (Nat.le_of_eq (by simp only [r,q,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl))
  exact sample_scale_test_count v _ 4 big (by omega)

end BHPT.PathCase
