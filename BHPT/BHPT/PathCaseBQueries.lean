module
public import BHPT.PathCaseBColumnTransfer
public import BHPT.PathCaseP3Outer

@[expose] public section

/-! A fixed query inventory for the ordinary Stage-B density and
codegree tests consumed by C.1/C.3. The one- and two-site adjacency
menus are tested even if the later odd draw changes the selected guests. -/
namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble
variable {v g c : Nat}

def OneTwo (L : List α) [DecidableEq α] : List (List α) :=
  [[]] ++ L.map (fun x => [x]) ++ L.flatMap (fun x => (L.filter (· != x)).map (fun y => [x,y]))

theorem OneTwo.nd [DecidableEq α] {L : List α} {X : List α} (h : X∈OneTwo L) : X.Nodup := by
  simp only [OneTwo,List.mem_append,List.mem_singleton,List.mem_map,List.mem_flatMap,List.mem_filter,
    bne_iff_ne] at h
  rcases h with (rfl | ⟨x,_,rfl⟩) | ⟨x,_,y,⟨_,n⟩,rfl⟩
  · simp
  · simp
  · simpa [ne_comm] using n

theorem OneTwo.rank [DecidableEq α] {L : List α} {X : List α} (h : X∈OneTwo L) : X.length≤2 := by
  simp only [OneTwo,List.mem_append,List.mem_singleton,List.mem_map,List.mem_flatMap] at h
  rcases h with (rfl | ⟨x,_,rfl⟩) | ⟨x,_,y,_,rfl⟩ <;> simp

theorem OneTwo.full [DecidableEq α] {L X : List α} (sub : X⊆L) (h : X.Nodup) (k : X.length≤2) :
    X∈OneTwo L := by
  rcases X with _ | ⟨x,_ | ⟨y,_ | ⟨z,R⟩⟩⟩
  · simp [OneTwo]
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x,sub (by simp),rfl⟩))
  · have n : y≠x := by simpa [ne_comm] using h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,sub (by simp),
      List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨sub (by simp),by simp [n]⟩,rfl⟩⟩)
  · simp at k

def RawStar.room (i : Fin g) (X : List (Fin v)) (nd : X.Nodup) : RawStar v g :=
  ⟨X,[(i,true)],nd,by simp⟩

def RawStar.codegree (o : Fin v) (i j : Fin g) (ne : i≠j) : RawStar v g :=
  ⟨[o],[(i,true),(j,true)],by simp,by simp [ne]⟩

def RawColumn.one (I : List (Fin g)) (nd : I.Nodup) (o : Fin v) : RawColumn v g :=
  ⟨I,[(o,true)],nd,by simp⟩

def RawColumn.two (I : List (Fin g)) (nd : I.Nodup) (o x : Fin v) (ne : o≠x) : RawColumn v g :=
  ⟨I,[(o,true),(x,true)],nd,by simp [ne]⟩

theorem RawColumn.one_reads (I : List (Fin g)) (nd : I.Nodup) (o : Fin v) (f : Fin g→Fin v→Bool) :
    (RawColumn.one I nd o).physicalCount f=(I.filter fun i => f i o).length := by
  rw [RawColumn.physicalCount,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [RawColumn.condition_true]
  simp [RawColumn.one]

theorem RawColumn.two_reads (I : List (Fin g)) (nd : I.Nodup) (o x : Fin v) (ne : o≠x)
    (f : Fin g→Fin v→Bool) :
    (RawColumn.two I nd o x ne).physicalCount f=(I.filter fun i => f i o).countP (fun i => f i x) := by
  rw [List.countP_eq_length_filter,List.filter_filter,RawColumn.physicalCount,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [RawColumn.condition_true,Bool.and_eq_true]
  simp [RawColumn.two,and_comm]


theorem RawStar.room_reads (i : Fin g) (X : List (Fin v)) (nd : X.Nodup) (G : Graph v)
    (f : Fin g→Fin v→Bool) :
    (RawStar.room i X nd).physicalCount G f=(PathMenu.eligible (k:=0) G (fun _ => f i) 0 X).length := by
  apply RawStar.single_or_pair_menu
  intro x
  simp [RawStar.room]

theorem RawStar.codegree_reads (o : Fin v) (i j : Fin g) (ne : i≠j) (G : Graph v)
    (f : Fin g→Fin v→Bool) :
    (RawStar.codegree o i j ne).physicalCount G f=
      (PathMenu.eligible (k:=0) G (fun _ x => f i x && f j x) 0 [o]).length := by
  apply RawStar.single_or_pair_menu
  intro x
  simp [RawStar.codegree]

namespace RawThin.P3Outer
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge
variable {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
  {δ q ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}

theorem raw_query (t : RawQuery v g) (ht : t∈Q) (h : P3Outer L excluded Q P X δ q ρ s k) :
    Box ((t.actual (raw h.tape):Rat)*(v:Rat)⁻¹-t.forecast q s) δ :=
  (Classical.choose_spec h).2.2.1 t ht

/-- Both ordinary density costs and genuine parity payments are read
on the same exact P2/P3 tape. Test 5 is not used for this readout. -/
theorem B_rows {H : Graph v} {pnd : List (Fin v×Fin v)} {PC f : Nat}
    (R : LeafRoster.BReceipt (L:=L) (H:=H) pnd PC f)
    (h : P3Outer L excluded Q P X δ q ρ s k) (v0 : 0<v)
    (r u GC : Nat)
    (ea : ∀ x,edits (List.finRange v) (AdjBit (rawGraph (raw h.tape)) x) (AdjBit H x)≤r)
    (sa : ∀ i,edits (List.finRange v) (rawAllowed (raw h.tape) i) (L.allowed i)≤u)
    (gc : ∀ i,L.guestCount i≤GC) (S : RawStar v g) (S0 : RawQuery.neighbors S∈Q) :
    let debit := S.centers.length*(r+(PC+f+1))+S.flags.length*(u+GC)
    (S.forecast q s-δ)*(v:Rat)-(debit:Rat)≤(S.physicalCount R.residual R.free:Rat) ∧
    (S.physicalCount R.residual R.free:Rat)≤(S.forecast q s+δ)*(v:Rat)+(debit:Rat) :=
  S.from_receipt R (raw h.tape) s q δ v0 r u GC ea sa gc (raw_query (.neighbors S) S0 h)

theorem B_columns {H : Graph v} {pnd : List (Fin v×Fin v)} {PC f : Nat}
    (R : LeafRoster.BReceipt (L:=L) (H:=H) pnd PC f)
    (h : P3Outer L excluded Q P X δ q ρ s k) (v0 : 0<v) (u hc : Nat)
    (S : RawColumn v g)
    (sa : ∀ x,edits S.rows (fun i => rawAllowed (raw h.tape) i x) (fun i => L.allowed i x)≤u)
    (heads : ∀ x,L.headCount H R.bills x≤hc) (S0 : RawQuery.column S∈Q) :
    let debit := S.flags.length*(u+hc)
    (S.forecast s-δ)*(v:Rat)-(debit:Rat)≤(S.physicalCount R.free:Rat) ∧
    (S.physicalCount R.free:Rat)≤(S.forecast s+δ)*(v:Rat)+(debit:Rat) :=
  S.from_receipt R (raw h.tape) s δ v0 u hc sa heads (raw_query (.column S) S0 h)
end RawThin.P3Outer
end BHPT.PathCase
