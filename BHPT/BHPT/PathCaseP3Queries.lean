module
public import BHPT.PathCaseP3PaintReads
public import BHPT.PathCaseP3MarkedRow

@[expose] public section

/-! Concrete P3 rows and columns: the varying name is a true host or
guest. The numerator uses exactly the actual normal color, and the
denominator uses its originally posted intensity. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor
    BHPT.TerminalMoments
variable {v g c : Nat}

private theorem list_get_inj {ι : Type} {L : List ι} (nd : L.Nodup)
    {i j : Fin L.length} (e : L.get i=L.get j) : i=j :=
  Fin.ext ((List.nodup_iff_eq_of_getElem_eq.mp nd) i.val j.val i.isLt j.isLt e)

private theorem sum_get {ι : Type} (L : List ι) (f : ι→Rat) :
    ((List.finRange L.length).map (fun a=>f (L.get a))).sum=(L.map f).sum := by
  have eq : (List.finRange L.length).map (fun a=>L.get a)=L := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have h := congrArg (List.map f) eq
  rw [List.map_map] at h
  exact congrArg List.sum h

def P3Read.one {ι : Type} (L : List ι) (key : ι→Name v g)
    (inj : ∀ i j : Fin L.length, key (L.get i)=key (L.get j)→i=j)
    (wire : ι→BulkWire v g c)
    (touch : ∀ i,key i=(wire i).pair.1 ∨ key i=(wire i).pair.2)
    (weight : ι→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ i∈L,Box (weight i) cap)
    (markers : ι→List (RawAddress v g×Bool)) : P3Read v g c where
  column := {
    count := L.length
    arity := 1
    key i := key (L.get i)
    coverage I nd Y cover := by
      have h : (I.map (fun i=>key (L.get i))).Nodup := by
        apply List.pairwise_map.mpr
        exact nd.imp (fun ne eq=>ne (inj _ _ eq))
      have b := List.Nodup.length_le_of_subset h (l₂:=Y) (fun z hz=>by
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
        exact cover i hi)
      simpa only [List.length_map,Nat.one_mul] using b
    wires i := [wire (L.get i)]
    width _ := Nat.le_refl _
    reads i w hw := by
      rw [List.mem_singleton] at hw
      subst w
      exact touch (L.get i)
    coeff i := weight (L.get i)
    cap := cap
    cap0 := cap0
    small i := bound (L.get i) (L.get_mem i) }
  wire i := wire (L.get i)
  singleton _ := rfl
  markers i := markers (L.get i)

def P3Read.columnQuery (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) (Z : List (Fin v))
    (ink : Fin c) (weight : Fin g→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ i∈I,Box (weight i) cap) : P3Read v g c :=
  P3Read.one I Sum.inr (fun a b e=>list_get_inj nd (Sum.inr.inj e))
    (fun i=>.color (guestSlotPort i y) ink) (fun i=>by
      unfold BulkWire.pair BulkWire.atPort
      rw [guest_slot_literal]; exact .inl rfl) weight cap cap0 bound (fun i=>columnMark i Z)

def P3Read.rowQuery (i : Fin g) (x : Fin v) (Y : List {y : Fin v // x≠y})
    (nd : Y.Nodup) (ink : Fin c) (weight : Fin v→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ y∈Y,Box (weight y.val) cap) : P3Read v g c :=
  P3Read.one Y (fun y=>.inl y.val) (fun a b e=>list_get_inj nd (Subtype.ext (Sum.inl.inj e)))
    (fun y=>.color (guestSlotPort i y.val) ink) (fun y=>by
      unfold BulkWire.pair BulkWire.atPort
      rw [guest_slot_literal]; exact .inr rfl) (fun y=>weight y.val) cap cap0 bound
    (fun y=>[(.inl (Edge.ofDistinct x y.val y.property),true)])

private theorem slot_gate (w : Bool) (cap f : Rat) :
    (if w then cap*f else 0)=cap*(f*indicator w) := by
  cases w <;> simp [indicator,Rat.mul_zero,Rat.mul_one]

theorem P3Read.column_query_score (I : List (Fin g)) (nd : I.Nodup) (y : Fin v)
    (Z : List (Fin v)) (ink : Fin c) (weight : Fin g→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ i∈I,Box (weight i) cap) (P : BulkPaint v g c) (ω : Address v g→Bool) :
    scoreOf ((P3Read.columnQuery I nd y Z ink weight cap cap0 bound).early P) ω=
      (I.map fun i=>weight i*(nativeColorForecast P.bank P.rounds (guestSlotPort i y)
        (P.stock (guestSlotPort i y)) ink (realKeep ω)*indicator (Z.all (rawAllowed (raw ω) i)))).sum := by
  rw [P3Read.early_score]
  let f (i : Fin g) :=
    weight i*(nativeColorForecast P.bank P.rounds (guestSlotPort i y)
      (P.stock (guestSlotPort i y)) ink (realKeep ω)*indicator (Z.all (rawAllowed (raw ω) i)))
  have e := sum_get I f
  rw [←e]
  unfold p3Signal P3Read.columnQuery P3Read.one
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (if takes (columnMark (I.get i) Z) (raw ω) then weight (I.get i)*
    nativeColorForecast _ _ _ _ _ _ else 0)=f (I.get i)
  rw [columnMark_eval,slot_gate]

theorem P3Read.row_query_score (i : Fin g) (x : Fin v) (Y : List {y : Fin v // x≠y})
    (nd : Y.Nodup) (ink : Fin c) (weight : Fin v→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ y∈Y,Box (weight y.val) cap) (P : BulkPaint v g c) (ω : Address v g→Bool) :
    scoreOf ((P3Read.rowQuery i x Y nd ink weight cap cap0 bound).early P) ω=
      (Y.map fun y=>weight y.val*(nativeColorForecast P.bank P.rounds (guestSlotPort i y.val)
        (P.stock (guestSlotPort i y.val)) ink (realKeep ω)*
        indicator (AdjBit (rawGraph (raw ω)) x y.val))).sum := by
  rw [P3Read.early_score]
  let f (y : {y : Fin v // x≠y}) :=
    weight y.val*(nativeColorForecast P.bank P.rounds (guestSlotPort i y.val)
      (P.stock (guestSlotPort i y.val)) ink (realKeep ω)*indicator (AdjBit (rawGraph (raw ω)) x y.val))
  have e := sum_get Y f
  rw [←e]
  unfold p3Signal P3Read.rowQuery P3Read.one
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let y := Y.get a
  change (if takes [(.inl (Edge.ofDistinct x y.val y.property),true)] (raw ω) then weight y.val*
    nativeColorForecast _ _ _ _ _ _ else 0)=f y
  have e : AdjBit (rawGraph (raw ω)) x y.val=raw ω (.inl (Edge.ofDistinct x y.val y.property)) :=
    Bool.eq_iff_iff.mpr ((adjBit_true ..).trans (raw_adj _ y.property))
  have t : takes [(.inl (Edge.ofDistinct x y.val y.property),true)] (raw ω)=
      raw ω (.inl (Edge.ofDistinct x y.val y.property)) := by simp [takes,validBit]
  rw [t,slot_gate]
  simp only [f,e]
  rfl

theorem P3Read.column_query_mean (P : BulkPaint v g c)
    (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) (Z : List (Fin v)) (zs : Z.Nodup) (away : y∉Z)
    (ink : Fin c) (beta : Fin g→Rat) (cap : Rat) (cap0 : 0≤cap)
    (pv : ∀ i,(P.stock (guestSlotPort i y)).protMass=1-keepLaw q ρ (guestSlotPort i y))
    (iv : ∀ i,(P.stock (guestSlotPort i y)).idealVacant=
      nativeDyadicVacancyShore P.bank P.rounds (1-q) (1-ρ) (guestSlotPort i y))
    (stock : ∀ i∈I,0<(P.stock (guestSlotPort i y)).wanted ink)
    (bound : ∀ i∈I,Box (beta i/(P.stock (guestSlotPort i y)).wanted ink) cap) :
    let X := P3Read.columnQuery I nd y Z ink (fun i=>beta i/(P.stock (guestSlotPort i y)).wanted ink) cap cap0 bound
    expectation (probability q ρ s) (coordinates v g) (scoreOf (X.early P)) =
      (I.map fun i=>beta i*(s i)^Z.length).sum := by
  dsimp only
  rw [funext (P3Read.column_query_score I nd y Z ink _ cap cap0 bound P)]
  exact ordinary_P3_column_mean P.bank P.rounds q ρ s ρ0 I y Z zs away
    (fun i=>P.stock (guestSlotPort i y)) ink beta pv iv stock

theorem P3Read.row_query_mean (P : BulkPaint v g c)
    (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (home : Fin g→Fin v→Prop) (named : P.bank.named home)
    (i : Fin g) (x : Fin v) (away : ¬home i x)
    (Y : List {y : Fin v // x≠y}) (nd : Y.Nodup)
    (ink : Fin c) (beta : Fin v→Rat) (cap : Rat) (cap0 : 0≤cap)
    (pv : ∀ y,(P.stock (guestSlotPort i y)).protMass=1-keepLaw q ρ (guestSlotPort i y))
    (iv : ∀ y,(P.stock (guestSlotPort i y)).idealVacant=
      nativeDyadicVacancyShore P.bank P.rounds (1-q) (1-ρ) (guestSlotPort i y))
    (stock : ∀ y∈Y,0<(P.stock (guestSlotPort i y.val)).wanted ink)
    (bound : ∀ y∈Y,Box (beta y.val/(P.stock (guestSlotPort i y.val)).wanted ink) cap) :
    let X := P3Read.rowQuery i x Y nd ink (fun y=>beta y/(P.stock (guestSlotPort i y)).wanted ink) cap cap0 bound
    expectation (probability q ρ s) (coordinates v g) (scoreOf (X.early P)) =
      q*(Y.map (fun y=>beta y.val)).sum := by
  dsimp only
  rw [funext (P3Read.row_query_score i x Y nd ink _ cap cap0 bound P)]
  exact ordinary_P3_row_mean P.bank P.rounds home named q ρ s ρ0 i x away Y
    (fun y=>P.stock (guestSlotPort i y)) ink beta pv iv stock

theorem P3Read.column_query_once (I : List (Fin g)) (nd : I.Nodup) (y : Fin v)
    (Z : List (Fin v)) (ink : Fin c) (weight : Fin g→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ i∈I,Box (weight i) cap) :
    let X := P3Read.columnQuery I nd y Z ink weight cap cap0 bound
    ∀ a i j,a∈markAddresses (X.markers i)→a∈markAddresses (X.markers j)→i=j := by
  intro X a i j hi hj
  exact list_get_inj nd (column_mark_unique Z a hi hj)

private theorem edge_val_sum (x y : Fin v) (ne : x≠y) :
    (Edge.ofDistinct x y ne).low.val+(Edge.ofDistinct x y ne).high.val=x.val+y.val := by
  unfold Edge.ofDistinct
  split
  · rfl
  · exact Nat.add_comm ..

theorem P3Read.row_query_once (i : Fin g) (x : Fin v) (Y : List {y : Fin v // x≠y})
    (nd : Y.Nodup) (ink : Fin c) (weight : Fin v→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ y∈Y,Box (weight y.val) cap) :
    let X := P3Read.rowQuery i x Y nd ink weight cap cap0 bound
    ∀ a j z,a∈markAddresses (X.markers j)→a∈markAddresses (X.markers z)→j=z := by
  intro X a j z hj hz
  let y := Y.get j
  let w := Y.get z
  have g : ∀ u : {y : Fin v // x≠y},
      a∈markAddresses [(.inl (Edge.ofDistinct x u.val u.property),true)]→
      base a=.inl (Edge.ofDistinct x u.val u.property) := by
    intro u h
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
    rw [List.mem_singleton] at hb
    subst b
    exact fiber_of_member.mp hm
  have edgeEq := Sum.inl.inj ((g y hj).symm.trans (g w hz))
  have val := congrArg (fun e : Edge v=>e.low.val+e.high.val) edgeEq
  rw [edge_val_sum,edge_val_sum] at val
  have eq : y.val.val=w.val.val := by omega
  exact list_get_inj nd (Subtype.ext (Fin.ext eq))

end BHPT.PathCase.RawThin
