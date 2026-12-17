module
public import BHPT.PathProgramMarkMeter

@[expose] public section
namespace BHPT.PathCase.RawThin.MarkMeter
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor BHPT.TerminalMoments
variable {v g t : Nat} {G : PColorScale} {B : NativeBank v g}
  {T : PColorTargets B G} {scale : B.scale=inflationPair G.physicalKeep G.slotKeep G.ζ}
  (R : MarkMeter T t scale) (d : Nat) (ω : Address v g→Bool)
  (w : PlanAddress (bulkPlanSize (T.bulkPaint t scale) (realKeep ω))→Bool)
  (σ : BulkTape v g 5)
local notation "P" => (T.bulkPaint t scale)
local notation "ink" => SColorScale.ink.ordinarySlot
local notation "V" => (v:Rat)
local notation "ρ" => G.jointFloor
local notation "state" => (BulkGauge.state P d (realKeep ω) w)

private theorem priced {ι : Type} (L : List ι) (site : ι→Fin g×Fin v)
    (key : ι→Name v g)
    (inj : ∀ a b : Fin L.length,key (L.get a)=key (L.get b)→a=b)
    (inc : ∀ a,key a=.inr (site a).1 ∨ key a=.inl (site a).2)
    (marks : ι→List (RawAddress v g×Bool)) :
    let color (a : ι) := BulkWire.color (guestSlotPort (site a).1 (site a).2) ink
    let touch (a : ι) : key a=(color a).pair.1 ∨ key a=(color a).pair.2 := by
      unfold color BulkWire.pair BulkWire.atPort
      rw [guest_slot_literal];exact inc a
    let X := P3Read.one L key inj color touch (fun a=>R.weight (site a).1 (site a).2)
      (cap (v:=v) ρ) R.cap0 (fun a _=>R.weight_box _ _) marks
    scoreOf (X.late P d ω w) σ =
      (L.map fun a => indicator (takes (marks a) (raw ω))*
        slotFactor P state σ ink (site a).1 (site a).2*R.beta (site a).1).sum := by
  have h : (fun a=>R.weight (site a).1 (site a).2) =
      fun a=>R.beta (site a).1/(P).density (guestSlotPort (site a).1 (site a).2,ink) := by
    funext a; rw [weight,wanted]
  intro color touch X
  let q := fun a=>R.beta (site a).1/(P).density (guestSlotPort (site a).1 (site a).2,ink)
  have fit : ∀ i∈L,Box (q i) (cap (v:=v) ρ) := by
    intro i _
    rw [show q i=R.weight (site i).1 (site i).2 from congrFun h.symm i]
    exact R.weight_box _ _
  have eq : X=P3Read.one L key inj color touch q _ R.cap0 fit marks := by
    unfold X
    congr 1
  rw [eq]
  exact P3Read.one_normal_price L site P ink (fun a=>R.beta (site a).1) key inj inc _ R.cap0 fit marks d ω w σ

private theorem key_inj {ι : Type} {L : List ι} (nd : L.Nodup)
    {i j : Fin L.length} (e : L.get i=L.get j) : i=j :=
  Fin.ext ((List.nodup_iff_eq_of_getElem_eq.mp nd) i.val j.val i.isLt j.isLt e)

theorem column_late (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) (Z : List (Fin v)) :
    scoreOf ((R.column I nd y Z).late P d ω w) σ =
      (I.map fun i => indicator (Z.all (rawAllowed (raw ω) i))*slotFactor P state σ ink i y*R.beta i).sum := by
  have h := R.priced d ω w σ I (fun i=>(i,y)) Sum.inr
    (fun a b e=>key_inj nd (Sum.inr.inj e)) (fun _=>.inl rfl) (fun i=>columnMark i Z)
  simp only [columnMark_eval] at h
  exact h

private theorem eye (Q : Graph v) (x : Fin v) : AdjBit Q x x=false :=
  Bool.eq_false_iff.mpr (fun e => Graph.adj_ne ((adjBit_true ..).mp e) rfl)

theorem row_late (i : Fin g) (x : Fin v) :
    scoreOf ((R.row i x).late P d ω w) σ =
      ((List.finRange v).map fun y=>indicator (AdjBit (rawGraph (raw ω)) x y)*
        slotFactor P state σ ink i y*R.beta i).sum := by
  have h := R.priced d ω w σ (others x) (fun y=>(i,y.val)) (fun y=>Sum.inl y.val)
    (fun a b e=>key_inj (others_nodup x) (Subtype.ext (Sum.inl.inj e)))
    (fun _=>.inr rfl) (fun y=>[(.inl (Edge.ofDistinct x y.val y.property),true)])
  dsimp only at h
  let f := fun y=>indicator (AdjBit (rawGraph (raw ω)) x y)*slotFactor P state σ ink i y*R.beta i
  have hs := rat_sum_perm (List.perm_cons_erase (List.mem_finRange x)) f
  have fx : f x=0 := by simp [f,eye,indicator,Rat.zero_mul]
  rw [List.map_cons,List.sum_cons,fx,Rat.zero_add,←others_val,List.map_map] at hs
  rw [hs]
  exact h.trans (by
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    have t : takes [(.inl (Edge.ofDistinct x y.val y.property),true)] (raw ω)=
        AdjBit (rawGraph (raw ω)) x y.val := by
      simp [takes,validBit]
      exact Bool.eq_iff_iff.mpr ((adjBit_true ..).trans (raw_adj _ y.property)).symm
    rw [t];rfl)


include R in
private theorem observer_cap (X : P3Read v g 5) (count : X.column.count≤2*v)
    (cost : X.column.cap=cap (v:=v) G.jointFloor) :
    ((List.finRange X.column.count).map fun i=>
      if paidMarks X.markers ω i then (X.column.coeff i).abs else 0).sum ≤ 6/ρ := by
  have p := R.cap_price
  have c := rat_sum_map_le (List.finRange X.column.count)
    (fun i => if paidMarks X.markers ω i then (X.column.coeff i).abs else 0)
    (fun _ => X.column.cap) (fun i _ => by split
                                           · exact box_abs_le (X.column.small i)
                                           · exact X.column.cap0)
  apply Rat.le_trans c
  rw [rat_sum_const,List.length_finRange,←p,cost]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count) R.cap0

theorem column_cap (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) (Z : List (Fin v)) (few : g≤2*v) :
    let X := R.column I nd y Z
    ((List.finRange X.column.count).map fun i=>
      if paidMarks X.markers ω i then (X.column.coeff i).abs else 0).sum ≤ 6/ρ := by
  intro X
  apply R.observer_cap ω X _ rfl
  have h := nd.length_le_of_subset (l₂:=List.finRange g) (fun _ _=>List.mem_finRange _)
  rw [List.length_finRange] at h
  exact Nat.le_trans h few

theorem row_cap (i : Fin g) (x : Fin v) :
    let X := R.row i x
    ((List.finRange X.column.count).map fun i=>
      if paidMarks X.markers ω i then (X.column.coeff i).abs else 0).sum ≤ 6/ρ := by
  intro X
  apply R.observer_cap ω X _ rfl
  change (others x).length≤2*v
  rw [others_count];omega


variable {δ e : Rat} {s : Fin g→Rat} {k : BulkKeep v g}
local notation "st" => (BulkGauge.state P d k)
def Post (X : P3Read v g 5) (s : Fin g→Rat) (d : Nat) (ω : Address v g→Bool)
    {k : BulkKeep v g} (eq : realKeep ω=k)
    (m : PlanAddress (bulkPlanSize (T.bulkPaint t scale) k)→Bool) (σ : BulkTape v g 5)
    (δ e : Rat) : Prop :=
  Box (scoreOf (X.late P d ω (eq.symm ▸ m)) σ-
    expectation (probability G.reserve G.broad s) (coordinates v g) (scoreOf (X.early P)))
    (3*δ+e*((List.finRange X.column.count).map fun i=>
      if paidMarks X.markers ω i then (X.column.coeff i).abs else 0).sum)

theorem post_column (I : List (Fin g)) (nd : I.Nodup) (y : Fin v)
    (Z : List (Fin v)) (zs : Z.Nodup) (away : y∉Z)
    (eq : realKeep ω=k) (m : PlanAddress (bulkPlanSize P k)→Bool)
    (r0 : 0<G.broad) (few : g≤2*v) (e0 : 0≤e)
    (h : Post (T:=T) (scale:=scale) (t:=t) (R.column I nd y Z) s d ω eq m σ δ e) :
    Box ((I.map fun i=>indicator (Z.all (rawAllowed (raw ω) i))*
        slotFactor P (st m) σ ink i y*R.beta i).sum -
      (I.map fun i=>R.beta i*(s i)^Z.length).sum) (3*δ+e*(6/ρ)) := by
  subst k
  unfold Post at h
  rw [R.column_mean s r0 I nd y Z zs away,R.column_late] at h
  exact h.weaken (rat_add_le Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_left (R.column_cap ω I nd y Z few) e0))

theorem post_row (i : Fin g) (x : Fin v)
    (eq : realKeep ω=k) (m : PlanAddress (bulkPlanSize P k)→Bool)
    (home : Fin g→Fin v→Prop) (named : (P).bank.named home) (away : ¬home i x)
    (r0 : 0<G.broad) (e0 : 0≤e)
    (h : Post (T:=T) (scale:=scale) (t:=t) (R.row i x) s d ω eq m σ δ e) :
    Box (((List.finRange v).map fun y=>indicator (AdjBit (rawGraph (raw ω)) x y)*
        slotFactor P (st m) σ ink i y*R.beta i).sum -
      G.reserve*(((v-1:Nat):Rat)*R.beta i)) (3*δ+e*(6/ρ)) := by
  subst k
  unfold Post at h
  rw [R.row_mean s r0 home named i x away,R.row_late,rat_sum_const,others_count] at h
  exact h.weaken (rat_add_le Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_left (R.row_cap ω i x) e0))

end BHPT.PathCase.RawThin.MarkMeter
