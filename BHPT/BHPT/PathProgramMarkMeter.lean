module
public import BHPT.PathProgramWholeSample
public import BHPT.PathCaseAPaintP3
public import BHPT.PathCaseP3PricingJoin

@[expose] public section

namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor BHPT.TerminalMoments
variable {v g t d M D C j : Nat} {G : PColorScale} {B : NativeBank v g}
  {T : PColorTargets B G} {scale : B.scale=inflationPair G.physicalKeep G.slotKeep G.ζ}

structure MarkMeter {v g : Nat} {B : NativeBank v g} {G : PColorScale}
    (T : PColorTargets B G) (t : Nat) (scale : B.scale=inflationPair G.physicalKeep G.slotKeep G.ζ) where
  v0 : 0<v
  mass : Fin g→Rat
  low : ∀ i,0≤mass i
  high : ∀ i,mass i≤3*(v:Rat)

namespace MarkMeter
variable (R : MarkMeter T t scale)
local notation "Paint" => (T.bulkPaint t scale)
local notation "ink" => SColorScale.ink.ordinarySlot
local notation "V" => (v:Rat)
local notation "ρ" => G.jointFloor

def beta (i : Fin g) := R.mass i/V/V
def cap {v : Nat} (θ : Rat) := (3/(v:Rat))/θ
def weight (i : Fin g) (y : Fin v) := R.beta i/((Paint).stock (guestSlotPort i y)).wanted ink

theorem floor (i : Fin g) (y : Fin v) :
    ρ≤((Paint).stock (guestSlotPort i y)).wanted ink := by
  have b := T.path_degree_slot_floor t scale i y
  rw [T.color_density] at b
  exact Rat.le_trans G.joint_floor.2.2.1 b

theorem wanted (i : Fin g) (y : Fin v) :
   ((Paint).stock (guestSlotPort i y)).wanted ink=(Paint).density (guestSlotPort i y,ink) := by
  rw [T.color_density];rfl

include R in
theorem cap0 : 0≤cap (v:=v) ρ := Rat.le_of_lt (Rat.mul_pos
  (Rat.mul_pos (by decide : (0:Rat)<3) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr R.v0)))
  (Rat.inv_pos.mpr G.joint_floor.1))

theorem weight_box (i : Fin g) (y : Fin v) : Box (R.weight i y) (cap (v:=v) ρ) := by
  have a := Rat.natCast_pos.mpr R.v0
  let p := ((Paint).stock (guestSlotPort i y)).wanted ink
  have m : ρ≤p := floor (T:=T) (t:=t) (scale:=scale) i y
  have f := G.joint_floor.1
  have u : 0<p := by grind only
  have b : 0≤R.beta i := Rat.mul_nonneg
    (Rat.mul_nonneg (R.low i) (Rat.le_of_lt (Rat.inv_pos.mpr a))) (Rat.le_of_lt (Rat.inv_pos.mpr a))
  have h : R.beta i≤3/V := by
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (Rat.inv_pos.mpr a))
    apply Rat.le_of_mul_le_mul_right _ a
    rw [Rat.div_mul_cancel (Rat.ne_of_gt a)]
    exact R.high i
  have w := R.cap0
  have c : 0≤R.weight i y := Rat.mul_nonneg b (Rat.le_of_lt (Rat.inv_pos.mpr u))
  refine ⟨by grind only,?_⟩
  apply Rat.le_of_mul_le_mul_right _ u
  change R.beta i/p*p≤_
  rw [Rat.div_mul_cancel (Rat.ne_of_gt u)]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left m w)
  unfold cap
  rw [Rat.div_mul_cancel (Rat.ne_of_gt f)]
  exact h

include R in
theorem cap_price : ((2*v:Nat):Rat)*cap (v:=v) ρ=6/ρ := by
  have a := Rat.natCast_pos.mpr R.v0
  rw [Rat.natCast_mul,Rat.natCast_ofNat]
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt a)
  unfold cap
  simp only [Rat.div_def]
  grind only


def others (x : Fin v) : List { y : Fin v // x≠y } :=
  ((List.finRange v).erase x).attachWith (fun y=>x≠y) (fun _ m h => List.Nodup.not_mem_erase
    (List.nodup_finRange v) (h ▸ m))

theorem others_val (x : Fin v) : (others x).map Subtype.val=(List.finRange v).erase x :=
  List.attachWith_map_subtype_val _

theorem others_nodup (x : Fin v) : (others x).Nodup := by
  have h : ((others x).map Subtype.val).Nodup := by
    rw [others_val]
    exact (List.nodup_finRange _).erase _
  exact (List.pairwise_map.mp h).imp (fun e ha=>e (congrArg Subtype.val ha))

theorem others_count (x : Fin v) : (others x).length=v-1 := by
  rw [others,List.length_attachWith,List.length_erase_of_mem (List.mem_finRange x),List.length_finRange]

def column (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) (Z : List (Fin v)) :=
  P3Read.columnQuery I nd y Z ink (fun i=>R.weight i y) (cap (v:=v) ρ) R.cap0
    (fun i _=>R.weight_box i y)

def row (i : Fin g) (x : Fin v) :=
  P3Read.rowQuery i x (others x) (others_nodup x) ink (R.weight i) (cap (v:=v) ρ) R.cap0
    (fun y _=>R.weight_box i y.val)

theorem positive_stock (i : Fin g) (y : Fin v) :
    0<((Paint).stock (guestSlotPort i y)).wanted ink := by
  have h := floor (T:=T) (t:=t) (scale:=scale) i y
  have u := G.joint_floor.1
  grind only

theorem column_mean (s : Fin g→Rat) (r0 : 0<G.broad)
    (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) (Z : List (Fin v)) (zs : Z.Nodup) (away : y∉Z) :
    expectation (probability G.reserve G.broad s) (coordinates v g)
      (scoreOf ((R.column I nd y Z).early Paint))=(I.map fun i=>R.beta i*(s i)^Z.length).sum :=
  P3Read.column_query_mean Paint G.reserve G.broad s r0 I nd y Z zs away ink R.beta _ R.cap0
    (fun _=>rfl) (fun _=>rfl) (fun i _=>positive_stock (T:=T) (t:=t) (scale:=scale) i y)
    (fun i _=>R.weight_box i y)

theorem row_mean (s : Fin g→Rat) (r0 : 0<G.broad)
    (home : Fin g→Fin v→Prop) (named : (Paint).bank.named home)
    (i : Fin g) (x : Fin v) (away : ¬home i x) :
    expectation (probability G.reserve G.broad s) (coordinates v g)
      (scoreOf ((R.row i x).early Paint))=G.reserve*((others x).map fun _=>R.beta i).sum :=
  P3Read.row_query_mean Paint G.reserve G.broad s r0 home named i x away (others x) (others_nodup x)
    ink (fun _=>R.beta i) _ R.cap0 (fun _=>rfl) (fun _=>rfl)
    (fun y _=>positive_stock (T:=T) (t:=t) (scale:=scale) i y.val) (fun y _=>R.weight_box i y.val)


def columns (I : List (Fin g)) (nd : I.Nodup) :=
  (List.finRange v).flatMap fun y=>(OneTwo (List.finRange v)).map (R.column I nd y)
def rows := (List.finRange g).flatMap fun i=>(List.finRange v).map (R.row i)

theorem column_in (I : List (Fin g)) (nd : I.Nodup) (y : Fin v)
    (Z : List (Fin v)) (zs : Z.Nodup) (small : Z.length≤2) :
    R.column I nd y Z∈R.columns I nd :=
  List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map.mpr
    ⟨Z,OneTwo.full (fun _ _=>List.mem_finRange _) zs small,rfl⟩⟩

theorem row_in (i : Fin g) (x : Fin v) : R.row i x∈R.rows :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩

theorem column_count (I : List (Fin g)) (nd : I.Nodup) :
    (R.columns I nd).length≤v*(1+v+v*v) := by
  have z := OneTwo.size (List.finRange v)
  rw [List.length_finRange] at z
  apply Nat.le_trans _ (Nat.mul_le_mul_left v z)
  simp [columns,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem row_count : R.rows.length=g*v := by
  simp [rows,List.length_flatMap,List.map_const',List.sum_replicate_nat]

variable (rails : PathColorRails v C j D t d M 5) (H : List (HubPlacement v g))
    (names : (T.bulkPaint t scale).bank.named (rosterHome H)) (degree : ∀ a,(rosterIncidence H a).length≤D)
    (tags : 3≤2^(C*(v.log2.log2+1)^j)) (fee : 6/G.jointFloor≤(M:Rat))

include rails names degree tags fee in
theorem column_ready (I : List (Fin g)) (nd : I.Nodup) (few : g≤2*v) :
    ∀ z∈R.columns I nd,z.FullBudgets Paint d := by
  intro z h
  obtain ⟨y,_,hz⟩ := List.mem_flatMap.mp h
  obtain ⟨Z,m,rfl⟩ := List.mem_map.mp hz
  exact P3Read.column_budgets rails Paint H names rfl degree I nd y Z ink (fun i=>R.weight i y) _ R.cap0
    (fun i _=>R.weight_box i y) few (by have := OneTwo.rank m;omega) (by omega) (by rw [R.cap_price];exact fee)

include rails names degree tags fee in
theorem row_ready : ∀ z∈R.rows,z.FullBudgets Paint d := by
  intro z h
  obtain ⟨i,_,hz⟩ := List.mem_flatMap.mp h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact P3Read.row_budgets rails Paint H names rfl degree i x (others x) (others_nodup x) ink
    (R.weight i) _ R.cap0 (fun y _=>R.weight_box i y.val) (by omega) (by rw [R.cap_price];exact fee)

end MarkMeter
end BHPT.PathCase.RawThin
