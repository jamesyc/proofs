module
public import BHPT.PathProgramMarkWatches
public import BHPT.PathProgramMarkPost

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp PathCase PinColor RawThin
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v 5) (M : B.Changes)
    {limit : Fin g→Nat} {u t ρ δ e η : Rat}
local notation "V" => (v:Rat)

structure MarkLedger (w : Nat) (limit : Fin g→Nat) (u t ρ : Rat) : Prop where
  live : B.Current M
  loose : ∀ a,(B.cell a).Loose (M a)
  cost : D.Costed w v limit
  within : ∀ i,(F i).order≤v
  pos : 0<v
  guests : g≤2*v
  floor0 : 0<ρ
  floor : ∀ i y,ρ≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)
  u0 : 0≤u
  role : roleError K B.amp B.floor B.δ B.error B.ε B.μ≤u
  row : ∀ i, ((rowSites (v:=v) i).map fun z=>B.markedOmitted M z.1 z.2).sum≤V*V*(9*t)
  col : ∀ I : List (Fin g),I.Nodup → ∀ y : Fin v,
    ((colSites I y).map fun z=>B.markedOmitted M z.1 z.2).sum≤V*V*(9*t)


theorem mark_ledger (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (pos : 0<v) (small : g≤2*v) (floor0 : 0<ρ)
    (floor : ∀ i y,ρ≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (u0 : 0≤u) (role : roleError K B.amp B.floor B.δ B.error B.ε B.μ≤u)
    (early : B.Earlier) (dom : D.Recrop U) (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    {cap : Nat} (capture : U.SmallCapture B.radius cap B.label)
    (thin : B.Sparse) (short : ∀ a,(B.prior a).length≤2)
    (width : ((3*B.radius:Nat):Rat)≤V*t)
    (debt : (cap:Rat)≤V*V*t)
    (geom : (((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat)≤V*t) :
    B.MarkLedger M w limit u t ρ :=
  ⟨live,loose,cost,within,pos,small,floor0,floor,u0,role,
    B.row_meter_lost M cost within thin short width,
    B.col_meter_lost M early cost within dom A palette roster capture thin debt geom⟩

def meterGap (u t ρ δ e η : Rat) := η+markError u (9*t) ρ (3*δ+e*(6/ρ))

variable {J : Parity.Groups g} {ω : RawAddress v g→Bool}
    {tests : List (BulkWatch B.job)} {keep : NativePort v g→Bool}
    (H : B.MarkLedger M w limit u t ρ) (Q : B.Built M keep tests η)
    (heard : J.markWatches ω (B.tagged M)⊆tests)

include H heard in
theorem measured_mark_row (i : Fin g) (x : Fin v) (target : Rat)
    (posted : Box (((List.finRange v).map fun y=>indicator (AdjBit (rawGraph ω) x y)*
      B.spurSlotPrice i y*(B.markedNominal M i/V/V)).sum-target) (3*δ+e*(6/ρ))) :
    Box ((rowMarkedCount Q.paid (B.tagged M) (rawGraph ω) i x:Rat)-V*target)
      (V*meterGap u t ρ δ e η) := by
  have h := B.marked_meter_quoted M H.live H.loose H.cost H.within H.pos H.floor0
    H.floor H.u0 H.role (rowSites i) (rowSites_nd i)
    (by rw [rowSites,List.length_map,List.length_finRange]; omega) (H.row i)
    (fun _ y=>AdjBit (rawGraph ω) x y) target (3*δ+e*(6/ρ))
    (by simpa only [rowSites,List.map_map,Function.comp_def] using posted)
  have r := Q.watch _ (heard (J.watch_row_in ω (B.tagged M) i x))
  rw [pathRow_paid] at r
  change Box (B.watchMean M (pathRowWatch (rawGraph ω) (B.tagged M) i x)-V*target) _ at h
  have b := r.add h
  rw [meterGap,Rat.mul_add,Rat.mul_comm V η]
  rw [show (rowMarkedCount Q.paid (B.tagged M) (rawGraph ω) i x:Rat)-V*target =
      ((rowMarkedCount Q.paid (B.tagged M) (rawGraph ω) i x:Rat) -
        B.watchMean M (pathRowWatch (rawGraph ω) (B.tagged M) i x))+
      (B.watchMean M (pathRowWatch (rawGraph ω) (B.tagged M) i x)-V*target) by grind only]
  exact b

include H heard in
theorem measured_mark_column (I : List (Fin g)) (asked : J.Asked I) (y : Fin v)
    (Z : List (Fin v)) (nd : Z.Nodup) (rank : Z.length≤2) (target : Rat)
    (posted : Box ((I.map fun i=>indicator (Z.all (rawAllowed ω i))*
      B.spurSlotPrice i y*(B.markedNominal M i/V/V)).sum-target) (3*δ+e*(6/ρ))) :
    Box ((colMarkedCount Q.paid (B.tagged M) ω I y Z:Rat)-V*target)
      (V*meterGap u t ρ δ e η) := by
  have d := Parity.Groups.asked_unique asked
  have len := d.length_le_of_subset (l₂:=List.finRange g) (fun _ _=>List.mem_finRange _)
  rw [List.length_finRange] at len
  have h := B.marked_meter_quoted M H.live H.loose H.cost H.within H.pos H.floor0
    H.floor H.u0 H.role (colSites I y) (colSites_nd I y d)
    (by rw [colSites,List.length_map]; exact Nat.le_trans len H.guests) (H.col I d y)
    (fun i _=>Z.all (rawAllowed ω i)) target (3*δ+e*(6/ρ))
    (by simpa only [colSites,List.map_map,Function.comp_def] using posted)
  have r := Q.watch _ (heard (J.watch_col_in ω (B.tagged M) asked y Z nd rank))
  rw [pathCol_paid] at r
  change Box (B.watchMean M (pathColWatch ω (B.tagged M) I d y Z)-V*target) _ at h
  have b := r.add h
  rw [meterGap,Rat.mul_add,Rat.mul_comm V η]
  rw [show (colMarkedCount Q.paid (B.tagged M) ω I y Z:Rat)-V*target =
      ((colMarkedCount Q.paid (B.tagged M) ω I y Z:Rat) -
        B.watchMean M (pathColWatch ω (B.tagged M) I d y Z))+
      (B.watchMean M (pathColWatch ω (B.tagged M) I d y Z)-V*target) by grind only]
  exact b
end BHPT.AtomPrep.PinMerge.BulkBoard
