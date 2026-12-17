module
public import BHPT.PathCStaticActual

@[expose] public section

/-! The pre-C J₀ anchor list splits exactly into the eventual D arms
and original addresses paid by C. The loss charges only actual recorded
host visits. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)
variable (U : LaunchDeck L S j q g n t)

def dRow (i : Fin j) (a : CropAddress C) : Bool := a.1 == U.dOwner i

def originalDPins (i : Fin j) : List V :=
  ((realAddresses C).filter (dRow U i)).flatMap (endsList I)

def paidDPins (i : Fin j) : List V :=
  (S.before.filter (dRow U i)).flatMap (endsList I)

private theorem d_filter (i : Fin j) :
    (((DPair.addresses j q).map fun z =>
      (⟨U.dOwner z.1,U.dAddr z.1 z.2⟩ : CropAddress C)).filter (dRow U i)).Perm
      ((List.finRange q).map fun a=>(⟨U.dOwner i,U.dAddr i a⟩ : CropAddress C)) := by
  have nd : (((DPair.addresses j q).map fun z =>
      (⟨U.dOwner z.1,U.dAddr z.1 z.2⟩ : CropAddress C)).filter (dRow U i)).Nodup := by
    apply List.Pairwise.filter
    apply List.Pairwise.map _ _ DPair.addresses_nodup
    intro a c ne eq
    have same := U.dOwnerInj (congrArg Sigma.fst eq)
    obtain ⟨x,y⟩ := a
    obtain ⟨z,w⟩ := c
    change x=z at same
    subst z
    have ee : U.dAddr x y=U.dAddr x w := by injection eq
    exact ne (congrArg (Prod.mk x) (U.dInj x ee))
  have nm : ((List.finRange q).map fun a=>(⟨U.dOwner i,U.dAddr i a⟩ : CropAddress C)).Nodup := by
    apply List.Pairwise.map _ _ (List.nodup_finRange _)
    intro a c ne eq
    have e : U.dAddr i a=U.dAddr i c := by injection eq
    exact ne (U.dInj _ e)
  apply (List.perm_ext_iff_of_nodup nd nm).mpr
  intro a
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    have e : U.dOwner x=U.dOwner i := beq_iff_eq.mp (List.mem_filter.mp h).2
    have same : x=i := U.dOwnerInj e
    subst x
    exact List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩
  · intro h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(i,a),DPair.mem_addresses _,rfl⟩,beq_self_eq_true _⟩

theorem d_pin_partition (i : Fin j) :
    (originalDPins U i).Perm (U.short.oldAnchors i ++ paidDPins U i) := by
  have longDead : ((List.finRange n).map U.fAddr).filter (dRow U i)=[] := by
    rw [List.filter_map]
    have all (a : Fin n) : dRow U i (U.fAddr a)=false := by
      unfold dRow
      rw [U.fGuestEq]
      exact Bool.eq_false_iff.mpr (fun e => U.dF i (U.fGuest a) (beq_iff_eq.mp e).symm)
    simp [Function.comp_def,all]
  have sevenDead : ((List.finRange t).map U.eAddr).filter (dRow U i)=[] := by
    rw [List.filter_map]
    have all (a : Fin t) : dRow U i (U.eAddr a)=false :=
      Bool.eq_false_iff.mpr (fun e => U.dE i a (beq_iff_eq.mp e).symm)
    simp [Function.comp_def,all]
  have h := (U.cover.filter (dRow U i)).flatMap_right (endsList I)
  simp only [List.filter_append,sevenDead,longDead,List.append_nil,List.flatMap_append] at h
  have short := (d_filter U i).flatMap_right (endsList I)
  rw [List.flatMap_map] at short
  change List.Perm _ (U.short.oldAnchors i) at short
  exact h.symm.trans ((List.Perm.append_left (paidDPins U i) short).trans List.perm_append_comm)

theorem paidDPins_occupied (i : Fin j) (x : V) (hit : x∈paidDPins U i) :
    S.occupied (U.dOwner i) x := by
  obtain ⟨a,ha,xs⟩ := List.mem_flatMap.mp hit
  obtain ⟨job,hjob,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp (S.jobs.symm.subset hjob)
  have g := (S.labels.row P.job (S.listed hP)).trans (beq_iff_eq.mp (List.mem_filter.mp ha).2)
  have l := S.labels.left P.job (S.listed hP)
  have r := S.labels.right P.job (S.listed hP)
  refine ⟨P,hP,g,?_⟩
  simp only [endsList,List.mem_cons,List.not_mem_nil,or_false] at xs
  rcases xs with e|e
  · exact ⟨0,(P.fixed _ l.1).trans (l.2.trans e.symm)⟩
  · exact ⟨Fin.last P.job.length,(P.fixed _ r.1).trans (r.2.trans e.symm)⟩

theorem paidDPins_column {r : Nat} (caps : SweepCaps S L r) (x : V) (away : x≠L.special) :
    edits (List.finRange j) (fun i=>decide (x∈originalDPins U i))
      (fun i=>decide (x∈U.short.oldAnchors i))≤2*r := by
  classical
  let A := (List.finRange j).filter (fun i=>decide (x∈originalDPins U i) !=
    decide (x∈U.short.oldAnchors i))
  let M := (List.finRange m).filter (fun i=>decide (S.occupied i x))
  have change_loss {i : Fin j} (dx : decide (x∈originalDPins U i) ≠
      decide (x∈U.short.oldAnchors i)) : x∈paidDPins U i := by
    have h := (d_pin_partition U i).mem_iff (a:=x)
    by_cases e : x∈U.short.oldAnchors i
    · have old := h.mpr (List.mem_append_left _ e)
      exact False.elim (dx (by simp [e,old]))
    · by_cases old : x∈originalDPins U i
      · exact (List.mem_append.mp (h.mp old)).resolve_left e
      · exact False.elim (dx (by simp [e,old]))
  have nd : (A.map U.dOwner).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq=>ne (U.dOwnerInj eq)) ((List.nodup_finRange j).filter _)
  have sub : A.map U.dOwner ⊆ M := by
    intro _ h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have diff : decide (x∈originalDPins U i) ≠ decide (x∈U.short.oldAnchors i) := by
      simpa using (List.mem_filter.mp hi).2
    exact List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true (paidDPins_occupied U i x (change_loss diff))⟩
  have a : A.length≤M.length := by
    simpa only [List.length_map] using (List.Nodup.length_le_of_subset nd sub)
  have h := S.column_edits (L:=L) (fun _ _=>true) x away
  have eq : edits (List.finRange m) (fun _=>true) (fun i=>S.afterFree L (fun _ _=>true) i x)=M.length := by
    unfold edits M
    rw [List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    by_cases e : S.occupied i x <;> simp [Sweep.afterFree,S.mem_bannedSites,e,away]
  rw [eq] at h
  rw [edits,List.countP_eq_length_filter]
  exact Nat.le_trans a (Nat.le_trans h (caps.host x away))


theorem paidDPins_length (i : Fin j) :
    (paidDPins U i).length =
      2*(S.bills.filter (fun p=>p.job.guest==U.dOwner i)).length := by
  have count : (S.before.filter (dRow U i)).length =
      (S.bills.filter (fun p=>p.job.guest==U.dOwner i)).length := by
    have h := (S.jobs.map S.labels.owner).filter (dRow U i)
    have raw : (S.before.filter (dRow U i)).length =
        (S.bills.filter (fun p=>dRow U i (S.labels.owner p.job))).length := by
      simpa only [Sweep.before,List.filter_map,List.map_map,List.length_map,Function.comp_def]
        using h.length_eq.symm
    rw [raw]
    apply congrArg List.length
    apply List.filter_congr
    intro p hp
    unfold dRow
    rw [S.labels.row _ (S.listed hp)]
  unfold paidDPins
  rw [List.length_flatMap]
  simp only [endsList,List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd]
  rw [DegreeLedger.sum_map_const,count]

theorem RawDTests.pay_original_pins {F d ξ g' e : Rat} {r : Nat}
    (base : RawDTests (oddPalette L.special) L.special I.residual
      (fun i=>U.raw (U.dOwner i)) (originalDPins U) q F d ξ g')
    (caps : SweepCaps S L r)
    (graphFee : ξ≤e) (rowFee : ((11+6*r:Nat):Rat)+ξ≤e)
    (guestFee : ((8*(2*r):Nat):Rat)+ξ≤e) (nearFee : ((2*(1+r):Nat):Rat)+ξ≤e)
    (pinFee : ((2*r+2*(2*r):Nat):Rat)+ξ≤e) :
    Static (oddPalette L.special) L.special I.residual U.short.before U.short.oldAnchors q F d e g' :=
  base.pay_actual U caps (paidDPins_column U caps)
    (fun i=>⟨paidDPins U i,by rw [paidDPins_length]; exact Nat.mul_le_mul_left 2 (caps.guest _) ,
      d_pin_partition U i⟩)
    graphFee rowFee guestFee nearFee pinFee

end BHPT.PathCase.StageG.CPanel
