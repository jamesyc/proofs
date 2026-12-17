module
public import BHPT.PhysicalSharedDraw
public import BHPT.PhysicalSharedScaffold
public import BHPT.PhysicalOriginalRoster

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments
variable {g n K w l c v : Nat} {F : Family g}

def prepCoeff (w K : Nat) := scaffoldMultiplier (pairedMultiplier w K)

def prepMask (w K v : Nat) :=
  let D := 2*hubQuota w K v
  let P := skeletonPerGuest v w K
  (D+32*P+1)*(D+P)

def prepRadius (Z : PocketMerge) := 4*(Z.steps*(Z.reach+1))+2

def prepLevel (w K v : Nat) := prepCoeff w K*(mergeLogDepth v)^10

def frameCutoff (w K c : Nat) (π : Rat) :=
  max (2*(648*c))
    (max (anchorCutoff w K)
    (max (pairedMergeCutoff w K π)
    (max (sourceAdmissionCutoff (pairedMultiplier w K) 5 (primaryAdmission c))
    (max (skeletonMassCutoff (prepCoeff w K) 10 2)
      (max (skeletonWeightOrder 1 2) (2^(K*w)))))))

local notation "Q" => (2*hubQuota w K v)

structure SourceFrame (S : Stage F K w l v) (X : S.uncut.Scaffold v)
    (Z : PocketMerge) (π : Rat) : Prop where
  sc : AnchorScale w K v
  radius : X.bound.radius=prepRadius Z+prepRadius Z
  degree : X.bound.fixedDegree=Q
  perGuest : X.bound.perGuest=skeletonPerGuest v w K
  cap : X.bound.cap=32*skeletonPerGuest v w K
  guard : GuardScale v w K Q (prepMask w K v) (admissionLimit Q) X.columnCap X.bound.radius
    (prepLevel w K v)
  poly : let z := prepLevel w K v
    X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧ X.bound.cap+1≤2^z ∧ X.bound.radius≤z
  thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤prepMask w K v
  low : ∀ h∈X.hub,v≤Q*h.pins
  hosts : ∀ y,hostPinLoad X.hub y≤v
  helmet : ∀ y,X.oldPaid (S.uncut.tariff [.both]) [y]≤2329*v
  history : ∃ L : SkeletalHistory v g 1,
    L.map Prod.fst=S.nonhubDegreeBills ∧
    X.skel=(L.map (fun p=>addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
    ∀ y,(labelMultiplicity (L.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1
  loss : Z.loss≤π
  dyad : ((48*(Q+1)*Q:Nat):Rat)≤π*((2^Z.steps:Nat):Rat)
  bit : ((Q:Nat):Rat)≤π/4*((2^Z.steps:Nat):Rat)
  price : ((Q:Nat):Rat)/((2^Z.steps:Nat):Rat)≤π

theorem source_frame {π : Rat} (p : 0<π) (s : NormalStock n F)
    (c0 : 0<c) (wC : 1944*c≤w) (l0 : 1≤l) (capacity : minAtomSize w l≤K)
    (stock : hostBudget n≤162*c*leafStock F)
    (v0 : 0<hostOrder n) (cut : frameCutoff w K c π≤hostOrder n) :
    ∃ (S : Stage F K w l (hostOrder n)) (X : S.uncut.Scaffold (hostOrder n)) (Z : PocketMerge),
      S.SourceFrame X Z π ∧
      ∃ B : RosterJointBook X.hub n (admissionLimit (2*hubQuota w K (hostOrder n)))
        (primaryMin c) (primaryMax c) (rosterLoadProfile X.hub n v0), B.RegularSources := by
  have w0 : 0<w := by omega
  have size (i) : (F i).order≤hostOrder n := Nat.le_trans (s.order i) (by unfold hostOrder;omega)
  simp only [frameCutoff,Nat.max_le] at cut
  obtain ⟨large,stage,merge,src,base,one,two⟩ := cut
  have nb : 2*(648*c)≤hostBudget n := Nat.le_trans large
    (by unfold hostBudget;simpa using Nat.mul_le_mul_right (hostOrder n) s.positive)
  obtain ⟨S⟩ := exists_stage F K w l _ w0 l0 capacity stage size
  obtain ⟨Z,t,d,poly,loss,dyad,bit,money⟩ := paired_pocket w K _ p merge
  have sc := scale_at_cutoff w K _ w0 stage
  obtain ⟨H,run,host,guests,low,B,reg⟩ := S.original_roster s s.positive v0 c0 wC stock nb sc
    (pairedMultiplier w K) poly src
  have hosts (y) : hostPinLoad H y≤hostOrder n := Nat.le_trans (host y) (by unfold hostOrder;omega)
  have guest (i) : guestPinLoad H i≤hostOrder n := Nat.le_trans (guests i) (by unfold hostOrder;omega)
  have modest := modest_short (S.uncut_costed l0) S.uncut_sound.no_hub size [.both] (by decide)
  have q0 : 0<pairedMultiplier w K := Nat.zero_lt_succ _
  have b0 := (primary_floor_ranges c0).2.2.2.2.1
  obtain ⟨X,L,names,r,D,per,cap,bill,chron,paid,helmet,thin,guard,powers⟩ :=
    S.primary_scaffold _ modest run B (Rat.le_of_lt b0) s.upper _ _ _ q0 w0
      poly t d (Nat.le_refl _) low hosts guest base (Nat.max_le.mpr ⟨one,two⟩) sc
  subst H
  exact ⟨S,X,Z,⟨sc,r,D,per,cap,guard,powers,thin,low,hosts,helmet,
    ⟨L,bill,chron,paid⟩,loss,dyad,bit,money⟩,B,reg⟩

end BHPT.AtomPrep.Decomp.Stage
