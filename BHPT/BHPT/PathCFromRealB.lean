module
public import BHPT.PathCBToOdd

@[expose] public section

/-! Full C–G procedure from the actual B-state test inventory:
Hall allocation, odd paths, one common pairing, actual matched
seven paths, and only then the D/E/F/G packing. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {c d k b m : Nat} {U : Orders c d k}
variable {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

structure StageBLaunch (U : Orders c d k) (I : Exterior C b) (o : V)
    (raw : Fin m→V→Bool) (dOwner : Fin (U.middle b)→Fin m) (fOwner : Fin (U.long b)→Fin m) where
  hall : OddHallInput I o raw
  crop : OddCropInput hall ((List.finRange (U.middle b)).map dOwner)
  guests : m≤2*hostOrder b
  large : U.threshold≤b
  bn : 1≤b
  dInj : ∀ {i a},dOwner i=dOwner a→i=a
  fInj : ∀ {i a},fOwner i=fOwner a→i=a
  apart : ∀ i a,dOwner i≠fOwner a
  dLengths : ∀ i a,lengthAt (⟨dOwner i,a⟩ : CropAddress C)=11
  fLengths : ∀ i a,lengthAt (⟨fOwner i,a⟩ : CropAddress C)=11
  cover : ∀ a : CropAddress C,lengthAt a=7 ∨
    (lengthAt a=11 ∧ ((∃ i,dOwner i=a.1) ∨ (∃ i,fOwner i=a.1)))
  dSize : ∀ i,(C (dOwner i)).count=U.pending b+1
  fSize : ∀ i,(C (fOwner i)).count=U.long b
  f2 : 2≤U.long b

variable {raw : Fin m→Fin (hostOrder b)→Bool} {o : Fin (hostOrder b)}
  {dOwner : Fin (U.middle b)→Fin m} {fOwner : Fin (U.long b)→Fin m}
  {z : Rat}

theorem StageBLaunch.after_odd (A : StageBLaunch U I o raw dOwner fOwner)
    (H : OddHistory I o ((List.finRange (U.middle b)).map dOwner)) :
    BeforeLaunch U H.sweep o raw dOwner fOwner := by
  have nd : ((List.finRange (U.middle b)).map dOwner).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq=>ne (A.dInj eq)) (List.nodup_finRange _)
  have cnt := nd.length_le_of_subset (show (List.finRange (U.middle b)).map dOwner ⊆ List.finRange m
    from fun i _=>List.mem_finRange i)
  refine ⟨A.hall.budget,A.guests,by simpa only [List.length_map,List.length_finRange] using cnt,
    A.large,A.bn,A.crop.closed,H.special,H.odd,H.one,H.cap,
    ?_,H.total,@A.dInj,@A.fInj,A.apart,A.dLengths,A.fLengths,A.cover,A.dSize,
    (fun i=>H.exactJ0 _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)),A.fSize,A.f2⟩
  intro a
  rcases A.cover a with h|⟨h,_⟩ <;> omega

theorem paid_from_real_B (A : StageBLaunch U I o raw dOwner fOwner)
    (K Q : Nat) (Klo : 41≤K)
    (pairCap : ∀ x y,x≠o→y≠o→y≠x→
      ((realAddresses C).map (endsAt I)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤Q)
    (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat)≤1/2)
    (variance : let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2)
    (J2 : List (Fin m)) (nd : J2.Nodup) {k₀ : Nat}
    (stock : ∀ x y,x≠y→x≠o→y≠o→
      5*oddRadius (hostOrder b)+1≤(J2.filter (fun a=>raw a x && raw a y)).length)
    (supply : ∀ i∈J2,k₀+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<k₀)
    (room : ∀ a∈J2,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      64*oddRadius (hostOrder b)<(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length)
    {dRate ξ F : Rat} (ξ0 : 0≤ξ) (density : 0≤dRate ∧ dRate≤1)
    (dRows : ∀ i,Marginal (oddPalette o) o I.residual dRate ξ (raw (dOwner i)) F)
    (dSupply : ((U.pending b):Rat)+radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) ξ z≤F*F*(b:Rat))
    (price : ∀ (H : OddHistory I o ((List.finRange (U.middle b)).map dOwner))
      (D : OddLaunchDraw H.sweep o raw dOwner fOwner z) (P : PaidLaunch H.sweep D.layout)
      (R : SweepRoutes P.done D.layout dOwner fOwner (U.pending b) raw),
      Nonempty (CommonLaunchUse U I o raw dOwner fOwner z R.launch rfl)) :
    Nonempty (PaidCrops I) := by
  obtain ⟨H⟩ := route_real_odd A.hall A.crop
  exact paid_from_B_odd_receipt (A.after_odd H) K Q Klo pairCap z0 jump variance A.crop.fallback J2 nd
    stock supply wide room ξ0 density dRows dSupply (price H)

theorem pack_from_real_B (A : StageBLaunch U I o raw dOwner fOwner)
    (K Q : Nat) (Klo : 41≤K)
    (pairCap : ∀ x y,x≠o→y≠o→y≠x→
      ((realAddresses C).map (endsAt I)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤Q)
    (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat)≤1/2)
    (variance : let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2)
    (J2 : List (Fin m)) (nd : J2.Nodup) {k₀ : Nat}
    (stock : ∀ x y,x≠y→x≠o→y≠o→
      5*oddRadius (hostOrder b)+1≤(J2.filter (fun a=>raw a x && raw a y)).length)
    (supply : ∀ i∈J2,k₀+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<k₀)
    (room : ∀ a∈J2,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      64*oddRadius (hostOrder b)<(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length)
    {dRate ξ F : Rat} (ξ0 : 0≤ξ) (density : 0≤dRate ∧ dRate≤1)
    (dRows : ∀ i,Marginal (oddPalette o) o I.residual dRate ξ (raw (dOwner i)) F)
    (dSupply : ((U.pending b):Rat)+radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) ξ z≤F*F*(b:Rat))
    (price : ∀ (H : OddHistory I o ((List.finRange (U.middle b)).map dOwner))
      (D : OddLaunchDraw H.sweep o raw dOwner fOwner z) (P : PaidLaunch H.sweep D.layout)
      (R : SweepRoutes P.done D.layout dOwner fOwner (U.pending b) raw),
      Nonempty (CommonLaunchUse U I o raw dOwner fOwner z R.launch rfl)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_real_B A K Q Klo pairCap z0 jump variance J2 nd stock supply wide room ξ0 density dRows dSupply price
  exact paid.finish

end BHPT.PathCase.StageG.CPanel
