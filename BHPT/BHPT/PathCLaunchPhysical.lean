module
public import BHPT.PathCLaunchPaidCaps

@[expose] public section

/-! Run the matched-seven payment on the one already selected paired
layout. The receipt preserves the chronological crop list and both
actual bill books; its stock is the input of the D/E/F/G decoder. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {b m j g q : Nat}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
variable {dOwner : Fin j→Fin m} {fOwner : Fin g→Fin m}
  {raw : Fin m→Fin (hostOrder b)→Bool} {o : Fin (hostOrder b)} {z : Rat}
local notation "V" => Fin (hostOrder b)

structure PaidLaunch (S : Sweep I) (L : SideLayout b) where
  done : Sweep I
  live : Live L done.remainder
  extra : List (CropAddress C)
  before : done.before=S.before++extra
  onlySeven : ∀ a∈extra,lengthAt a=7
  paid : List (Work.Bill (G:=S.remainder) (g:=m))
  bills : done.bills=S.bills++paid.map (Work.Bill.lift S.remainder_sub)
  caps : SweepCaps done L (2*oddRadius (hostOrder b))

theorem pay_after_common_draw (D : OddLaunchDraw S o raw dOwner fOwner z)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (I.image i x)=false)
    (special : ∀ a,startAt I a=o∨stopAt I a=o→a∈S.before)
    (odd : ∀ e∈I.residual.edges,e.low=o∨e.high=o→e∈S.edges)
    (d : CropAddress C) (J2 : List (Fin m)) (nd : J2.Nodup)
    (old : ∀ i,column (S.before.map Sigma.fst) i≤1)
    (cap : ∀ x≠o,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b))
    (origLen : ∀ a : CropAddress C, lengthAt a≤11)
    (oldTotal : S.before.length≤hostOrder b)
    (stock : ∀ x y,x≠y→x≠o→y≠o→
      5*oddRadius (hostOrder b)+1≤(J2.filter (fun a=>raw a x && raw a y)).length)
    (supply : ∀ i∈J2,q+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<q)
    (room : ∀ a∈J2,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      64*oddRadius (hostOrder b)<(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length) :
    Nonempty (PaidLaunch S D.layout) := by
  let L := D.layout
  have paid := S.pay_matched_from_B (L:=L) raw closed special odd d J2 nd (fun i _=>old i)
    cap stock supply wide room
  obtain ⟨T,live,K,before,_,quota,P,_,bills,sites⟩ := paid
  let X := (List.finRange (S.diagonals L).length).map (fun i=>(K.menus i).addr)
  have len : ∀ a∈X,lengthAt a=7 := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact K.length i
  have nq (i : Fin m) : X.countP (fun a=>a.1==i)≤oddRadius (hostOrder b) := by
    rw [List.countP_map]
    exact quota i
  have total : S.before.length+X.length≤2*hostOrder b := by
    have u : X.length≤b := by simpa only [X,List.length_map,List.length_finRange] using S.diag_card L
    have v : b≤hostOrder b := by unfold hostOrder; omega
    omega
  exact ⟨⟨T,live,X,before,len,P,bills,
    caps_of_real_payment before P bills len cap sites origLen old nq total⟩⟩

end BHPT.PathCase.StageG.CPanel
