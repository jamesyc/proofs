module
public import BHPT.PathCOddTotal

@[expose] public section

/-! Produce the early physical C trace directly from the real B
residual and its Hall tests. The distinguished label is fixed
before (and is independent of) the later paired labelling. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge Relabel
variable {b m : Nat}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B}
local notation "V" => Fin (hostOrder b)

def oddReference (o : V) : SideLayout b :=
  layoutOfDraw o (oddPalette o) (oddPalette_len o) (oddPalette_nd o)
    (fun h=>((oddPalette_mem o o).mp h) rfl) (fun x h=>(oddPalette_mem o x).mpr h)

structure OddHistory (I : Exterior C b) (o : V) (J0 : List (Fin m)) where
  sweep : Sweep I
  odd : ∀ e∈I.residual.edges,e.low=o∨e.high=o→e∈sweep.edges
  special : ∀ a,startAt I a=o∨stopAt I a=o→a∈sweep.before
  one : ∀ i,column (sweep.before.map Sigma.fst) i≤1
  exactJ0 : ∀ i∈J0,column (sweep.before.map Sigma.fst) i=1
  cap : ∀ x≠o,column (visits (Work.entries sweep.bills)) x≤2*oddRadius (hostOrder b)
  total : sweep.before.length≤hostOrder b

structure OddHallInput (I : Exterior C b) (o : V) (raw : Fin m→V→Bool) where
  budget : BudgetB I
  room : (OddActual.anchored I o).length≤I.residual.degree o
  Z : List (Fin m)
  zd : Z.Nodup
  free : ∀ i∈Z,raw i o=true
  K : Nat
  extra : Nat
  p : Rat
  ε : Rat
  ε0 : 0<ε
  pOK : 0≤p ∧ p≤1
  card : Z.length≤hostOrder b
  many : hostOrder b+1≤(hostOrder b)^K
  large : rawCutoff K ε 2≤hostOrder b
  massLower : (oddPassingQuota I o:Rat)*(hostOrder b:Rat)⁻¹+ε≤p*(Z.length:Rat)*(hostOrder b:Rat)⁻¹
  massUpper : p*(Z.length:Rat)*(hostOrder b:Rat)⁻¹+ε≤
    ((oddPassingQuota I o+extra:Nat):Rat)*(hostOrder b:Rat)⁻¹
  lo : Nat
  q : Nat
  reverse : ∀ x,((lo+extra:Nat):Rat)*(hostOrder b:Rat)⁻¹+ε≤
    p*((Z.countP fun i => raw i x):Rat)*(hostOrder b:Rat)⁻¹
  w : Fin m→Rat
  δ : Rat
  γ : Rat
  pN : Rat
  δ0 : 0<δ
  γ0 : 0<γ
  γ1 : 9*γ≤1
  p0 : 0<pN
  weight : ∀ i,δ≤w i
  degreeB : ∀ i,i∈OddActual.anchored I o ∨ i∈Z →
    let D := (PathMenu.eligible (k:=0) I.residual (fun _=>raw i) 0 [o]).length
    q≤D ∧ ((1-2*γ)*pN)*w i≤(D:Rat)
  pairsB : ∀ i j,i≠j→
    (((PathMenu.eligible (k:=0) I.residual (fun _ x=>raw i x && raw j x) 0 [o]).length):Rat)≤
      ((1+2*γ)*pN)*w i*w j
  reserve : 2*(hostOrder b:Rat)≤(γ*pN)*δ*(δ*((q+1:Nat):Rat))
  cut : ((I.residual.degree o-2*lo:Nat):Rat)≤(1-9*γ)*pN

structure OddCropInput {I : Exterior C b} {o : V} {raw : Fin m→V→Bool}
    (H : OddHallInput I o raw) (J0 : List (Fin m)) where
  nd : J0.Nodup
  roster : List (Fin m)
  host : roster.length≤hostOrder b
  subA : OddActual.anchored I o ⊆ roster
  subZ : H.Z ⊆ roster
  sub0 : J0 ⊆ roster
  k : Nat
  stock : ∀ i∈roster,k≤(C i).count
  closed : ∀ i x,¬(C i).cutInterior x→raw i (I.image i x)=false
  fallback : CropAddress C
  wide : 1+2*(12*oddRadius (hostOrder b))<k
  pair : ∀ x,(OddActual.allEnds I).countP (fun e=>decide
    ((e.1=o ∧ e.2=x) ∨ (e.2=o ∧ e.1=x)))+1≤oddRadius (hostOrder b)
  den : Nat
  den0 : 0<den
  large : (400*den)^2≤hostOrder b
  road : ∀ a : Fin m,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
    hostOrder b≤den*(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length

theorem route_real_odd {I : Exterior C b} {o : V} {raw : Fin m→V→Bool}
    (H : OddHallInput I o raw) {J0 : List (Fin m)} (R : OddCropInput H J0) :
    Nonempty (OddHistory I o J0) := by
  obtain ⟨J,same,pass,_,⟨P⟩⟩ := StageG.odd_payment_from_B o raw R.closed H.budget H.room
    H.Z H.zd H.free H.K H.extra H.p H.ε H.ε0 H.pOK H.card H.many H.large
    H.massLower H.massUpper H.lo H.q H.reverse H.w H.δ H.γ H.pN H.δ0 H.γ0 H.γ1 H.p0
    H.weight H.degreeB H.pairsB H.reserve H.cut
  let L := oddReference o
  have same' : J.anchored=OddActual.anchored I L.special := same
  have subA : J.anchored⊆R.roster := fun i h => R.subA (same ▸ h)
  have subP : J.passing⊆R.roster := fun i h=>R.subZ (pass h)
  have passFree (i : Fin J.passing.length) : raw (J.passing.get i) L.special=true :=
    H.free _ (pass (List.get_mem _ i))
  have cap (x : V) : column (List.ofFn (fun i => OddCatalogue.opposite J (L:=L) (A:=I) i
      (fun t=>same' ▸ List.get_mem J.anchored t))) x+1≤oddRadius (hostOrder b) :=
    Nat.le_trans (Nat.add_le_add_right (OddCatalogue.opposite_measure J same' x) 1) (R.pair x)
  obtain ⟨S,odd,special,one,j0,cap,total⟩ := OddCatalogue.realize_from_crops_total (L:=L) J P same'
    J0 R.nd R.roster R.host subA subP R.sub0 R.stock passFree R.closed R.fallback R.wide
    cap R.den R.den0 R.large R.road
  exact ⟨⟨S,odd,special,one,j0,cap,total⟩⟩

end BHPT.PathCase.StageG.CPanel
