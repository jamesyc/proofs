module
public import BHPT.PathCPanelStock

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair DLaw ConditionalBanks


def required (free : Fin j→V→Bool) :=
  full :: (List.finRange j).map free

variable {D}

theorem sites_read {ε F d : Rat} (R : Rows D F d ε)
    (i : Fin j) (s : Bool) (Y : List V) (nd : Y.Nodup)
    (len : Y.length≤8) (ok : ∀ y∈Y,y≠L.special) (a : Role) :
    Near (Arm.rowHits D i (Arm.sites L G s Y) a)
      (incoming F a*Arm.baseSize b d Y.length) ε := by
  cases s
  · have e := R.row i Y [] nd (by simp) len ok (by simp) a
    have eq : gates L G Y [] = Arm.sites L G false Y := by
      funext x; simp [gates,Arm.sites]
    simpa only [eq,List.length_nil,Nat.add_zero] using e
  · have e := R.row i [] Y (by simp) nd (by simpa using len) (by simp) ok a
    have eq : gates L G [] Y = Arm.sites L G true Y := by
      funext x; simp [gates,Arm.sites]
    simpa only [eq,List.length_nil,Nat.zero_add] using e

theorem neighbor_gate (L : SideLayout b) (G : Graph (hostOrder b)) (s : Bool) (x : V) :
    Arm.nearSite L G s x = Arm.sites L G s [x] := by
  funext i
  simp only [Arm.nearSite,Arm.sites,List.all_cons,List.all_nil,Bool.and_true]
  exact (congrFun (flip G x) _).symm

/-- The original J₀ rows are untouched in §3. Without imposing any
conditions on their index choices or redispatch, transfer all eight
preselection census families at once from §2 unlabelled tests. -/
theorem preselection {A : List V} {H : Graph (hostOrder b)} {S : List (V→Bool)}
    {F d ξ g z : Rat} {r : Nat}
    (h : Live L G) (P : Panel A L H G S d ξ z r)
    (z0 : 0≤z) (ca : required D.before ⊆ S)
    (T : Static A L.special H D.before D.oldAnchors q F d ξ g) :
    Arm.Measured D F d (radius r 0 ξ z) g := by
  have R := grid (D:=D) (s:=0) P
    (fixed (ca (List.mem_cons_self ..)) T.graph)
    (fun i => fixed (ca (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))
      (T.guest i))
  have small : (r:Rat)+ξ ≤ radius r 0 ξ z := by
    have e : (r:Rat) ≤ ((0+0+8*r:Nat):Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have w := P.width
    unfold radius
    grind only
  have low : ξ ≤ radius r 0 ξ z := by have hr := Rat.natCast_nonneg (a:=r); grind only
  constructor
  · intro i x s
    exact T.pin_active i _ ((D.oldMask_iff i _).mpr ⟨x,s,rfl⟩)
  · intro c X hc
    have e := R.physical _ _ (simple L c false hc.2.1) (simple L c true hc.2.1)
      (by rw [total]; exact hc.1) (away L c false X) (away L c true X)
    rw [total] at e
    rw [observe]
    exact e
  · intro i c X hc _ a
    have e := R.row i _ _ (simple L c false hc.2.1) (simple L c true hc.2.1)
      (by rw [total]; exact hc.1) (away L c false X) (away L c true X) a
    rw [total] at e
    rw [observe]
    exact e
  · exact fun W sw => (guest_words T W sw).grow low
  · exact fun _ _ _ edge a => (guest_anchor T h edge a).grow low
  · exact fun i s X nx lx ax a => sites_read R i s X nx (by omega) ax a
  · intro i x hx _ s
    rw [neighbor_gate]
    exact sites_read R i s [x] (by simp) (by simp) (by simpa using hx) _
  · exact fun i x hx f => (guest_adjacent T P.paid i x hx f).grow small

end BHPT.PathCase.StageG.CPanel
