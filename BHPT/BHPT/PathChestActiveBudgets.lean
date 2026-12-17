module
public import BHPT.PathChestActualRequests

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {b j n g h l f m : Nat} {J : FProgram (hostOrder b) g n}
  {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {side : Fin (hostOrder b) → Bool}

theorem TrueRoom.menu (r : TrueRoom J L G S side h l m)
    (margins : RoutingMargins (hostOrder b) g h l f m) (unique : S.Nodup)
    (stock : G.edges.length = 3*S.length + 11*n) :
    MenuE J L G S :=
  ⟨⟨side,g,hostOrder b/h,24*h*m,2*m,hostOrder b*m,r.sl,r.sr,
    (r.estimate stock).route margins⟩,r.active,r.noMate,unique,stock⟩

end BHPT.PathCase.StageG
