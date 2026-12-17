module
public import BHPT.PathChestSlotHitRead

@[expose] public section

/-! Keep origins, masks and endpoints fixed. The only moving guest
statistic is adjacency to the still-live E anchors; it is measured as
a single-star observer, not postulated for every possible D packing. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)


def peelBook (spent : List (Edge (hostOrder b))) : EBook I (GraphRemainder G spent) t where
  sub := fun _ he => E.sub (SmallCore.Hall.mem_without.mp he).1
  origin := E.origin
  unique := E.unique
  seven := E.seven
  free := E.free
  oldForbidden := E.oldForbidden
  side := E.side
  word := E.word
  startSide := E.startSide
  stopSide := E.stopSide

structure FrozenMasks (q : GuestScale) : Prop where
  jobs : ∀ s,jobsAt E s≠[] → Near ((jobsAt E s).length:Rat) q.jobs q.jobErr
  masks : ∀ e∈G.edges,Near ((pairGuests E e).length:Rat) q.Y q.maskErr
  ends : ∀ x y,G.Adj x y → Near ((anchorGuests E x y).length:Rat) q.Z q.endErr

variable {j : Nat} {S : Fin j→AtomTemplate (hostOrder b) m}
  {z : BulkSite (hostOrder b) m j → Rat} {d Δ : Rat} {q : GuestScale}

def AnchorScores (S : Fin j→AtomTemplate (hostOrder b) m)
    (z : BulkSite (hostOrder b) m j → Rat) (d Δ : Rat) (q : GuestScale) : Prop :=
  ∀ s,jobsAt E s≠[] → ∀ x,E.free s x=true →
    Near ((menu S G (anchorGate E s) [x]).score z)
      (2*d*((jobsAt E s).length:Rat)) (q.hitErr-Δ*(hostOrder b:Rat))

theorem cells_after_D (P : PaidOrdinaryAtoms S) (Z : FrozenMasks E q)
    (read : ∀ s x,Read (menu S G (anchorGate E s) [x]) P z Δ)
    (price : AnchorScores E S z d Δ q) :
    QuasiCells (peelBook E (P.choices.flatMap AtomChoice.edges)) d q := by
  refine ⟨Z.jobs,?_,fun e he => Z.masks e (SmallCore.Hall.mem_without.mp he).1,?_⟩
  · intro s ne x f
    rw [guest_hit_menu _ s x f]
    have u := read_menu P G (anchorGate E s) [x] (read s x)
    obtain ⟨a,c⟩ := u
    obtain ⟨p,r⟩ := price s ne x f
    change Near ((PathMenu.eligible (GraphRemainder G (P.choices.flatMap AtomChoice.edges))
      (k:=0) (fun _ => anchorGate E s) 0 [x]).length:Rat)
      (2*d*((jobsAt E s).length:Rat)) q.hitErr
    constructor <;> grind only
  · rintro x y ⟨e,he,rel⟩
    exact Z.ends x y ⟨e,(SmallCore.Hall.mem_without.mp he).1,rel⟩

theorem peeled_scores (P : PaidOrdinaryAtoms S) {w l h : Rat}
    (H : PoolScores E G S z w d l h Δ) :
    PoolScores (peelBook E (P.choices.flatMap AtomChoice.edges)) G S z w d l h Δ :=
  ⟨H.w0,H.d0,H.l0,H.h0,H.score⟩

end BHPT.PathCase.StageG
