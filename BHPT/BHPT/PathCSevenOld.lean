module
public import BHPT.PathCSevenPins

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b m t : Nat} {G H : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

theorem EBook_pool_count (E : EBook I G t) (a : Fin t) (s : Bool) (Y : List V) :
    (PathMenu.eligible G (k:=0)
      (fun _ => roleGate E.free E.side (E.origin a).1 s) 0 Y).length =
      onSide G (E.free (E.origin a).1) E.side s Y := rfl

/-- Fixed prelabel quantities for the actual surviving seven-edge book.
The only learned mask is the write-up's Stage C mask after paying the edits. -/
theorem seven_old_count
    {A : List V} {L : SideLayout b} {S : List (V → Bool)}
    {d ξ z u aerr : Rat} {r s h : Nat}
    (E : EBook I G t) (P : Panel A L H G S d ξ z r)
    (color : Color L E.side) (all : Supported A L.special H S d ξ s full 1)
    (pre : Fin m→V→Bool) (pins gone : Fin m→List V)
    (mask : ∀ i, jobsAt E i ≠ [] →
      pre i∈S ∧ Marginal A L.special H d ξ (pre i) u ∧
        edits (List.finRange (hostOrder b)) (pre i) (E.free i)≤s)
    (payer : ∀ i, jobsAt E i ≠ [] → SevenPinEdit E pins gone i)
    (small : ∀ i, jobsAt E i ≠ [] → (gone i).length≤h)
    (off : ∀ i, E.free i L.special=false)
    (endActive : ∀ i, E.start i ≠ L.special ∧ E.stop i ≠ L.special)
    (mono : ∀ i x, E.free i x=true → pre i x=true)
    (rawAdj : ∀ i x, jobsAt E i ≠ [] → x≠L.special → pre i x=true →
      Near ((pins i).countP (AdjBit H x):Rat) (d*((pins i).length:Rat)) ξ)
    (poolPrice : radius r s ξ z≤aerr) (anchorPrice : (r:Rat)+ξ+(h:Rat)≤aerr) :
    OldCount E d (u*(b:Rat)) aerr := by
  constructor
  · intro a k Y nd ly scope
    have row : jobsAt E (E.origin a).1 ≠ [] := by
      intro h
      have m := (job_mem E a (E.origin a).1).mpr rfl
      rw [h] at m
      exact List.not_mem_nil m
    obtain ⟨rm,rp,re⟩ := mask _ row
    have active (x : V) (hx : x∈Y) : x≠L.special := by
      rcases scope x hx with p|q|f
      · exact p ▸ (endActive a).1
      · exact q ▸ (endActive a).2
      · intro e
        have h := off (E.origin a).1
        rw [←e,f] at h
        contradiction
    rw [EBook_pool_count]
    have p := site_price P color all ⟨pre _,rm,rp,re⟩ (off _) k Y nd (by omega) active
    exact p.grow poolPrice
  · intro i row x free
    have ax : x≠L.special := by
      intro eq
      have h := off i
      rw [←eq,free] at h
      contradiction
    have p := (payer i row).hits P.paid ax P.unit (rawAdj i x row ax (mono _ _ free))
    have h : ((gone i).length:Rat)≤(h:Rat) := Rat.natCast_le_natCast.mpr (small i row)
    exact p.grow (by grind only)

end BHPT.PathCase.StageG.CPanel
