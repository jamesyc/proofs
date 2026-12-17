module
public import BHPT.PathCaseERepair
public import BHPT.NibblePairCharge

@[expose] public section

/-! The four-point rational law for the two correlated central bits in
Stage E. The other four interior side bits are genuinely uniform,
and the diagonal expectation is evaluated on all sixteen outcomes. -/

namespace BHPT.PathCase.EFlip
open BHPT.Coins

def rate (fm fp : Rat) (a b : Bool) : Rat :=
  match a,b with
  | false,false => (3/4:Rat)*(fm-1)+(1/4:Rat)*(fp-1)
  | true,true => (3/4:Rat)*(fp-1)+(1/4:Rat)*(fm-1)
  | _,_ => (3-fm-fp)/2

theorem rate_mass (fm fp : Rat) :
    rate fm fp false false+rate fm fp false true+rate fm fp true false+rate fm fp true true=1 := by
  simp only [rate]
  grind

theorem rate_bounds (fm fp : Rat) (f0 : 123/100≤fm ∧ fm≤127/100)
    (f1 : 123/100≤fp ∧ fp≤127/100) (a b : Bool) :
    1/5≤rate fm fp a b ∧ rate fm fp a b≤3/10 := by
  cases a <;> cases b <;> simp only [rate] <;> grind

def ofBits (a z u w : Bool) (t : Fin 16) : SevenWord :=
  ⟨a, t.val.testBit 0, t.val.testBit 1, u, w, t.val.testBit 2, t.val.testBit 3,z⟩

def pointBit (a b : Bool) : Int := if a=b then 1 else 0

theorem conditional_total (a z u w side : Bool) :
    ((List.finRange 16).map fun t => (ofBits a z u w t).diag side).sum =
      8+8*(pointBit a side+pointBit z side+pointBit u side+pointBit w side)+
        16*diagonal side u w := by
  cases a <;> cases z <;> cases u <;> cases w <;> cases side <;> decide

def conditional (a z u w side : Bool) : Rat :=
  ((((List.finRange 16).map fun t => (ofBits a z u w t).diag side).sum:Int):Rat)/16

def diagExpected (fm fp : Rat) (a z side : Bool) : Rat :=
  rate fm fp false false * conditional a z false false side +
  rate fm fp false true * conditional a z false true side +
  rate fm fp true false * conditional a z true false side +
  rate fm fp true true * conditional a z true true side

/-- Exactly the requested diagonal means, not just their aggregate.
The compulsory anchor contributions each cost half a unit on their
own side. -/
theorem exact_mean (fm fp : Rat) (a z side : Bool) :
    diagExpected fm fp a z side =
       (if side then fp else fm)+((pointBit a side:Int):Rat)/2+((pointBit z side:Int):Rat)/2 := by
  unfold diagExpected conditional
  simp only [conditional_total,rate]
  cases a <;> cases z <;> cases side <;> simp only [pointBit,diagonal] <;> grind

theorem cross_parity (w : SevenWord) :
    (7-w.diag false-w.diag true)%2 = (if w.a0=w.a7 then 0 else 1) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := w
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

end BHPT.PathCase.EFlip
