module
public import BHPT.PathCMeasuredChronology

@[expose] public section

/-! Deterministic repair of unlabelled D-arm tests when C has paid
paths in the original J₀ guests. Each changed site or deleted
endpoint is charged directly; no independence of guest masks is
introduced by this transfer. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine ConditionalBanks
variable {b j q : Nat}
local notation "V" => Fin (hostOrder b)

structure RawDTests (A : List V) (o : V) (H : Graph (hostOrder b))
    (free : Fin j→V→Bool) (pins : Fin j→List V) (n : Nat) (F d ξ g : Rat) : Prop where
  graph : Marginal A o H d ξ full 1
  guest : ∀ i, Marginal A o H d ξ (free i) F
  test2 : ∀ X : List V, X.Nodup → X.length≤8 → (∀ x∈X,x≠o) →
    Near (FStock.guestCount (fun i => X.all (free i)):Rat) (F^X.length*(j:Rat)) ξ
  test3 : ∀ i,∀ x : V,x≠o → free i x=true →
    Near ((pins i).countP (AdjBit H x):Rat) (2*(n:Rat)*d) ξ
  test4 : ∀ x : V,x≠o → ∀ X : List V,X.Nodup → X.length≤2 →
    (∀ y∈X,y≠o) → x∉X →
    Near (FStock.guestCount (fun i => decide (x∈pins i) && X.all (free i)):Rat)
      (F^X.length*g) ξ

private theorem Marginal.pay_mask {A : List V} {o : V} {H : Graph (hostOrder b)}
    {d ξ F : Rat} {old new : V→Bool} {r : Nat}
    (before : Marginal A o H d ξ old F) (change : edits A old new≤r) :
    Marginal A o H d ((r:Rat)+ξ) new F := by
  constructor
  · exact before.1
  · intro X nx lx away
    have h : edits A (poolLabel H old X) (poolLabel H new X)≤r := by
      unfold poolLabel
      have same : edits A (fun x => X.all (fun y=>AdjBit H x y))
          (fun x => X.all (fun y=>AdjBit H x y))=0 := by simp [edits]
      have hb := both A old new (fun x => X.all (fun y=>AdjBit H x y))
        (fun x => X.all (fun y=>AdjBit H x y))
      rw [same,Nat.add_zero] at hb
      exact Nat.le_trans hb change
    exact (CPanel.cost A _ _ h).combine (before.2 X nx lx away)

private theorem guest_edits (o : V) (free next : Fin j→V→Bool) (r : Nat)
    (columnCap : ∀ x≠o,edits (List.finRange j) (fun i=>free i x) (fun i=>next i x)≤r)
    (X : List V) (away : ∀ x∈X,x≠o) :
    edits (List.finRange j) (fun i=>X.all (free i)) (fun i=>X.all (next i))≤X.length*r := by
  induction X with
  | nil => simp [edits]
  | cons x X ih =>
    simp only [List.all_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm (X.length*r) r]
    exact Nat.le_trans (both _ _ _ _ _)
      (Nat.add_le_add (columnCap x (away _ (List.mem_cons_self ..)))
        (ih (fun y hy=>away _ (List.mem_cons_of_mem x hy))))

theorem RawDTests.pay {A : List V} {o : V} {H : Graph (hostOrder b)}
    {raw live : Fin j→V→Bool} {allPins pins : Fin j→List V} {n : Nat}
    {F d ξ g e : Rat} {row cap point losses : Nat}
    (rawTest : RawDTests A o H raw allPins n F d ξ g)
    (trim : ∀ i x,live i x=true→raw i x=true)
    (rowCap : ∀ i,edits A (raw i) (live i)≤row)
    (colCap : ∀ x≠o,edits (List.finRange j) (fun i=>raw i x) (fun i=>live i x)≤cap)
    (pinCap : ∀ x≠o,edits (List.finRange j) (fun i=>decide (x∈allPins i))
      (fun i=>decide (x∈pins i))≤point)
    (pinRows : ∀ i,∃ bad : List V,bad.length≤losses ∧ (allPins i).Perm (pins i++bad))
    (away : ∀ i,∀ x∈pins i,x≠o) (once : ∀ i,(pins i).Nodup)
    (graphFee : ξ≤e) (rowFee : (row:Rat)+ξ≤e) (guestFee : ((8*cap:Nat):Rat)+ξ≤e)
    (nearFee : (losses:Rat)+ξ≤e)
    (pinFee : ((point+2*cap:Nat):Rat)+ξ≤e) :
    Static A o H live pins n F d e g := by
  refine ⟨⟨rawTest.graph.1,fun X nd len out=>(rawTest.graph.2 X nd len out).grow graphFee⟩,
    ?_,away,once,?_,?_,?_⟩
  · intro i
    have h := (rawTest.guest i).pay_mask (rowCap i)
    exact ⟨h.1,fun X nd len out=>(h.2 X nd len out).grow rowFee⟩
  · intro X nd len out
    have h := guest_edits o raw live cap colCap X out
    have bound := Nat.mul_le_mul_right cap len
    exact ((CPanel.cost (List.finRange j) _ _ (Nat.le_trans h bound)).combine (rawTest.test2 X nd len out)).grow guestFee
  · intro i x out hx
    obtain ⟨bad,badlen,eq⟩ := pinRows i
    have eq' := eq.countP_eq (p:=AdjBit H x)
    rw [List.countP_append] at eq'
    have cnt : bad.countP (AdjBit H x)≤losses := Nat.le_trans List.countP_le_length badlen
    have gain : Near ((pins i).countP (AdjBit H x):Rat) ((allPins i).countP (AdjBit H x):Rat)
        (losses:Rat) := by
      have eq'' := congrArg (fun k : Nat=>(k:Rat)) eq'
      simp only [Rat.natCast_add] at eq''
      have up := Rat.natCast_le_natCast.mpr cnt
      have low := Rat.natCast_nonneg (a:=bad.countP (AdjBit H x))
      constructor <;> grind only
    exact (gain.combine (rawTest.test3 i x out (trim i x hx))).grow nearFee
  · intro x out X nd len xout sep
    have h := both (List.finRange j) (fun i=>decide (x∈allPins i)) (fun i=>decide (x∈pins i))
      (fun i=>X.all (raw i)) (fun i=>X.all (live i))
    have c := Nat.le_trans (guest_edits o raw live cap colCap X xout) (Nat.mul_le_mul_right cap len)
    have lim := Nat.le_trans h (Nat.add_le_add (pinCap x out) c)
    exact ((CPanel.cost (List.finRange j) _ _ lim).combine (rawTest.test4 x out X nd len xout sep)).grow pinFee

end BHPT.PathCase.StageG.CPanel
