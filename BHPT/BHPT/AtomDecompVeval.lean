module
public import BHPT.AtomDecompVentry

@[expose] public section

/-! The tape is ordered as supplied by the original hub roster,
not in the order used to prove a particular moment bound. -/
namespace BHPT.AtomPrep.PinSample.Meter.Block
variable {α β : Type}

def indexed (a : Fibre α) (C : Fin a.need→Card α) : Block α where
  row := a
  entries := (List.finRange a.need).map C
  exact_size := by rw [List.length_map,List.length_finRange]

theorem sample_map (P : β→Block α) (f : β→Rat) (J : List β) (L : List (List α))
    (len : L.length=J.length) (point : ∀ i : Fin J.length,
      Card.eval (P (J.get i)).entries (L.get (Fin.cast len.symm i))=f (J.get i)) :
    sample (J.map P) L=(J.map f).sum := by
  induction J generalizing L with
  | nil => cases L <;> simp_all [sample]
  | cons k J ih =>
    cases L with
    | nil => simp at len
    | cons q L =>
      have head : Card.eval (P k).entries q=f k := point ⟨0,Nat.succ_pos _⟩
      rw [List.map_cons,List.map_cons,List.sum_cons,sample,head]
      have tail : L.length=J.length := Nat.succ.inj len
      rw [ih L tail]
      intro i
      exact point ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩

theorem small_map (a : β→Fibre α) (C : (b : β)→Fin (a b).need→Card α) (J : List β)
    (rate : Rat) (limit : ∀ b i,rate*(C b i).width≤1/2) :
    Small (J.map fun b => indexed (a b) (C b)) rate := by
  intro h m w hm
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact limit b i

end BHPT.AtomPrep.PinSample.Meter.Block
