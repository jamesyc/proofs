module
public import BHPT.SmallCoreRegularDonors

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan
variable {F : Family m} {n R : Nat} {δ : Rat}
/-- The two sides of the high embedding, the dedicated giant donors
and the remaining donors are disjoint unions of entire paid rows. -/
structure Bank (C : List (List (Fin m))) where
  first : List (List (Fin m))
  second : List (List (Fin m))
  dedicated : List (List (Fin m))
  rest : List (List (Fin m))
  split : (first++(second++(dedicated++rest))).Perm C
  high₁ : (C.flatten.length:Rat)/10≤(first.flatten.length:Rat) ∧
    (first.flatten.length:Rat)≤(C.flatten.length:Rat)/8
  high₂ : (C.flatten.length:Rat)/10≤(second.flatten.length:Rat) ∧
    (second.flatten.length:Rat)≤(C.flatten.length:Rat)/8
  giant : (C.flatten.length:Rat)/10≤(dedicated.flatten.length:Rat) ∧
    (dedicated.flatten.length:Rat)≤(C.flatten.length:Rat)/8
  left : 5*(C.flatten.length:Rat)/8≤(rest.flatten.length:Rat)

private theorem withdraw (h : Rat) (b : Nat) (C : List (List (Fin m)))
    (fit : 40*(b:Rat)≤h) (supply : h/10≤(C.flatten.length:Rat))
    (size : ∀ B∈C,B.length=b) :
    ∃ X D : List (List (Fin m)),(X++D).Perm C ∧
      (h/10≤(X.flatten.length:Rat) ∧ (X.flatten.length:Rat)≤h/8) ∧
      (C.flatten.length:Rat)-h/8≤(D.flatten.length:Rat) ∧
      ∀ B∈D,B.length=b := by
  have b0 : 0≤(b:Rat) := Rat.natCast_nonneg
  obtain ⟨X,D,p,u,_,e⟩ := select_rows (fun _ => true) (h/10) (by grind) b C size
  have cnt := p.flatten.length_eq
  rw [List.flatten_append,List.length_append] at cnt
  have val := congrArg (fun x : Nat => (x:Rat)) cnt
  rw [Rat.natCast_add] at val
  refine ⟨X,D,p,⟨?_,by grind⟩,by grind,
    fun B h => size B (p.mem_iff.mp (List.mem_append_right _ h))⟩
  rcases e with enough | empty
  · exact enough
  · have none : D.flatten=[] := by
      cases he : D.flatten with
      | nil => rfl
      | cons i L => exact False.elim (empty i (he ▸ List.mem_cons_self) rfl)
    rw [none,List.length_nil,Nat.add_zero] at cnt
    rw [cnt]
    exact supply

theorem split_bank (b : Nat) (C : List (List (Fin m))) (fit : 40*(b:Rat)≤(C.flatten.length:Rat))
    (size : ∀ B∈C,B.length=b) : Nonempty (Bank C) := by
  let h := (C.flatten.length:Rat)
  have h0 : 0≤h := Rat.natCast_nonneg
  obtain ⟨X,D,p,sx,lx,sd⟩ := withdraw h b C fit (show h/10≤h by grind) size
  obtain ⟨Y,E,q,sy,ly,se⟩ := withdraw h b D fit (by change h-h/8≤_ at lx;grind) sd
  change h-h/8≤_ at lx
  obtain ⟨Z,A,r,sz,lz,_⟩ := withdraw h b E fit (by grind) se
  refine ⟨⟨X,Y,Z,A,(((r.append_left Y).trans q).append_left X).trans p,sx,sy,sz,?_⟩⟩
  change 5*h/8≤_
  grind

theorem Choice.bank {L : List (Fin m)} {A : Roster F n R δ L} {g : Fin m→Bool}
    {β : Rat} (c : Choice A g (β*(n:Rat))) (step : 40*BlockClass.theta R≤β) :
    Nonempty (Bank c.donors) := by
  apply split_bank (width n R)
  · have low := c.low
    have room := A.small
    rw [Rat.natCast_add] at room
    have d0 : 0≤(A.debris.length:Rat) := Rat.natCast_nonneg
    have tiny := Rat.mul_le_mul_of_nonneg_right step (Rat.natCast_nonneg (a:=n))
    grind
  · exact fun B h => (A.rows _ (c.split.mem_iff.mp (List.mem_append_left _ h))).len

end BHPT.SmallCore.Regular
