module
public import BHPT.SmallCoreAssistedFinalReplay

@[expose] public section

namespace BHPT.SmallCore.Assisted

def tailBills (E : DirectedSystem w) : List (Fin w×Nat) :=
  E.map (fun a => (a.1,1))

theorem out_bill (E : DirectedSystem w) (x : Fin w) :
    forestLoad (tailBills E) x=outDegree E x := by
  rw [outDegree,usage,mass_filter_unit]
  unfold tailBills forestLoad mass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases h : e.1=x <;> simp [h]

theorem out_bill_mass (E : DirectedSystem w) : mass (tailBills E) Prod.snd=E.length := by
  unfold tailBills mass
  rw [List.map_map]
  have eq : (fun a : Fin w×Fin w => Prod.snd ((a.1,1):Fin w×Nat))=fun _ => 1 := rfl
  rw [show Prod.snd ∘ (fun a : Fin w×Fin w => (a.1,1))=fun _ => 1 from eq]
  simpa [mass] using (mass_const E 1)

theorem cap_rounded (q r X : Nat) (big : 100≤q) (small : 9*r≤q)
    (budget : (q/3)*X≤r*q) : X≤3*r := by
  let a := q/3
  let b := q%3
  have eql : q=3*a+b := by omega
  have b2 : b≤2 := by omega
  have gap : 2*r<a := by
    change 2*r<q/3
    omega
  by_cases h : X≤3*r
  · exact h
  · have wants : 3*r+1≤X := by omega
    have cap := Nat.le_trans (Nat.mul_le_mul_left a wants) (show a*X≤r*q from budget)
    have m := Nat.mul_le_mul_left r b2
    rw [eql,Nat.mul_add,Nat.mul_add,Nat.mul_one] at cap
    have key : a*(3*r)=r*(3*a) := by ac_rfl
    rw [key] at cap
    omega

/-- Exact integer analogue of the paper's "at most 3r full tails":
integer division by 3 does not incur a hidden error because r≤q/9. -/
theorem outgoing_busy {pending : List (Fin w×Fin w)} {E : DirectedSystem w} {q r : Nat}
    (state : GuardRun pending E q r) (big : 100≤q) (small : 9*r≤q) :
    (busyForest (tailBills E) (q/3)).length≤3*r := by
  apply cap_rounded q r _ big small
  have h := busyForest_count (tailBills E) (q/3)
  rw [out_bill_mass] at h
  exact Nat.le_trans h state.mass

theorem unused_tails (E : DirectedSystem w) (q : Nat) {x : Fin w}
    (quiet : x∉busyForest (tailBills E) (q/3)) : outDegree E x<q/3 := by
  apply Nat.lt_of_not_ge
  intro h
  apply quiet
  refine List.mem_filter.mpr ⟨List.mem_finRange x,decide_eq_true ?_⟩
  rwa [out_bill]

theorem guards_reserved_budget {E : DirectedSystem w} {q r total : Nat}
    (pending : List (Fin w×Fin w)) (pcount : pending.length+r≤total)
    (state : GuardRun pending E q r) (big : 100≤q) (small : 9*r≤q) :
    (pending.flatMap (fun a => [a.1,a.2])++busyForest (tailBills E) (q/3)).length≤3*total := by
  have p : (pending.flatMap (fun a => [a.1,a.2])).length=2*pending.length := by
    rw [List.length_flatMap]
    simpa [mass] using (mass_const pending 2)
  have h := outgoing_busy state big small
  rw [List.length_append,p]
  omega

/-- The actual weighted Q-address ban never consumes as many as one
per thousand labels; full guards and earlier true assigned center
weights are all included in the same chronological bill. -/
theorem weight_busy (bill : List (Fin w×Nat)) (q d : Nat) (q0 : 0<q)
    (count : 9*d≤q) (total : mass bill Prod.snd≤3000000*q*d) :
    1000*(busyForest bill (10^10*q)).length≤q := by
  have h := Nat.le_trans (busyForest_count bill (10^10*q)) total
  have h' : q*(10^10*(busyForest bill (10^10*q)).length)≤q*(3000000*d) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have le := Nat.le_of_mul_le_mul_left h' q0
  omega

theorem donor_busy_small (bill : List (Fin w×Nat)) (q : Nat) (q0 : 2000000≤q)
    (tiny : 2000000000*mass bill Prod.snd≤q*q) :
    1000*(busyForest bill (q/1000000)).length≤q := by
  let X := (busyForest bill (q/1000000)).length
  let a := q/1000000
  have h : q≤2000000*a := by change q≤2000000*(q/1000000); omega
  have b : a*X≤mass bill Prod.snd := busyForest_count bill a
  have e := Nat.mul_le_mul_right X h
  have f := Nat.mul_le_mul_left 1000 e
  have g := Nat.mul_le_mul_left 2000000000 b
  have key : 1000*(2000000*a*X)=2000000000*(a*X) := by
    rw [Nat.mul_assoc 2000000 a X,←Nat.mul_assoc 1000 2000000 (a*X)]
  rw [key] at f
  have done := Nat.le_trans (Nat.le_trans f g) tiny
  have x : 1000*(q*X)=q*(1000*X) := by ac_rfl
  rw [x] at done
  exact Nat.le_of_mul_le_mul_left done (by omega)

theorem core_count_tiny (q K X : Nat) (large : 3000000000000≤K)
    (weight : K*X≤3000000*q) : 1000000*X≤q := by
  have sub := Nat.mul_le_mul_right X large
  have b := Nat.le_trans sub weight
  have factor : 3000000000000*X=3000000*(1000000*X) := by
    rw [←Nat.mul_assoc]
  rw [factor] at b
  exact Nat.le_of_mul_le_mul_left b (by decide)

theorem actual_65_room (q d reserve occupied lost : Nat) (big : 2000000≤q)
    (groups : 9*d≤q)
    (reserveCap : reserve≤3*d+q/1000)
    (occupancy : occupied≤q/1000000+3)
    (loss : lost≤2*(q/1000000)) :
    ((65*q+99)/100)+reserve+occupied+lost+1≤q := by
  apply room_sixtyfive q reserve occupied lost (by omega)
  omega

end BHPT.SmallCore.Assisted
