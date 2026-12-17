module
public import BHPT.SmallCoreExceptionalLightFamilyRead

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted ExceptionalSelected.Light BlockEligibility.Weighted

variable {t w : Nat}

/-- Tests expose the original entered event; an idle word has no
charge. Clipping is only a type-level convenience and is checked
against the actual randomized range when reading its result. -/
def readLight (m : Nat) (B : Rat) (raw : LightMark t w→Nat) : Option (LightMark t w)→Rat
  | none => 0
  | some e => min B (charge m (raw e))

def lightTest (m : Nat) (B : Rat) (B0 : 0≤B) (raw : LightMark t w→Nat) (below : Bool) :
    Tape.Test (Option (LightMark t w)) B :=
  ⟨readLight m B raw,(fun e=>by
    cases e with
    | none => exact ⟨Rat.le_refl,B0⟩
    | some e =>
      have h : 0≤charge m (raw e) := by
        unfold charge
        have p := Rat.mul_nonneg (by decide : (0:Rat)≤11000) (Rat.natCast_nonneg (a:=m))
        have i : 0≤(11000*(m:Rat))⁻¹ := by
          by_cases z : (11000*(m:Rat))=0
          · simp [z]
          · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne p (Ne.symm z)))
        exact Rat.mul_nonneg Rat.natCast_nonneg i
      change 0≤min B (charge m (raw e)) ∧ min B (charge m (raw e))≤B
      rw [Rat.min_def]
      split <;> grind),below⟩

def light_queries (Q : List (Fin w)) (m : Nat) (B : Rat) (B0 : 0≤B) :
    List (Tape.Test (Option (LightMark t w)) B) :=
  Q.map (fun x=>lightTest m B B0 (LightMark.single x) false)++
  Q.map (fun x=>lightTest m B B0 (LightMark.single x) true)++
  Q.flatMap (fun x=>(Q.filter (fun y=>decide (y≠x))).map
    (fun y=>lightTest m B B0 (LightMark.pair x y) false))

theorem light_queries_length (Q : List (Fin w)) (m : Nat) (B : Rat) (B0 : 0≤B)
    (names : Q.length=m) : (light_queries (t:=t) Q m B B0).length≤m*m+2*m := by
  have rows (R : List (Fin w)) :
      (R.flatMap (fun x=>(Q.filter (fun y=>decide (y≠x))).map
        (fun y=>lightTest (t:=t) m B B0 (LightMark.pair x y) false))).length ≤ R.length*m := by
    induction R with
    | nil => simp
    | cons a R ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
      have s := List.length_filter_le (fun y=>decide (y≠a)) Q
      omega
  unfold light_queries
  simp only [List.length_append,List.length_map,names]
  have p := rows Q
  rw [names] at p
  omega

theorem light_load_enrolled (Q : List (Fin w)) (m : Nat) (B : Rat) (B0 : 0≤B) (x : Fin w)
    (xm : x∈Q) (below : Bool) : lightTest (t:=t) m B B0 (LightMark.single x) below∈light_queries Q m B B0 := by
  cases below
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,xm,rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x,xm,rfl⟩))

theorem light_pair_enrolled (Q : List (Fin w)) (m : Nat) (B : Rat) (B0 : 0≤B) (x y : Fin w)
    (xm : x∈Q) (ym : y∈Q) (apart : y≠x) :
    lightTest (t:=t) m B B0 (LightMark.pair x y) false∈light_queries Q m B B0 :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,xm,List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨ym,decide_eq_true apart⟩,rfl⟩⟩)

theorem read_light_exact (m : Nat) (B : Rat) (raw : LightMark t w→Nat)
    (events : List (Option (LightMark t w)))
    (range : ∀ e∈events,∀ v,e=some v→charge m (raw v)≤B) :
    rowMass events (readLight m B raw)=charge m (mass (events.filterMap id) raw) := by
  have charge_add (a b : Nat) : charge m (a+b)=charge m a+charge m b := by
    unfold charge
    rw [Rat.natCast_add,Rat.div_def,Rat.add_mul]
    rfl
  induction events with
  | nil =>
    change (0:Rat)=charge m 0
    simp [charge,Rat.div_def]
  | cons e events ih =>
    have tail := ih (fun u um v uv=>range u (List.mem_cons_of_mem _ um) v uv)
    cases e with
    | none =>
      change 0+rowMass events (readLight m B raw)=charge m (mass (events.filterMap id) raw)
      rw [Rat.zero_add,tail]
    | some v =>
      have p := range (some v) List.mem_cons_self v rfl
      change min B (charge m (raw v))+rowMass events (readLight m B raw)=
        charge m (raw v+mass (events.filterMap id) raw)
      rw [tail,charge_add,Rat.min_def]
      split <;> grind

theorem charge_convert {m : Nat} (m0 : 0<m) (a b : Rat)
    (h : a/(11000*(m:Rat))<b/(11000*(m:Rat))) : a<b := by
  let f := (11000:Rat)*(m:Rat)
  have f0 : 0<f := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr m0)
  change a/f<b/f at h
  have q := (Rat.mul_lt_mul_right f0).mpr h
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt f0),Rat.div_mul_cancel (Rat.ne_of_gt f0)] at q

end BHPT.SmallCore.Regular.Layout
