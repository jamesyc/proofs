module
public import BHPT.PathChestRimChoose

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

/-- A genuine inner arc costs exactly one opposite crossing
incidence at each of its ends. Record inequalities for all sites,
including sites not currently participating. -/
def billed (F E : ArcStock b) :=
  ∀ r, ∀ y : Site b, (fan E r y).length ≤ (fan F (!r) y).length

theorem fan_length_append (A B : ArcStock b) (r : Bool) (x : Site b) :
    (fan (A++B) r x).length = (fan A r x).length + (fan B r x).length := by
  simp only [fan,List.filter_append,List.length_append]

theorem billed.sum {P P' E E' : ArcStock b} (q : billed P E) (h : billed P' E') :
    billed (P++P') (E++E') := by
  intro r y
  rw [fan_length_append,fan_length_append]
  exact Nat.add_le_add (q r y) (h r y)

theorem billed.perm {P P' E : ArcStock b} (q : billed P E) (h : P.Perm P') :
    billed P' E := by
  intro r y
  have eq := (h.filter (fun e => decide (source (!r) e=y))).length_eq
  exact Nat.le_trans (q r y) (Nat.le_of_eq eq)

theorem pulses_cost (x : Site b) (J : Stock (Fin b)) :
    billed (pulses x J) (J.map (middle x)) := by
  intro r y
  rw [pulses,fan_length_append,fan_size,fan_size,fan_size,
    List.map_map,List.map_map,List.map_map]
  cases r
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

structure Spend (v : Data b) (Z : List (Fin b)) (Y R H B : ArcStock b) : Prop where
  simple : B.Nodup
  charges : ∀ e ∈ B, e ∉ R ∧ e ∈ Y ∧ e.1.2 ∈ v.I ∧ e.2.2 ∈ v.I ∧ ¬outer Z e
  price : billed H B
  tiled : Tiled (H++B)

theorem Spend.next {B B' H H' : ArcStock b} (p : Spend v Z Y R H B)
    (q : Spend v Z Y (R++B) H' B') :
    Spend v Z Y R (H++H') (B++B') := by
  refine ⟨List.nodup_append.mpr ⟨p.simple,q.simple,?_⟩,?_,p.price.sum q.price,
    (p.tiled.add q.tiled).perm (interchange _ _ _ _)⟩
  · intro e h f g eq
    exact (q.charges _ g).1 (List.mem_append_right _ (eq ▸ h))
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact p.charges e h
    · have a := q.charges e h
      exact ⟨fun t => a.1 (List.mem_append_left _ t),a.2⟩

theorem Spend.blank (v : Data b) (Z : List (Fin b)) (Y R : ArcStock b) :
    Spend v Z Y R [] [] :=
  ⟨List.nodup_nil,by simp,fun _ _ => Nat.le_refl _,Tiled.empty⟩

end BHPT.PathCase.Engine.Clear
