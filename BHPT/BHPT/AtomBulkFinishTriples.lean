module
public import BHPT.AtomBulkFinishLabels

@[expose] public section

/-! At most two labels of one tuple can come from its fixed boundary.
This reduces the two-edge codegree problem to the cost of naming
*three* distinct occupied labels, regardless of edge orientation. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j K t : Nat} {S : Fin j → AtomTemplate v g}
    {T : List (AtomChoice S)} {w : Fin T.length → Rat} {D μ : Rat}

structure BulkPressures (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (K t : Nat) (D μ : Rat) : Prop extends BulkPoints T w K D μ where
  attached : ∀ a,(S a).attached
  incident : ∀ a,(S a).freeIncident
  fixed : ∀ a,(S a).fixed≤2
  degree : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1
  guests : g≤2*v
  boundary : BulkBoundaryCap S t

def BulkNew (T : List (AtomChoice S)) (x : Fin v) (f : Fin T.length) : Prop :=
  x∈T[f.val].2.slots

def BulkOld (T : List (AtomChoice S)) (x : Fin v) (f : Fin T.length) : Prop :=
  x∈backupFixed (S := S) T[f.val].1

def BulkSeen (T : List (AtomChoice S)) (x : Fin v) (f : Fin T.length) : Prop :=
  BulkNew T x f ∨ BulkOld T x f

noncomputable abbrev bulkMass (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (P : Fin T.length → Prop) :=
  eventMass (List.finRange T.length) (normalizedAtomWeight T w) P

def bulkMassPrice (v K t : Nat) (D : Rat) :=
  (((t+1:Nat):Rat)*BulkJobPrice v K 1 D +
   (v:Rat)*BulkJobPrice v K 2 D +
   ((2*v*v:Nat):Rat)*BulkJobPrice v K 3 D)

theorem bulk_mass_split (R : BulkPoints T w K D μ) (P A B : Fin T.length → Prop)
    (cover : ∀ f,P f → A f ∨ B f) (x y : Rat)
    (ha : bulkMass T w (fun f => P f ∧ A f)≤x)
    (hb : bulkMass T w (fun f => P f ∧ B f)≤y) :
    bulkMass T w P≤x+y := by
  classical
  refine Rat.le_trans (b := bulkMass T w (fun f => P f ∧ A f)+bulkMass T w (fun f => P f ∧ B f)) ?_ (by grind)
  unfold bulkMass eventMass
  rw [←rat_sum_map_add]
  apply rat_sum_map_le
  intro f _
  have h := normalized_atom_weight_nonneg T w R.nonnegative R.pos f
  have u := cover f
  split <;> split <;> split <;> grind

namespace BulkPressures
abbrev price (_R : BulkPressures T w K t D μ) := bulkMassPrice v K t (D/μ)

theorem price_bounds (R : BulkPressures T w K t D μ) :
    0≤R.price ∧
    ((t+1:Nat):Rat)*BulkJobPrice v K 1 (D/μ)≤R.price ∧
    (v:Rat)*BulkJobPrice v K 2 (D/μ)≤R.price ∧
    ((2*v*v:Nat):Rat)*BulkJobPrice v K 3 (D/μ)≤R.price := by
  have n1 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=t+1))
    (BulkJobPrice.nonneg R.scale R.order K 1)
  have n2 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=v))
    (BulkJobPrice.nonneg R.scale R.order K 2)
  have n3 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=2*v*v))
    (BulkJobPrice.nonneg R.scale R.order K 3)
  unfold price bulkMassPrice
  grind

theorem one (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (x : Fin v) (mask : Fin j → Bool)
    (card : count (List.finRange j) mask ≤ t+1)
    (hit : ∀ f,P f → mask T[f.val].1=true ∧ BulkNew T x f) :
    bulkMass T w P ≤ R.price :=
  Rat.le_trans (R.family P [x] (by simp) mask (t+1) card
    (fun f h => ⟨(hit f h).1,by simpa using (show x∈T[f.val].2.slots from (hit f h).2)⟩))
    R.price_bounds.2.1

theorem two (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (x y : Fin v) (xy : x≠y) (i : AtomDeficit v g)
    (hit : ∀ f,P f → atomDeficitMask S i T[f.val].1=true ∧ BulkNew T x f ∧ BulkNew T y f) :
    bulkMass T w P ≤ R.price := by
  apply Rat.le_trans _ R.price_bounds.2.2.1
  refine R.family P [x,y] (by simp [xy]) (atomDeficitMask S i) v
    (bulk_deficit_size T w R.nonnegative R.pos R.degree R.attached i) ?_
  intro f h
  obtain ⟨m,a,b⟩ := hit f h
  unfold BulkNew at a b
  exact ⟨m,by simp [a,b]⟩

theorem three (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (x y z : Fin v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hit : ∀ f,P f → BulkNew T x f ∧ BulkNew T y f ∧ BulkNew T z f) :
    bulkMass T w P ≤ R.price := by
  apply Rat.le_trans _ R.price_bounds.2.2.2
  have h := bulk_job_count S (bulk_deficit_size T w R.nonnegative R.pos R.degree R.attached)
  refine R.family P [x,y,z] (by simp [xy,xz,yz]) (fun _ => true) (2*v*v) ?_ ?_
  · unfold count
    rw [List.filter_eq_self.mpr (by simp),List.length_finRange]
    exact Nat.le_trans h (Nat.mul_le_mul_right v R.guests)
  · intro f hp
    obtain ⟨a,b,c⟩ := hit f hp
    unfold BulkNew at a b c
    exact ⟨rfl,by simp [a,b,c]⟩

theorem oneGuestOld (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (i : Fin g) (x y : Fin v)
    (hit : ∀ f,P f → (S T[f.val].1).guest=i ∧ BulkNew T x f ∧ BulkOld T y f) :
    bulkMass T w P ≤ R.price := by
  apply R.one P x _ (Nat.le_trans (R.boundary.guest i y) (by omega))
  intro f h
  obtain ⟨gi,slot,anchor⟩ := hit f h
  refine ⟨?_,slot⟩
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true gi,decide_eq_true anchor⟩

theorem oneTwoOld (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (x y z : Fin v) (yz : y≠z)
    (hit : ∀ f,P f → BulkNew T x f ∧ BulkOld T y f ∧ BulkOld T z f) :
    bulkMass T w P ≤ R.price := by
  apply R.one P x _ (Nat.le_trans (R.boundary.linked y z yz) (by omega))
  intro f h
  obtain ⟨slot,hy,hz⟩ := hit f h
  exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hy,decide_eq_true hz⟩,slot⟩

theorem twoOneOld (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (x y z : Fin v) (xy : x≠y)
    (hit : ∀ f,P f → BulkNew T x f ∧ BulkNew T y f ∧ BulkOld T z f) :
    bulkMass T w P ≤ R.price := by
  apply R.two P x y xy (.inr z)
  intro f h
  obtain ⟨hx,hy,hz⟩ := hit f h
  exact ⟨decide_eq_true hz,hx,hy⟩

theorem noThreeOld (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (x y z : Fin v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hit : ∀ f,P f → BulkOld T x f ∧ BulkOld T y f ∧ BulkOld T z f) :
    bulkMass T w P ≤ R.price := by
  have absent : ∀ f∈List.finRange T.length,¬P f := by
    intro f _ hp
    obtain ⟨a,b,c⟩ := hit f hp
    let A := backupFixed (S:=S) T[f.val].1
    have sub : [x,y,z]⊆A := by
      change x∈A at a
      change y∈A at b
      change z∈A at c
      simp [a,b,c]
    have bad : 3≤(S T[f.val].1).fixed := by
      have n : [x,y,z].Nodup := by simp [xy,xz,yz]
      simpa only [A,backupFixed,List.length_map,List.length_finRange,List.length_cons,List.length_nil]
        using n.length_le_of_subset sub
    have ok := R.fixed T[f.val].1
    omega
  rw [bulkMass,bulk_event_zero _ _ _ absent]
  exact R.price_bounds.1

theorem occupiedTriple (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (x y z : Fin v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hit : ∀ f,P f → BulkSeen T x f ∧ BulkSeen T y f ∧ BulkSeen T z f) :
    bulkMass T w P ≤ 8*R.price := by
  have split : 8*R.price=((R.price+R.price)+(R.price+R.price))+((R.price+R.price)+(R.price+R.price)) := by grind
  rw [split]
  apply bulk_mass_split R.toBulkPoints _ (BulkNew T x) (BulkOld T x) (fun f h => (hit f h).1)
  · apply bulk_mass_split R.toBulkPoints _ (BulkNew T y) (BulkOld T y) (fun f h => (hit f h.1).2.1)
    · apply bulk_mass_split R.toBulkPoints _ (BulkNew T z) (BulkOld T z) (fun f h => (hit f h.1.1).2.2)
      · exact R.three _ x y z xy xz yz (fun _ h => ⟨h.1.1.2,h.1.2,h.2⟩)
      · exact R.twoOneOld _ x y z xy (fun _ h => ⟨h.1.1.2,h.1.2,h.2⟩)
    · apply bulk_mass_split R.toBulkPoints _ (BulkNew T z) (BulkOld T z) (fun f h => (hit f h.1.1).2.2)
      · exact R.twoOneOld _ x z y xz (fun _ h => ⟨h.1.1.2,h.2,h.1.2⟩)
      · exact R.oneTwoOld _ x y z yz (fun _ h => ⟨h.1.1.2,h.1.2,h.2⟩)
  · apply bulk_mass_split R.toBulkPoints _ (BulkNew T y) (BulkOld T y) (fun f h => (hit f h.1).2.1)
    · apply bulk_mass_split R.toBulkPoints _ (BulkNew T z) (BulkOld T z) (fun f h => (hit f h.1.1).2.2)
      · exact R.twoOneOld _ y z x yz (fun _ h => ⟨h.1.2,h.2,h.1.1.2⟩)
      · exact R.oneTwoOld _ y x z xz (fun _ h => ⟨h.1.2,h.1.1.2,h.2⟩)
    · apply bulk_mass_split R.toBulkPoints _ (BulkNew T z) (BulkOld T z) (fun f h => (hit f h.1.1).2.2)
      · exact R.oneTwoOld _ z x y xy (fun _ h => ⟨h.2,h.1.1.2,h.1.2⟩)
      · exact R.noThreeOld _ x y z xy xz yz (fun _ h => ⟨h.1.1.2,h.1.2,h.2⟩)

theorem occupiedSlot (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (i : Fin g) (x y : Fin v) (xy : x≠y)
    (hit : ∀ f,P f → (S T[f.val].1).guest=i ∧ BulkNew T x f ∧ BulkSeen T y f) :
    bulkMass T w P ≤ 2*R.price := by
  rw [show 2*R.price=R.price+R.price by grind]
  apply bulk_mass_split R.toBulkPoints _ (BulkNew T y) (BulkOld T y) (fun f h => (hit f h).2.2)
  · apply R.two _ x y xy (.inl i)
    exact fun f h => ⟨decide_eq_true (hit f h.1).1,(hit f h.1).2.1,h.2⟩
  · exact R.oneGuestOld _ i x y (fun f h => ⟨(hit f h.1).1,(hit f h.1).2.1,h.2⟩)

theorem oneJob (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (a : Fin j) (x : Fin v)
    (hit : ∀ f,P f → a=T[f.val].1 ∧ BulkNew T x f) :
    bulkMass T w P ≤ R.price := by
  apply R.one _ x (fun b => decide (b=a))
  · unfold count
    rw [List.filter_eq,(List.nodup_finRange _).count,ite_eq_left (List.mem_finRange _)]
    simp
  · exact fun f h => ⟨decide_eq_true (hit f h).1.symm,(hit f h).2⟩

end BulkPressures
end BHPT.AtomPrep
