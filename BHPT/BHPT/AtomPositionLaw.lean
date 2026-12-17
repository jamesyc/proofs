module
public import BHPT.AtomResourceFibres

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {α β : Type}

noncomputable def eventMass (L : List α) (w : α→Rat) (P : α→Prop) : Rat := by
  classical
  exact (L.map fun x => if P x then w x else 0).sum

theorem event_mass_cover (L : List α) (F : List β) (w : α→Rat)
    (P : α→Prop) (Q : β→α→Prop) (pos : ∀ x∈L,0≤w x)
    (covers : ∀ x∈L,P x→∃ y∈F,Q y x) :
    eventMass L w P≤(F.map (eventMass L w ∘ Q)).sum := by
  classical
  unfold eventMass
  let m := fun y x => if Q y x then w x else 0
  change _≤(F.map (fun y => (L.map (m y)).sum)).sum
  rw [rat_sum_map_swap F L m]
  apply rat_sum_map_le
  intro x hx
  have p (y : β) (_ : y∈F) : 0≤m y x := by unfold m; split <;> first | exact pos x hx | exact Rat.le_refl
  by_cases g : P x
  · rw [ite_eq_left g]
    obtain ⟨y,hy,h⟩ := covers x hx g
    have l := one_mem_le_sum F (fun y => m y x) p hy
    simpa only [m,ite_eq_left h] using l
  · rw [ite_eq_right g]
    exact sum_nonneg F (fun y => m y x) p

theorem event_mass_le_uniform (L : List α) (F : List β) (w : α→Rat)
    (P : α→Prop) (Q : β→α→Prop) (pos : ∀ x∈L,0≤w x)
    (covers : ∀ x∈L,P x→∃ y∈F,Q y x) (d : Rat)
    (bound : ∀ y∈F,eventMass L w (Q y)≤d) :
    eventMass L w P≤(F.length:Rat)*d := by
  have u := rat_sum_map_le F (eventMass L w ∘ Q) (fun _ => d) bound
  rw [rat_sum_const] at u
  exact Rat.le_trans (event_mass_cover L F w P Q pos covers) u

theorem native_load_is_event {v m : Nat} (G : Hypergraph v m) (L : List (Fin m))
    (w : Fin m→Rat) (z : Fin v) :
    backupResourceLoad G L w z=eventMass L w (fun f => z∈G.support f) := by
  unfold backupResourceLoad eventMass
  exact congrArg List.sum (List.map_congr_left (fun x _ => by
    by_cases h : z∈G.support x <;> simp [h]))

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

/-- A genuine probability distribution on real candidate IDs of one
atom. The two essential inputs concern actual free positions;
resource-load control is derived below rather than assumed. -/
structure AtomPositionLaw (T : List (AtomChoice S)) (a : Fin j) (p q : Rat) where
  row : List (Fin T.length)
  weight : Fin T.length→Rat
  actual : Fin T.length→AtomRealization (S a)
  agrees : ∀ f∈row,T[f.val]=(⟨a,actual f⟩ : AtomChoice S)
  nonnegative : ∀ f∈row,0≤weight f
  total : (row.map weight).sum=1
  one : ∀ x z,eventMass row weight (fun f => (actual f).atFree x=z)≤p
  two : ∀ x y, x≠y→∀ z w,eventMass row weight
    (fun f => (actual f).atFree x=z ∧ (actual f).atFree y=w)≤q

theorem AtomPositionLaw.slot_load {T : List (AtomChoice S)} {a : Fin j} {p q : Rat}
    (P : AtomPositionLaw T a p q) (z : Fin v) :
    backupResourceLoad (atomChoiceHypergraph T) P.row P.weight (freeSlotToken j (S a).guest z)≤
      ((S a).free:Rat)*p := by
  rw [native_load_is_event,←List.length_finRange (n := (S a).free)]
  apply event_mass_le_uniform _ (List.finRange (S a).free) _ _
    (fun x f => (P.actual f).atFree x=z) P.nonnegative _ p (fun x _ => P.one x z)
  intro f hf hz
  change freeSlotToken j (S a).guest z∈(T[f.val]).2.footprint (T[f.val]).1 at hz
  rw [P.agrees f hf] at hz
  have h := ((P.actual f).exact_guest_slot a (S a).guest z).mp hz
  obtain ⟨x,px⟩ := (P.actual f).slot_role h.2
  exact ⟨x,List.mem_finRange _,px⟩

private def roleOptions (k : Nat) : List (Bool×Fin k) :=
  ((List.finRange k).map (fun x => (false,x)))++((List.finRange k).map (fun x => (true,x)))

private theorem role_options_length (k : Nat) : (roleOptions k).length=2*k := by
  simp only [roleOptions,List.length_append,List.length_map,List.length_finRange]
  omega

theorem AtomPositionLaw.edge_one_load {T : List (AtomChoice S)} {a : Fin j} {p q : Rat}
    (P : AtomPositionLaw T a p q) (shape : (S a).freeIncident) (e : Edge v) :
    backupResourceLoad (atomChoiceHypergraph T) P.row P.weight (physicalToken j e)≤
      ((2*(S a).free:Nat):Rat)*p := by
  rw [native_load_is_event,←role_options_length]
  let Q := fun (x : Bool×Fin (S a).free) f => (P.actual f).atFree x.2=(if x.1 then e.high else e.low)
  refine event_mass_le_uniform _ (roleOptions (S a).free) _ _ Q P.nonnegative ?_ p ?_
  · intro f hf he
    change physicalToken j e∈(T[f.val]).2.footprint (T[f.val]).1 at he
    rw [P.agrees f hf] at he
    obtain ⟨x,hx⟩ := (P.actual f).physical_one_role shape (((P.actual f).exact_physical a e).mp he)
    rcases hx with left|right
    · exact ⟨(false,x),List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩),left⟩
    · exact ⟨(true,x),List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩),right⟩
  · intro x _
    exact P.one _ _

private def rolePairs (k : Nat) : List (Fin k×Fin k) :=
  (List.finRange k).flatMap fun x => (List.finRange k).map (fun y => (x,y))

private theorem role_pairs_length (k : Nat) : (rolePairs k).length=k*k := by
  simp only [rolePairs,List.length_flatMap,List.length_map,List.length_finRange,DegreeLedger.sum_map_const]

theorem AtomPositionLaw.edge_two_load {T : List (AtomChoice S)} {a : Fin j} {p q : Rat}
    (P : AtomPositionLaw T a p q) (q0 : 0≤q) (e : Edge v)
    (away : (backupFixed (S := S) a).any (backupTouches e)=false) :
    backupResourceLoad (atomChoiceHypergraph T) P.row P.weight (physicalToken j e)≤
      (((S a).free*(S a).free:Nat):Rat)*q := by
  have low : e.low∉backupFixed (S := S) a := by
    intro h
    have h' : (backupFixed (S := S) a).any (backupTouches e)=true :=
      List.any_eq_true.mpr ⟨e.low,h,by simp [backupTouches]⟩
    rw [h'] at away
    cases away
  have high : e.high∉backupFixed (S := S) a := by
    intro h
    have h' : (backupFixed (S := S) a).any (backupTouches e)=true :=
      List.any_eq_true.mpr ⟨e.high,h,by simp [backupTouches]⟩
    rw [h'] at away
    cases away
  rw [native_load_is_event,←role_pairs_length]
  let Q := fun (x : Fin (S a).free×Fin (S a).free) f =>
    x.1≠x.2 ∧ (P.actual f).atFree x.1=e.low ∧ (P.actual f).atFree x.2=e.high
  refine event_mass_le_uniform _ (rolePairs (S a).free) _ _ Q P.nonnegative ?_ q ?_
  · intro f hf he
    change physicalToken j e∈(T[f.val]).2.footprint (T[f.val]).1 at he
    rw [P.agrees f hf] at he
    obtain ⟨x,y,hxy,hx,hy⟩ := (P.actual f).physical_two_roles (((P.actual f).exact_physical a e).mp he) low high
    exact ⟨(x,y),List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩,
      hxy,hx,hy⟩
  · intro x _
    by_cases h : x.1=x.2
    · have no : ∀ f∈P.row,¬Q x f := fun f hf h' => h'.1 h
      have z : eventMass P.row P.weight (Q x)=0 := by
        unfold eventMass
        calc
          _ = (P.row.map (fun _ => (0:Rat))).sum := by
            apply congrArg List.sum
            exact List.map_congr_left (fun f hf => by simp only [ite_eq_right (no f hf)])
          _ = 0 := by rw [rat_sum_const,Rat.mul_zero]
      rw [z]
      exact q0
    · have Q' : Q x = (fun f => (P.actual f).atFree x.1=e.low ∧ (P.actual f).atFree x.2=e.high) := by
        funext f
        apply propext
        exact ⟨And.right,fun y => ⟨h,y⟩⟩
      rw [Q']
      exact P.two _ _ h _ _

def AtomPositionLaw.toBackup (T : List (AtomChoice S)) (a : Fin j) (K : Nat) (small : (S a).free≤K)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q) (P : AtomPositionLaw T a p q) (shape : (S a).freeIncident) :
    NativeBackupLaw T a (((2*K:Nat):Rat)*p) (((K*K:Nat):Rat)*q) where
  row := P.row
  weight := P.weight
  nonnegative := P.nonnegative
  total := P.total
  ownership := fun f hf => congrArg Sigma.fst (P.agrees f hf)
  slotLoad z := Rat.le_trans (P.slot_load z) (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show (S a).free≤2*K by omega)) p0)
  attachmentLoad e _ := Rat.le_trans (P.edge_one_load shape e) (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left 2 small)) p0)
  internalLoad e h := Rat.le_trans (P.edge_two_load q0 e h) (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul small small)) q0)

end BHPT.AtomPrep
