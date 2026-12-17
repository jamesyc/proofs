module
public import BHPT.PathChestSlotBoundary
public import BHPT.PathCaseFDelete

@[expose] public section

/-! Uniform table certification for the native menu. The physical
and per-guest bounds are paid before the menu is sampled. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary NativeSplit

theorem run_backup_count {v k : Nat} {H : Graph v} (T : Run H k) (x : Fin v) :
    count T.edges (fun e => backupTouches e x)=edgeIncidence x T.edges := by
  have eq : (fun e => backupTouches e x)=Graph.incident x := by
    funext e; simp [backupTouches,Graph.incident,eq_comm]
  rw [eq]; rfl

theorem piece_degree {v g : Nat} {H : Graph v} (J : Piece H g 6)
    (R : AtomRealization J.template) (x : Fin v) :
    count R.edges (fun e => backupTouches e x)≤
      (if x∈R.slots then 6+1 else 0)+(if x∈[J.start,J.stop] then 2 else 0) := by
  rw [←Piece.run_edges J,run_backup_count]
  have h := (J.run R).incidence_le_two x
  by_cases hx : x∈R.slots
  · rw [ite_eq_left hx]; omega
  by_cases e : x∈[J.start,J.stop]
  · rw [ite_eq_left e]; omega
  have away : (J.run R).visits x=false := by
    apply Bool.eq_false_iff.mpr
    intro visits
    obtain ⟨i,eq⟩ := ((J.run R).visits_iff x).mp visits
    by_cases a : i=0
    · rw [a,Piece.run_start] at eq
      exact e (List.mem_cons.mpr (.inl eq.symm))
    by_cases z : i=Fin.last 7
    · rw [z,Piece.run_finish] at eq
      exact e (List.mem_cons.mpr (.inr (List.mem_singleton.mpr eq.symm)))
    have sa : i.val≠0 := fun q => a (Fin.ext q)
    have sz : i.val≠7 := fun q => z (Fin.ext q)
    exact hx (J.interior_room R ⟨i,by omega,by omega,eq⟩)
  rw [Run.incidence_zero_of_away _ _ away]; omega

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {w d l h : Rat} {W : Option Bool→CountWindow}

theorem physical_degree (a : AtomChoice E.roster.templates) (x : Fin (hostOrder b)) :
    count a.2.edges (fun e => backupTouches e x)≤
      (if x∈a.2.slots then 6+1 else 0)+(if x∈backupFixed (S:=E.roster.templates) a.1 then 2 else 0) := by
  rw [ends_are_fixed]
  exact piece_degree (originPiece E a.1) a.2 x

theorem six_attached (a : Fin t) : (E.roster.templates a).attached := by
  change 0<6 ∧ ∀ i : Fin 2,∃ e∈(lineGraph 6).edges,e.high=Fin.natAdd 6 i
  constructor
  · decide
  intro i
  have h : ∀ a : Fin 2, (lineEdge 6 (if a.val=0 then 0 else 6)).high=Fin.natAdd 6 a := by decide
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,h i⟩

theorem six_incident (a : Fin t) : (E.roster.templates a).freeIncident := by
  change ∀ e∈(lineGraph 6).edges,e.low.val<6 ∨ e.high.val<6
  decide

theorem six_unit (H : PressureInput E w d l h W) :
    ∀ a,atomRawMass (E.roster.table (six_free E)) a (E.roster.uniformWeight (six_free E))=1 :=
  E.roster.uniform_mass (six_free E) (fun a => table_nonempty _ (H.pools a))

theorem six_pressures {r : Nat} {D τ jobs hits : Rat}
    (H : PressureInput E w d l h W) (D0 : 0≤D) (τ0 : 0≤τ) (τ1 : τ≤1)
    (floor : (((hostOrder b)^6:Nat):Rat) ≤ D*(l^6*(w^6*d^7)))
    (guests : m≤2*hostOrder b) (r0 : 1≤r) (scat : scatteredEnds E r)
    (info : SlotInventory E jobs hits) (slots : slotCost w d l h jobs hits≤1-τ)
    (caps : ∀ k,(W k).upper w d l h≤1-τ) :
    BulkPressures (E.roster.table (six_free E)) (E.roster.uniformWeight (six_free E)) 6 r D 1 ∧
      ∀ x,(∀ a,x≠jobToken a) →
      baseLoad (E.roster.table (six_free E)) (E.roster.uniformWeight (six_free E)) x≤1-τ := by
  apply E.roster.load_from_prices (six_free E) (by unfold hostOrder; omega) D0
    (fun _ => Nat.le_refl 6) (fun a => table_nonempty _ (H.pools a)) _
    (six_attached E) (six_incident E) (fun _ => Nat.le_refl 2) guests
    (e_boundary E r0 scat) τ τ0 τ1 (slot_price_cap E H τ1 info slots) (physical_price_cap E H τ1 caps)
  intro a
  change _ ≤ D*(((originPiece E a).actualCandidates (by decide)).length:Rat)
  rw [Piece.actualCandidates_length]
  exact Rat.le_trans floor (Rat.mul_le_mul_of_nonneg_left (table_band _ (H.pools a)).1 D0)

end BHPT.PathCase.StageG
