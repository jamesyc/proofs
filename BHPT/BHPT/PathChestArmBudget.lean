module
public import BHPT.PathChestArmRoster

@[expose] public section

/-! Construct the raw packet workload from price bills; prices for
non-edges are not requested. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

theorem piece_degree {v g : Nat} {H : Graph v} (J : Piece H g 3)
    (R : AtomRealization J.template) (x : Fin v) :
    count R.edges (fun e => backupTouches e x)≤
      (if x∈R.slots then 3+1 else 0)+(if x∈[J.start,J.stop] then 2 else 0) := by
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
    by_cases z : i=Fin.last 4
    · rw [z,Piece.run_finish] at eq
      exact e (List.mem_cons.mpr (.inr (List.mem_singleton.mpr eq.symm)))
    have sa : i.val≠0 := fun q => a (Fin.ext q)
    have sz : i.val≠4 := fun q => z (Fin.ext q)
    exact hx (J.interior_room R ⟨i,by omega,by omega,eq⟩)
  rw [Run.incidence_zero_of_away _ _ away]; omega


theorem degree (a : AtomChoice D.roster.templates) (x : V) :
    count a.2.edges (fun e => backupTouches e x)≤
      (if x∈a.2.slots then 3+1 else 0)+(if x∈backupFixed (S:=D.roster.templates) a.1 then 2 else 0) := by
  let Z := jobs D a.1
  have eq : backupFixed (S:=D.roster.templates) a.1=[Z.start,Z.stop] := by
    change ((List.finRange 2).map (fun s : Fin 2 =>
      if s.val=0 then Z.start else Z.stop))=_
    rw [show List.finRange 2=[0,1] by decide]; rfl
  rw [eq]
  exact piece_degree Z a.2 x

theorem incident (a : Fin (DBook.keys j q).length) :
    (D.roster.templates a).freeIncident := by
  change ∀ e∈(lineGraph 3).edges,e.low.val<3 ∨ e.high.val<3
  decide

theorem attached (a : Fin (DBook.keys j q).length) :
    (D.roster.templates a).attached := by
  change 0<3 ∧ ∀ i : Fin 2,∃ e∈(lineGraph 3).edges,e.high=Fin.natAdd 3 i
  refine ⟨by decide,?_⟩
  intro i
  have h : ∀ a : Fin 2, (lineEdge 3 (if a.val=0 then 0 else 3)).high=Fin.natAdd 3 a := by decide
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,h i⟩

abbrev free (a : Fin (DBook.keys j q).length) : 0<D.roster.free a :=
  Chain.free (jobs D) a

theorem no_edge (e : Edge (hostOrder b)) (he : e∉G.edges) : Chain.realLoad (jobs D) e=0 := by
  rw [Chain.realLoad,PieceRoster.load_total,PieceRoster.total_jobs]
  have z (a : Fin (DBook.keys j q).length) (R : AtomRealization ((Chain.roster (jobs D)).templates a)) :
      indicator (uses (physicalToken (DBook.keys j q).length e) (⟨a,R⟩ : AtomChoice (Chain.roster (jobs D)).templates))=0 := by
    have no : e∉R.edges := fun m => he (((jobs D a).run R).edges_sub
      ((Piece.run_edges _ _).symm ▸ m))
    simp [indicator,uses,R.exact_physical,no]
  simp only [z,PieceRoster.average_zero,rat_sum_const,Rat.mul_zero]

variable {w d l h ρ κ e : Rat}

def Bands (w d l h : Rat) : Prop := ∀ a,Chain.PoolWindow (jobs D a) w d l h

structure Gates (w d l h ρ κ e : Rat) : Prop where
  edges : ∀ E∈G.edges, 1-ρ-e ≤ Chain.roleBill (jobs D) w d l h E ∧
    Chain.roleBill (jobs D) w d h l E ≤ 1-ρ+e
  slots : ∀ i x,D.free i x=true →
    1-κ-e≤Chain.slotBill (jobs D) w d l h (D.guest i) x ∧
    Chain.slotBill (jobs D) w d h l (D.guest i) x≤1-κ+e

theorem visible (bands : Bands D w d l h) (gates : Gates D w d l h ρ κ e) :
    DVisible D (remain (D.roster.table (free D)) (D.roster.uniformWeight (free D))) ρ κ e := by
  constructor
  · intro a ha
    change Near (1-Chain.realLoad (jobs D) a) ρ e
    obtain ⟨lo,hi⟩ := gates.edges a ha
    obtain ⟨u,v⟩ := Chain.real_load_band (jobs D) (jobs_sealed D) bands a ha
    exact ⟨by grind only,by grind only⟩
  · intro i x hx
    unfold remain
    rw [D.roster.slot_price_exact]
    change Near (1-(Chain.roster (jobs D)).slotPrice (Chain.free (jobs D)) (D.guest i) x) κ e
    obtain ⟨lo,hi⟩ := gates.slots i x hx
    obtain ⟨u,v⟩ := Chain.slot_load_band (jobs D) (jobs_sealed D) bands (D.guest i) x
    exact ⟨by grind only,by grind only⟩

theorem slot_absent (p : Fin m) (x : V) (unavailable : ¬∃ i,D.guest i=p ∧ D.free i x=true)
    (w d l h : Rat) : Chain.slotBill (jobs D) w d l h p x=0 := by
  rw [slot_bill_roster]
  have off (i : Fin j) : ¬(D.guest i=p ∧ D.free i x=true) := fun h => unavailable ⟨i,h⟩
  simp only [ite_eq_right (off _),rat_sum_const,Rat.mul_zero]

theorem pressures {r : Nat} {P τ : Rat} (bands : Bands D w d l h)
    (gates : Gates D w d l h ρ κ e)
    (p0 : 0≤P) (τ0 : 0≤τ) (τ1 : τ≤1) (e1 : τ+e≤ρ) (s1 : τ+e≤κ)
    (floor : (((hostOrder b)^3:Nat):Rat) ≤ P*(l^3*(w^3*d^4)))
    (guests : m≤2*hostOrder b) (r0 : 1≤r) (spread : ∀ x y,DHall.hits D.links x y≤r) :
    BulkPressures (D.roster.table (free D)) (D.roster.uniformWeight (free D)) 3 (2*r) P 1 ∧
      ∀ x,(∀ a,x≠jobToken a) →
      baseLoad (D.roster.table (free D)) (D.roster.uniformWeight (free D)) x≤1-τ := by
  apply D.roster.load_from_prices (free D) (by unfold hostOrder; omega) p0
    (fun _ => Nat.le_refl 3) (fun a => Chain.table_nonempty (jobs D a) (bands a)) _
    (attached D) (incident D) (fun _ => Nat.le_refl 2) guests
    (D.boundary r r0 spread) τ τ0 τ1
  · intro p x
    refine Rat.le_trans (Chain.slot_load_band (jobs D) (jobs_sealed D) bands p x).2 ?_
    by_cases avail : ∃ i,D.guest i=p ∧ D.free i x=true
    · obtain ⟨i,rfl,hx⟩ := avail
      exact Rat.le_trans (gates.slots i x hx).2 (by grind only)
    rw [slot_absent D p x avail]
    grind only
  · intro E
    rw [←D.roster.edge_price_exact _ (incident D)]
    change Chain.realLoad (jobs D) E≤1-τ
    by_cases active : E∈G.edges
    · exact Rat.le_trans (Chain.real_load_band (jobs D) (jobs_sealed D) bands E active).2
        (Rat.le_trans (gates.edges E active).2 (by grind only))
    rw [no_edge D E active]
    grind only
  intro a
  change _ ≤ P*(((jobs D a).actualCandidates (by decide)).length:Rat)
  rw [Piece.actualCandidates_length]
  exact Rat.le_trans floor (Rat.mul_le_mul_of_nonneg_left (Chain.table_band _ (bands a)).1 p0)

end BHPT.PathCase.StageG.Arm
