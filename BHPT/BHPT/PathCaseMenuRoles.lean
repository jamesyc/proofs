module
public import BHPT.PathCaseNativePayment
public import BHPT.AtomBulkFinishResources

@[expose] public section

/-! Physical/slot prices before any reserve coloring. The price of
a resource is the sum of the true role cylinders of the full legal
path table, with no additional independence assertion. -/
namespace BHPT.PathCase.PieceRoster
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary BHPT.AtomPrep.BulkPattern
open BHPT.PathCase.NativeSplit

variable {v g j : Nat} {G : Graph v} (D : PieceRoster G g j)
variable (pos : ∀ a,0<D.free a)

noncomputable def average (a : Fin j) (f : AtomRealization (D.templates a)→Rat) : Rat :=
  (((D.job a).actualCandidates (pos a)).map f).sum / (D.tableSize pos a:Rat)

theorem average_scale (a : Fin j) (K : Rat) (f : AtomRealization (D.templates a)→Rat) :
    D.average pos a (fun R => K*f R)=K*D.average pos a f := by
  rw [average,rat_sum_map_scale,average,Rat.div_def,Rat.div_def,Rat.mul_assoc]

theorem average_add (a : Fin j) (f h : AtomRealization (D.templates a)→Rat) :
    D.average pos a (fun R => f R+h R)=D.average pos a f+D.average pos a h := by
  simp only [average,rat_sum_map_add,Rat.div_def,Rat.add_mul]

theorem average_zero (a : Fin j) : D.average pos a (fun _ => 0)=0 := by
  simp only [average,rat_sum_const,Rat.mul_zero,Rat.div_def,Rat.zero_mul]

theorem average_sum {α : Type} (L : List α) (a : Fin j)
    (f : α→AtomRealization (D.templates a)→Rat) :
    D.average pos a (fun R => (L.map fun i => f i R).sum) =
      (L.map fun i => D.average pos a (f i)).sum := by
  induction L with
  | nil => exact D.average_zero pos a
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [D.average_add,ih]

theorem average_indicator (a : Fin j) (f : AtomRealization (D.templates a)→Bool) :
    D.average pos a (fun R => indicator (f R)) =
      ((((D.job a).actualCandidates (pos a)).countP f:Nat):Rat)/(D.tableSize pos a:Rat) := by
  unfold average indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,List.countP_eq_length_filter]

private theorem sum_flat {α β : Type} (L : List α) (f : α→List β) (w : β→Rat) :
    ((L.flatMap f).map w).sum=(L.map fun a => ((f a).map w).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

noncomputable def total (f : AtomChoice D.templates→Rat) : Rat :=
  ((List.finRange (D.table pos).length).map fun i => D.uniformWeight pos i*f ((D.table pos).get i)).sum

theorem total_jobs (f : AtomChoice D.templates→Rat) :
    D.total pos f=((List.finRange j).map fun a => D.average pos a (fun R => f ⟨a,R⟩)).sum := by
  let H := D.table pos
  let u (z : AtomChoice D.templates) := (D.tableSize pos z.1:Rat)⁻¹*f z
  have fin : (List.finRange H.length).map H.get=H := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have e : D.total pos f=(H.map u).sum := by
    rw [←fin,List.map_map]
    rfl
  rw [e,show H=D.table pos from rfl,PieceRoster.table,sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [List.map_map,average,Rat.div_def,Rat.mul_comm,←rat_sum_map_scale]
  rfl

theorem load_total (x : BulkSite v g j) :
    baseLoad (D.table pos) (D.uniformWeight pos) x =
      D.total pos (fun a => indicator (uses x a)) := by
  rw [baseLoad,rowStock,tracked_initial_support,sum_filter_as_ite,total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (if uses x ((D.table pos).get i) then _ else _) =
    D.uniformWeight pos i*indicator (uses x ((D.table pos).get i))
  cases uses x ((D.table pos).get i) <;> simp [indicator]

noncomputable def role (a : Fin j) (i : Fin (D.free a)) (x : Fin v) : Rat :=
  D.average pos a (fun R => indicator (fits (single (D.free a) i.val x) R.tuple))

noncomputable def arc (a : Fin j) (e : Edge ((D.templates a).free+(D.templates a).fixed))
    (x y : Fin v) : Rat :=
  D.average pos a (fun R => patternScore (edgeWord (D.templates a) e x y) R.tuple)

noncomputable def slotPrice (i : Fin g) (x : Fin v) : Rat :=
  ((List.finRange j).map fun a => ((List.finRange (D.free a)).map fun t =>
    if (D.templates a).guest=i then D.role pos a t x else 0).sum).sum

noncomputable def edgePrice (e : Edge v) : Rat :=
  ((List.finRange j).map fun a => ((D.templates a).graph.edges.map fun t =>
    D.arc pos a t e.low e.high+D.arc pos a t e.high e.low).sum).sum

theorem slot_price_exact (i : Fin g) (x : Fin v) :
    baseLoad (D.table pos) (D.uniformWeight pos) (freeSlotToken j i x)=D.slotPrice pos i x := by
  rw [D.load_total,D.total_jobs,slotPrice]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have h (R : AtomRealization (D.templates a)) :
      indicator (uses (freeSlotToken j i x) (⟨a,R⟩ : AtomChoice D.templates)) =
        ((List.finRange (D.free a)).map fun t =>
          if (D.templates a).guest=i then
            indicator (fits (single (D.free a) t.val x) R.tuple) else 0).sum := by
    have e := (slot_sum R i x).symm
    simpa [uses,indicator,R.exact_guest_slot] using e
  rw [show (fun R : AtomRealization (D.templates a) =>
      indicator (uses (freeSlotToken j i x) (⟨a,R⟩ : AtomChoice D.templates)))=_ from funext h,
    D.average_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  by_cases e : (D.job a).guest=i
  · simp only [e,ite_true,role]
  · simpa only [e,ite_false] using D.average_zero pos a

theorem edge_price_exact (inc : ∀ a,(D.templates a).freeIncident) (e : Edge v) :
    baseLoad (D.table pos) (D.uniformWeight pos) (physicalToken j e)=D.edgePrice pos e := by
  rw [D.load_total,D.total_jobs,edgePrice]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have h (R : AtomRealization (D.templates a)) :
      indicator (uses (physicalToken j e) (⟨a,R⟩ : AtomChoice D.templates)) =
        ((D.templates a).graph.edges.map fun t =>
          patternScore (edgeWord (D.templates a) t e.low e.high) R.tuple+
          patternScore (edgeWord (D.templates a) t e.high e.low) R.tuple).sum := by
    rw [edge_sum R (inc a)]
    simp [uses,indicator,R.exact_physical]
  rw [show (fun R : AtomRealization (D.templates a) =>
      indicator (uses (physicalToken j e) (⟨a,R⟩ : AtomChoice D.templates)))=_ from funext h,
    D.average_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact D.average_add pos a _ _


theorem load_from_prices {K c : Nat} {D0 : Rat}
    (order : 0<v) (constant : 0≤D0)
    (rk : ∀ a,D.free a≤K) (stocks : ∀ a,0<D.tableSize pos a)
    (lower : ∀ a,((v^D.free a:Nat):Rat)≤D0*(D.tableSize pos a:Rat))
    (attached : ∀ a,(D.templates a).attached) (incident : ∀ a,(D.templates a).freeIncident)
    (fixed : ∀ a,(D.templates a).fixed≤2) (guests : g≤2*v) (boundary : BulkBoundaryCap D.templates c)
    (τ : Rat) (τ0 : 0≤τ) (τ1 : τ≤1)
    (sPrice : ∀ i x,D.slotPrice pos i x≤1-τ) (ePrice : ∀ e,D.edgePrice pos e≤1-τ) :
    BulkPressures (D.table pos) (D.uniformWeight pos) K c D0 1 ∧
      ∀ x,(∀ a,x≠jobToken a) → baseLoad (D.table pos) (D.uniformWeight pos) x≤1-τ := by
  have unit := D.uniform_mass pos stocks
  have P x (h : ∀ a,x≠jobToken a) :
      baseLoad (D.table pos) (D.uniformWeight pos) x≤1-τ := by
    by_cases used : ∃ f,bulkUses (D.table pos) x f
    · obtain ⟨f,hf⟩ := used
      rcases bulkKind_of_uses hf with ⟨j,eq⟩ | ⟨i,y,rfl⟩ | ⟨e,rfl⟩
      · exact False.elim (h j eq)
      · rw [D.slot_price_exact]
        exact sPrice i y
      · rw [D.edge_price_exact pos incident]
        exact ePrice e
    · have u : tracked (initial (atomChoiceHypergraph (D.table pos))) x=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro f hf
        exact used ⟨f,(tracked_mem.mp hf).2⟩
      rw [baseLoad,rowStock,u,List.map_nil,List.sum_nil]
      grind
  refine ⟨⟨D.uniformPoints pos K D0 order constant rk stocks lower,attached,incident,fixed,?_,guests,boundary⟩,P⟩
  intro x
  by_cases h : ∃ j,x=jobToken j
  · obtain ⟨j,rfl⟩ := h
    rw [normalized_atom_stock _ _ (fun a => by rw [unit]; decide)]
    exact Rat.le_refl
  · rw [unit_normalization _ _ unit]
    exact Rat.le_trans (P x (fun a e => h ⟨a,e⟩)) (by grind)

end BHPT.PathCase.PieceRoster
