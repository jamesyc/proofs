module
public import BHPT.PathCasePressure
public import BHPT.PathCaseUniformMenu

@[expose] public section

/-! Split genuine matching atoms by their actual physical and guest-slot
tokens. A job's own token is not a reserve bit. Reindexing the positive
table leaves each true raw job mass exactly the finite weighted tape
read, not a probability of an independently reconstructed tuple. -/

namespace BHPT.PathCase.NativeSplit
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary BHPT.PathCase.WeightedSplit

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}
variable (T : List (AtomChoice S)) (w : Fin T.length→Rat) (w0 : ∀ a,0≤w a)

abbrev Site := BulkSite v g j

def support (f : Fin T.length) : List (BulkSite v g j) :=
  (T.get f).2.footprint (T.get f).1 |>.tail

theorem support_nd (f : Fin T.length) : (support T f).Nodup := by
  change ((T.get f).2.footprint (T.get f).1).tail.Nodup
  exact (List.nodup_cons.mp ((T.get f).2.footprint_distinct (T.get f).1)).2

theorem support_contains {f : Fin T.length} {x : BulkSite v g j} :
    x∈support T f ↔ bulkUses T x f ∧ x≠jobToken (T.get f).1 := by
  have p := List.nodup_cons.mp ((T.get f).2.footprint_distinct (T.get f).1)
  change x∈support T f ↔ x∈jobToken (T.get f).1::support T f ∧ _
  constructor
  · intro m
    exact ⟨List.mem_cons_of_mem _ m,fun e => p.1 (e ▸ m)⟩
  · intro h
    exact (List.mem_cons.mp h.1).resolve_left h.2

theorem support_no_self_job (f : Fin T.length) (a : Fin j) :
    jobToken (v:=v) (g:=g) a∉support T f := by
  intro h
  have e := (support_contains T).mp h
  have a0 := bulkJob.mp e.1
  exact e.2 (congrArg (jobToken (v:=v) (g:=g)) a0)

def keepsColor (ω : BulkSite v g j→Bool) (b : Bool) (f : Fin T.length) : Bool :=
  (support T f).all fun x => ω x==b

def sources (ω : BulkSite v g j→Bool) (b : Bool) : List (Fin T.length) :=
  (List.finRange T.length).filter (keepsColor T ω b)

def table (ω : BulkSite v g j→Bool) (b : Bool) : List (AtomChoice S) :=
  (sources T ω b).map T.get

def sourceAt (ω : BulkSite v g j→Bool) (b : Bool) (f : Fin (table T ω b).length) :
    Fin T.length := (sources T ω b).get ⟨f.val,by simpa [table] using f.isLt⟩

theorem table_at (ω : BulkSite v g j→Bool) (b : Bool) (f : Fin (table T ω b).length) :
    (table T ω b).get f=T.get (sourceAt T ω b f) := by
  have k : f.val<((sources T ω b).map T.get).length := f.isLt
  change ((sources T ω b).map T.get)[f.val]'k=T.get ((sources T ω b).get _)
  rw [List.getElem_map]
  rfl

theorem source_at_mem (ω : BulkSite v g j→Bool) (b : Bool) (f : Fin (table T ω b).length) :
    sourceAt T ω b f∈sources T ω b := List.get_mem ..

theorem table_nodup (nd : T.Nodup) (ω : BulkSite v g j→Bool) (b : Bool) :
    (table T ω b).Nodup := by
  apply List.pairwise_map.mpr
  exact ((List.nodup_finRange _).filter _).imp fun ne h =>
    ne (Fin.ext ((List.Nodup.getElem_inj nd).mp h))

theorem table_uses (ω : BulkSite v g j→Bool) (b : Bool) (f : Fin (table T ω b).length)
    (x : BulkSite v g j) (hx : x∈support (table T ω b) f) : ω x=b := by
  have e := (List.mem_filter.mp (source_at_mem T ω b f)).2
  have eq : support (table T ω b) f = support T (sourceAt T ω b f) := by
    unfold support
    rw [table_at]
  exact beq_iff_eq.mp (List.all_eq_true.mp e x (eq ▸ hx))

def rawWeight (ω : BulkSite v g j→Bool) (p : Rat) (b : Bool) (f : Fin (table T ω b).length) : Rat :=
  w (sourceAt T ω b f)/(matchingBit p b)^(support T (sourceAt T ω b f)).length

include w0 in
theorem raw_nonneg (ω : BulkSite v g j→Bool) (p : Rat) (b : Bool)
    (q : 0<matchingBit p b) (f : Fin (table T ω b).length) :
    0≤rawWeight T w ω p b f :=
  Rat.mul_nonneg (w0 _) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos q)))

theorem collect_source (ω : BulkSite v g j→Bool) (b : Bool) :
    (List.finRange (table T ω b).length).map (sourceAt T ω b)=sources T ω b := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange]
    simp only [table,List.length_map]
  · intro i a a'
    simp [sourceAt,List.getElem_finRange]

/-- One watched row may be a job or a physical/slot resource.
Its selector is frozen on the actual atom, before the color draw. -/
def locate (sel : AtomChoice S→Bool) : List (Fin T.length) :=
  (List.finRange T.length).filter fun f => sel (T.get f)

def actualMass (ω : BulkSite v g j→Bool) (p : Rat) (b : Bool) (sel : AtomChoice S→Bool) : Rat :=
  ((locate (table T ω b) sel).map (rawWeight T w ω p b)).sum

theorem score_exact_on (ω : BulkSite v g j→Bool) (p : Rat) (b : Bool)
    (q : ∀ a,0<matchingBit p a) (sel : AtomChoice S→Bool) :
    actualMass T w ω p b sel =
      score (terms (support T) w w0 p ⟨b,locate T sel,none⟩ q) ω := by
  let ids := List.finRange (table T ω b).length
  let on (f : Fin T.length) := sel (T.get f)
  let wt (f : Fin T.length) := w f/(matchingBit p b)^(support T f).length
  have e : locate (table T ω b) sel = ids.filter (on ∘ sourceAt T ω b) := by
    unfold locate
    apply List.filter_congr
    intro f _
    simp only [Function.comp_apply,on,table_at]
  have s : ((ids.filter (on ∘ sourceAt T ω b)).map (wt ∘ sourceAt T ω b)).sum =
      (((locate T sel).filter (keepsColor T ω b)).map wt).sum := by
    rw [←List.map_map,←List.filter_map,collect_source]
    unfold sources locate
    rw [List.filter_filter,List.filter_filter]
    congr 2
    apply List.filter_congr
    intro a _
    simp [on,Bool.and_comm]
  unfold actualMass
  rw [e]
  change ((ids.filter (on ∘ sourceAt T ω b)).map (wt ∘ sourceAt T ω b)).sum = _
  rw [s]
  unfold score terms
  simp only [List.map_map]
  have bits (f : Fin T.length) : takes ((support T f).map fun x => (x,b)) ω = keepsColor T ω b f := by
    apply Bool.eq_iff_iff.mpr
    simp only [takes_color,keepsColor,List.all_eq_true,beq_iff_eq]
  have eq (f : Fin T.length) :
      (tilt p b (support T f) (w f) (w0 f) (q b)).score ω =
      if keepsColor T ω b f then wt f else 0 := by
    simp only [TestTerm.score,tilt,bits,wt]
    cases keepsColor T ω b f <;> simp [indicator]
  change _ = ((locate T sel).map fun f => (tilt p b (support T f) (w f) (w0 f) (q b)).score ω).sum
  rw [List.map_congr_left (fun f _ => eq f),←sum_filter_as_ite]

theorem raw_job_mass (ω : BulkSite v g j→Bool) (p : Rat) (b : Bool)
    (q : ∀ a,0<matchingBit p a) (job : Fin j) :
    atomRawMass (table T ω b) job (rawWeight T w ω p b) =
      score (terms (support T) w w0 p ⟨b,jobCandidateIDs T job,none⟩ q) ω := by
  exact score_exact_on T w w0 ω p b q (fun A => decide (job=A.1))

def uses (x : BulkSite v g j) (A : AtomChoice S) : Bool :=
  decide (x∈A.2.footprint A.1)

theorem stock_actual (ω : BulkSite v g j→Bool) (p : Rat) (b : Bool) (x : BulkSite v g j) :
    rowStock (initial (atomChoiceHypergraph (table T ω b))) x (rawWeight T w ω p b) =
      actualMass T w ω p b (uses x) := by
  rw [rowStock,tracked_initial_support]
  rfl

/-- Conditioning on the tested resource only divides by the single bit
probability. Every other resource remains an honest tape read. -/
theorem stock_color (ω : BulkSite v g j→Bool) (p : Rat) (b : Bool)
    (pos : ∀ a,0<matchingBit p a) (x : BulkSite v g j)
    (notJob : ∀ a,x≠jobToken a) :
    matchingBit p b *
      rowStock (initial (atomChoiceHypergraph (table T ω b))) x (rawWeight T w ω p b) =
    if ω x=b then
      score (terms (support T) w w0 p ⟨b,locate T (uses x),some x⟩ pos) ω else 0 := by
  rw [stock_actual,score_exact_on T w w0 _ _ _ pos]
  have hit (f : Fin T.length) (m : f∈locate T (uses x)) : x∈support T f := by
    apply (support_contains T).mpr
    have h : uses x (T.get f)=true := (List.mem_filter.mp m).2
    have e : x∈(T.get f).2.footprint (T.get f).1 := of_decide_eq_true h
    exact ⟨e,notJob _⟩
  unfold score terms
  simp only [List.map_map,Function.comp_def,omitSite]
  rw [←rat_sum_map_scale]
  by_cases h : ω x=b
  · rw [ite_eq_left h]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f m
    simpa only [h,ite_true,omitSite] using omit_score p b (pos b) (support T f) (support_nd T f)
      x (hit f m) (w f) (w0 f) ω
  · rw [ite_eq_right h]
    have e : ((locate T (uses x)).map fun f =>
        matchingBit p b * (tilt p b (support T f) (w f) (w0 f) (pos b)).score ω) =
        (locate T (uses x)).map (fun _ => (0:Rat)) := by
      apply List.map_congr_left
      intro f m
      simpa only [h,ite_false] using omit_score p b (pos b) (support T f) (support_nd T f)
        x (hit f m) (w f) (w0 f) ω
    rw [e,rat_sum_const,Rat.mul_zero]

theorem reserve_edge (ω : BulkSite v g j→Bool) (b : Bool) (a : AtomChoice S)
    (m : a∈table T ω b) (e : Edge v) (he : e∈a.edges) : ω (physicalToken j e)=b := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
  have colors : (support T f).all (fun x => ω x==b)=true := (List.mem_filter.mp hf).2
  exact beq_iff_eq.mp (List.all_eq_true.mp colors _ (by
    simp only [support,AtomRealization.footprint,List.tail_cons]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)))

theorem reserve_slot (ω : BulkSite v g j→Bool) (b : Bool) (a : AtomChoice S)
    (m : a∈table T ω b) (s : Fin g×Fin v) (hs : s∈a.slots) : ω (freeSlotToken j s.1 s.2)=b := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  have colors : (support T f).all (fun x => ω x==b)=true := (List.mem_filter.mp hf).2
  exact beq_iff_eq.mp (List.all_eq_true.mp colors _ (by
    simp only [support,AtomRealization.footprint,List.tail_cons]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)))

theorem table_origin (ω : BulkSite v g j→Bool) (b : Bool) : table T ω b⊆T := by
  intro a ha
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp ha
  exact List.get_mem ..

include w0 in
def fittedReserve (ω : BulkSite v g j→Bool) (p : Rat) (K : Nat) (L μ : Rat)
    (pos : 0<matchingBit p false) (nd : T.Nodup)
    (stock : ∀ a,μ≤atomRawMass (table T ω false) a (rawWeight T w ω p false))
    (weight : ∀ a,∀ f∈jobCandidateIDs (table T ω false) a,
      ((v^(S a).free:Nat):Rat)*rawWeight T w ω p false f≤L)
    (fixed : ∀ a,(S a).fixed≤2) (incident : ∀ a,(S a).freeIncident)
    (degree : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=S) t.1 then 2 else 0)) :
    BulkReserve (table T ω true) (table T ω false) K L μ :=
  ⟨rawWeight T w ω p false,raw_nonneg T w w0 ω p false pos,stock,weight,
   table_nodup T nd ω false,fixed,incident,
   fun t ht => degree t (table_origin T ω false ht),
   fun e => ω (physicalToken j e),fun s => ω (freeSlotToken j s.1 s.2),
   reserve_edge T ω true,reserve_slot T ω true,reserve_edge T ω false,reserve_slot T ω false⟩

end BHPT.PathCase.NativeSplit
