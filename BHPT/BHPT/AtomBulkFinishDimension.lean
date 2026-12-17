module
public import BHPT.AtomBulkFinishMeter

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j M K : Nat} {S : Fin j → AtomTemplate v g}
    {T U : List (AtomChoice S)} {A : State (atomChoiceHypergraph T)}

theorem bulk_table_count (T : List (AtomChoice S)) (nd : T.Nodup)
    (rank : ∀ a,(S a).free≤K) (v0 : 0<v) : T.length ≤ j*(v^K) := by
  have subset : T ⊆ nativeAtomChoices S := by
    rintro ⟨a,r⟩ _
    exact native_atom_choices_complete a r
  apply Nat.le_trans (nd.length_le_of_subset subset)
  unfold nativeAtomChoices
  conv => rhs; lhs; rw [←List.length_finRange (n := j)]
  apply flatMap_length_bound
  intro a _
  rw [List.length_map]
  exact Nat.le_trans (all_atom_realizations_count (S a)) (Nat.pow_le_pow_right v0 (rank a))

private theorem actual_width {α : Type} (L : List α) (nd : L.Nodup) (f : α → Fin v)
    (inj : ∀ a∈L,∀ b∈L,f a=f b→a=b) : L.length≤v := by
  have n : (L.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun {a b} ha hb ne e => ne (inj a ha b hb e)) nd)
  have sub : L.map f ⊆ List.finRange v := fun {x} _ => List.mem_finRange x
  simpa only [List.length_map,List.length_finRange] using n.length_le_of_subset sub

private theorem actual_star_width (L : List (Edge v)) (nd : L.Nodup) (x : Fin v)
    (r : ∀ e∈L,backupTouches e x=true) : L.length≤v := by
  let f := fun e : Edge v => if e.low=x then e.high else e.low
  apply actual_width L nd f
  intro e he d hd eq
  have er := of_decide_eq_true (r e he)
  have dr := of_decide_eq_true (r d hd)
  have ord : e.low.val<e.high.val := e.property
  have ord' : d.low.val<d.high.val := d.property
  apply Subtype.ext
  apply Prod.ext
  · change e.low=d.low
    unfold f at eq
    grind
  · change e.high=d.high
    unfold f at eq
    grind

theorem BulkMeter.width {C : Rat} {W : BulkWatch S}
    (meter : BulkMeter S C W) (gv : g≤2*v) : W.sites.length≤2*v := by
  induction meter with
  | row L nd mark w b i r =>
    simp only [slotWatch,BulkWatch.indexBy,List.length_map]
    have le := actual_width L nd Prod.snd
      (fun a ha b hb eq => Prod.ext ((r a ha).trans (r b hb).symm) eq)
    omega
  | column L nd mark w b y r =>
    simp only [slotWatch,BulkWatch.indexBy,List.length_map]
    exact Nat.le_trans (actual_width L nd Prod.fst
      (fun a ha b hb eq => Prod.ext eq ((r a ha).trans (r b hb).symm))) gv
  | star L nd w b x r =>
    simp only [edgeWatch,BulkWatch.indexBy,List.length_map]
    have h := actual_star_width L nd x r
    omega
  | flexible W V _ same _ ih => rw [same]; exact ih

private theorem singleton_flat_count {α β : Type} (L : List α) (f : α → β) :
    (L.flatMap (fun x => [f x])).length=L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

theorem bulk_table_rows_count (T : List (AtomChoice S)) (a : Fin T.length → Rat)
    (L : List (BulkWatch S)) :
    (fractionRows (atomChoiceHypergraph T) a (bulkRows L) (bulkTest T a)).length ≤
    AtomResourceCount j v g + (g+v+L.length) * AtomResourceCount j v g := by
  unfold fractionRows
  simp only [List.length_append,List.length_map,List.length_finRange]
  have le : (bulkRows L).length=g+v+L.length := by
    simp only [bulkRows,atomDeficitLabels,List.length_append,List.length_map,List.length_finRange]
  rw [←le]
  apply Nat.add_le_add_left
  apply flatMap_length_bound
  intro i _
  cases i with
  | inl i =>
    simp only [bulkTest,atomVacancyTest,List.flatMap_map,List.map_cons,List.map_nil]
    rw [singleton_flat_count]
    have n := List.length_filter_le (atomDeficitMask S i) (List.finRange j)
    rw [List.length_finRange] at n
    unfold AtomResourceCount
    omega
  | inr W =>
    have sub : W.sites ⊆ List.finRange (AtomResourceCount j v g) := fun {x} _ => List.mem_finRange x
    have h := W.distinct.length_le_of_subset sub
    simp only [bulkTest,BulkWatch.test,List.flatMap_map,List.map_cons,List.map_nil]
    rw [singleton_flat_count]
    simpa only [List.length_finRange] using h

private theorem poly_bulk_dimension (v g j d B K Z E m : Nat)
    (v8 : 8≤v) (gv : g≤2*v) (jv : j≤g*v) (Bv : B≤v) (Zv : Z≤v^d)
    (Ev : E≤v*v) (mv : m≤j*v^K) :
    j+E+g*v+(g+v+Z)*(j+E+g*v)+m*B+2*(g+v+Z) ≤ v^(K+d+6) := by
  have v0 : 0<v := by omega
  have gv' := Nat.mul_le_mul_right v gv
  have R : j+E+g*v≤v^3 := by
    have l := Nat.mul_le_mul_left (v*v) v8
    rw [Nat.mul_assoc] at gv'
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (v*v) 8] at *
    omega
  have W : g+v+Z≤v^(d+2) := by
    have l := Nat.mul_le_mul_left v (Nat.pow_pos (n:=d) v0)
    have k := Nat.mul_le_mul_left (v^d) (show 1≤v by omega)
    have h := Nat.mul_le_mul_right (v^d*v) v8
    rw [Nat.mul_comm v (v^d)] at l
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (v^d*v) v]
    omega
  have M := Nat.le_trans mv (Nat.mul_le_mul_right (v^K) (Nat.le_trans
    (show j≤j+E+g*v by omega) R))
  let p := K+d+5
  have a := Nat.le_trans R (Nat.pow_le_pow_right v0 (show 3≤p by unfold p; omega))
  have b : (g+v+Z)*(j+E+g*v) ≤ v^p := by
    apply Nat.le_trans (Nat.mul_le_mul W R)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right v0 (by unfold p; omega)
  have c : m*B ≤ v^p := by
    apply Nat.le_trans (Nat.mul_le_mul M Bv)
    rw [←Nat.pow_add,←Nat.pow_succ]
    exact Nat.pow_le_pow_right v0 (by unfold p; omega)
  have f : 2*(g+v+Z) ≤ v^p := by
    apply Nat.le_trans (Nat.mul_le_mul (show 2≤v by omega) W)
    rw [Nat.mul_comm,←Nat.pow_succ]
    exact Nat.pow_le_pow_right v0 (by unfold p; omega)
  have total := Nat.mul_le_mul_right (v^p) v8
  change _≤v^(p+1)
  rw [Nat.pow_succ,Nat.mul_comm (v^p)]
  omega

theorem bulk_dimension_bound (d : Nat) (T : List (AtomChoice S)) (nd : T.Nodup)
    (a : Fin T.length → Rat) (L : List (BulkWatch S))
    (v8 : 8≤v) (gv : g≤2*v) (jv : j≤g*v) (rank : ∀ a,(S a).free≤K)
    (Bv : 2*K+2≤v) (Lv : L.length ≤ v^d) :
    bulkDimension T a K L ≤ v^(K+d+6) := by
  have e : (Edge.complete v).length≤v*v := by
    rw [Edge.length_complete]
    have h := Edge.twice_capacity v
    have l := Nat.mul_le_mul_left v (show v-1≤v by omega)
    omega
  have r : (bulkRows L).length=g+v+L.length := by
    simp only [bulkRows,atomDeficitLabels,List.length_append,List.length_map,List.length_finRange]
  unfold bulkDimension
  rw [r]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (bulk_table_rows_count T a L) _) _)
    (poly_bulk_dimension v g j d (2*K+2) K _ _ _ v8 gv jv Bv Lv e
      (bulk_table_count T nd rank (by omega)))

/-- Disintegrate an arbitrary expression on the true candidate table
over the original job labels. No multiplicity or ordering assumption on
the candidate table is needed. -/
theorem bulk_disintegrate (T : List (AtomChoice S)) (p : Fin T.length → Rat)
    (L : List (Fin j)) (nd : L.Nodup) :
    (L.map fun a => ((jobCandidateIDs T a).map p).sum).sum =
      eventMass (List.finRange T.length) p (fun f => T[f.val].1∈L) := by
  classical
  let b := fun (a : Fin j) (f : Fin T.length) => if decide (a=T[f.val].1) then p f else 0
  unfold jobCandidateIDs
  simp only [sum_filter_as_ite]
  rw [rat_sum_map_swap L (List.finRange T.length) b]
  unfold eventMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro f _
  change (L.map fun a => if decide (a=T[f.val].1) then (fun _ : Fin j => p f) a else 0).sum=_
  rw [←sum_filter_as_ite,List.filter_eq,nd.count]
  by_cases hit : T[f.val].1 ∈ L <;> simp [hit,Rat.add_zero]

theorem bulk_stock_fibre (T : List (AtomChoice S)) (p : Fin T.length → Rat)
    (x : BulkSite v g j) :
    rowStock (initial (atomChoiceHypergraph T)) x p =
      eventMass (List.finRange T.length) p (fun f => x∈T[f.val].2.footprint T[f.val].1) := by
  rw [rowStock,tracked_initial_support,sum_filter_as_ite,eventMass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro f _
  simp only [decide_eq_true_eq]
  by_cases h : x∈T[f.val].2.footprint T[f.val].1
  · have e : x∈(atomChoiceHypergraph T).support f := h
    rw [ite_eq_left e,ite_eq_left h]
  · have e : x∉(atomChoiceHypergraph T).support f := h
    rw [ite_eq_right e,ite_eq_right h]

theorem bulk_job_total (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (pos : ∀ a,0<atomRawMass T a w) (a : Fin j) :
    ((jobCandidateIDs T a).map (normalizedAtomWeight T w)).sum=1 := by
  have h := normalized_atom_stock T w pos a
  rw [rowStock,tracked_initial_support] at h
  have eq : (List.finRange T.length).filter
      (fun f => decide (jobToken a ∈ (atomChoiceHypergraph T).support f))=jobCandidateIDs T a := by
    apply List.filter_congr
    intro f _
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact T[f.val].2.exact_job a)
  rwa [eq] at h

theorem bulk_count_by_sites (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (w0 : ∀ f,0≤w f) (pos : ∀ a,0<atomRawMass T a w)
    (stock : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
    (mask : Fin j → Bool) (L : List (BulkSite v g j))
    (cover : ∀ t∈T,mask t.1=true → ∃ x∈L,x∈t.2.footprint t.1) :
    count (List.finRange j) mask ≤ L.length := by
  let jobs := (List.finRange j).filter mask
  let p := normalizedAtomWeight T w
  have mass := bulk_disintegrate T p jobs ((List.nodup_finRange j).filter mask)
  simp only [p,bulk_job_total T w pos,rat_sum_const,Rat.mul_one] at mass
  apply Rat.natCast_le_natCast.mp
  change (jobs.length:Rat)≤_
  rw [mass,←Rat.mul_one (L.length:Rat)]
  apply event_mass_le_uniform _ L _ _
    (fun x f => x∈T[f.val].2.footprint T[f.val].1)
    (fun f _ => normalized_atom_weight_nonneg T w w0 pos f)
  · intro f _ h
    exact cover _ (List.getElem_mem _) (List.mem_filter.mp h).2
  · intro x _
    rw [←bulk_stock_fibre]
    exact stock x

/-- There are no dummy anchors. Each boundary vertex actually has an
attachment and each job buys at least one previously unfilled slot. -/
def AtomTemplate.attached (s : AtomTemplate v g) : Prop :=
  0<s.free ∧ ∀ i : Fin s.fixed,∃ e∈s.graph.edges, e.high=Fin.natAdd s.free i

theorem atom_tree_attached (i : Fin g) (Q : Tree) (a : Nat)
    (R : List (Fin a×Fin Q.order)) (nd : R.Nodup) (small : R.length≤2)
    (full : ∀ h : Fin a, ∃ x,(h,x)∈R)
    (anchor : Fin a→Fin v) (slot : Fin v→Bool) (edge : Edge v→Bool) :
    (atomTemplateOfTree i Q R nd small anchor slot edge).attached := by
  constructor
  · change 0<Q.order
    have h := Q.order_eq_size_add_one
    omega
  · intro h
    obtain ⟨x,hx⟩ := full h
    exact ⟨attachmentEdge (h,x),List.mem_append_right _ (List.mem_map.mpr ⟨_,hx,rfl⟩), rfl⟩

theorem AtomRealization.hits_anchor {s : AtomTemplate v g} (R : AtomRealization s)
    (h : s.attached) (a : Fin s.fixed) :
    ∃ e∈R.edges, backupTouches e (s.anchor a)=true := by
  obtain ⟨p,hp,hpa⟩ := h.2 a
  refine ⟨Edge.map R.embedding p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  have x : R.embedding.toFun p.high = s.anchor a := hpa ▸ R.attends a
  apply decide_eq_true
  unfold Edge.map Edge.ofDistinct
  split
  · exact Or.inr x
  · exact Or.inl x

theorem bulk_deficit_size (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (w0 : ∀ f,0≤w f) (pos : ∀ a,0<atomRawMass T a w)
    (stock : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
    (attached : ∀ a,(S a).attached) (k : AtomDeficit v g) :
    count (List.finRange j) (atomDeficitMask S k) ≤ v := by
  cases k with
  | inl i =>
    let L := (List.finRange v).map (freeSlotToken j i)
    have h : L.length=v := by simp only [L,List.length_map,List.length_finRange]
    apply Nat.le_trans _ (Nat.le_of_eq h)
    apply bulk_count_by_sites T w w0 pos stock
    rintro ⟨a,R⟩ _ h
    have eq : (S a).guest=i := of_decide_eq_true h
    let z : Fin (S a).free := ⟨0,(attached a).1⟩
    let y := R.atFree z
    refine ⟨freeSlotToken j i y,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩,?_⟩
    rw [←eq]
    exact R.slot_in_footprint a (List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩)
  | inr x =>
    let E := (Edge.complete v).filter (fun e => backupTouches e x)
    have le := actual_star_width E ((Edge.complete_nodup v).filter _) x
      (fun _ h => (List.mem_filter.mp h).2)
    let L := E.map (physicalToken (g := g) j)
    have h : L.length≤v := by simpa only [L,List.length_map] using le
    apply Nat.le_trans _ h
    apply bulk_count_by_sites T w w0 pos stock
    rintro ⟨a,R⟩ _ h
    have mem : x∈backupFixed (S:=S) a := of_decide_eq_true h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨e,he,hit⟩ := R.hits_anchor (attached a) i
    exact ⟨physicalToken j e,List.mem_map.mpr ⟨e,List.mem_filter.mpr
      ⟨Edge.mem_complete e,hit⟩,rfl⟩,(R.exact_physical a e).mpr he⟩

theorem bulk_job_count (S : Fin j → AtomTemplate v g)
    (le : ∀ i,count (List.finRange j) (atomDeficitMask S i) ≤ v) :
    j ≤ g*v := by
  let f := load (List.finRange j) (fun a => (S a).guest)
  have e : ((List.finRange g).map f).sum = j := by
    rw [←Orientation.series_map,Orientation.sum_load_range,List.length_finRange]
  have h := rat_sum_map_le (List.finRange g) (fun i => (f i:Rat)) (fun _ => (v:Rat))
    (fun i _ => Rat.natCast_le_natCast.mpr (le (.inl i)))
  rw [rat_sum_const,List.length_finRange] at h
  apply Rat.natCast_le_natCast.mp
  rw [←e,PinColor.cast_sum_nat,List.map_map,Rat.natCast_mul]
  exact h

/-- Arithmetic threshold when the list of genuine watches has length at
most v^d. The number of candidate placements and padding coordinates, and
the sizes of all defect and inspection tests, need not be supplied. -/
def bulkTableCutoff (K d : Nat) (P C D μ ε : Rat) :=
  8+(2*K+2)+bulkCertifiedCutoff K (K+d+6) P 2 C D μ ε

theorem choose_native_bulk (K d : Nat) (P C D μ ε : Rat)
    (P0 : 0≤P) (C1 : 1≤C) (D0 : 0≤D) (μ0 : 0<μ) (ε0 : 0<ε) :
    ∀ v≥bulkTableCutoff K d P C D μ ε, ∀ {g j : Nat} (S : Fin j→AtomTemplate v g)
      (T : List (AtomChoice S)) (w : Fin T.length→Rat) (L : List (BulkWatch S))
      (_nonnegative : ∀ f,0≤w f) (_stock : ∀ a,0<atomRawMass T a w)
      (_nd : T.Nodup) (_attached : ∀ a,(S a).attached) (_rank : ∀ a,(S a).free≤K)
      (_individual : ∀ f, normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_guests : g≤2*v) (_meter : ∀ W∈L,BulkMeter S C W) (_many : L.length ≤ v^d)
      (U : List (AtomChoice S)) (_plan : BulkReserve T U K D μ),
      ∃ A : State (atomChoiceHypergraph T),
      ∃ R : BulkReceipt T U A (PinColor.copiesAt v (bulkHostFraction K D μ C ε)),
      ∀ W∈L, Box (W.cost R.paid.choices - W.mean T (normalizedAtomWeight T w)) (ε*(v:Rat)) := by
  intro v vv g j S T w L w0 pos nd attached rank individual stock pairs gv meter many U plan
  unfold bulkTableCutoff at vv
  let h := bulk_deficit_size T w w0 pos stock attached
  have jv := bulk_job_count S h
  have width (n : Nat) (le : n ≤ 2*v) : (n:Rat)≤2*(v:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr le
  exact choose_metered_bulk K (K+d+6) P 2 C D μ ε P0 (by decide) C1 D0 μ0 ε0
    v (by omega) S T w L w0 pos rank individual stock pairs
    (fun i => width _ (Nat.le_trans (h i) (by omega))) meter
    (fun W hW => width _ ((meter W hW).width gv)) gv
    (bulk_dimension_bound d T nd _ L (by omega) gv jv rank (by omega) many) U plan

end BHPT.AtomPrep
