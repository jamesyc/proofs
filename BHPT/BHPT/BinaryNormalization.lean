module
public import BHPT.BinaryWitnessReference
public import BHPT.BinaryParameters

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

theorem row_scale {w m : Nat} {G : Hypergraph w m} (S : State G) (x : Fin w)
    (a : Fin m→Rat) (c : Rat) : rowStock S x (fun e => c*a e)=c*rowStock S x a := by
  unfold rowStock
  exact rat_sum_map_scale _ a c

theorem witness_stock_scale (T : List (Ticket v g)) (A : List (Directed v))
    (allow reserve : Fin g×Fin v→Bool) (a : Fin T.length→Rat) (c : Rat) (t : Ticket v g) :
    witnessStock T A allow reserve (fun e => c*a e) t=c*witnessStock T A allow reserve a t := by
  unfold witnessStock
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  simp only [Rat.mul_assoc, row_scale]

/-- Exact pre-division scores on the actual corrected physical graph.
The witness condition is per task, including a task whose tip cannot
be used by its own guest. -/
structure RawReceipts (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d δ ζ : Rat) : Prop where
  request : ∀ q∈Q,Box (nativeStock R Q allow ω a d (fun t =>
    decide ((assignmentTicket t).request=q))-1) δ
  arc : ∀ e∈sampleArcs R ω,Box (nativeStock R Q allow ω a d (fun t =>
    decide (t.1.arc=e))-1) δ
  slot : ∀ s,nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).slot=s))≤1+δ
  witness : ∀ t : Ticket v g,t.request∈Q → t.edge∈sampleArcs R ω →
    ζ*(v:Rat)≤nativeStock R Q allow ω a d (fun s => supportedTicket allow (reservation ω) t (assignmentTicket s))

theorem native_stock_vector_bound (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d δ ζ : Rat) (δ0 : 0≤δ)
    (h : RawReceipts R Q allow ω a d δ ζ) (x : Fin (ResourceCount v g)) :
    rowStock (initial (ticketHypergraph (availableTickets R Q allow ω))) x
      (availableWeight R Q allow ω a d)≤1+δ := by
  let S := initial (ticketHypergraph (availableTickets R Q allow ω))
  cases hx : tracked S x with
  | nil =>
    change ((tracked S x).map (availableWeight R Q allow ω a d)).sum≤_
    rw [hx]
    change 0≤_
    grind
  | cons e E =>
    have m : e∈tracked S x := by rw [hx]; simp
    have eb : x∈(availableTickets R Q allow ω)[e].resources := (tracked_mem.mp m).2
    let t := (availableTickets R Q allow ω)[e]
    have m' : t∈availableTickets R Q allow ω := List.getElem_mem e.isLt
    have etc := accepted_membership m'
    change x∈t.resources at eb
    simp only [Ticket.resources,List.mem_cons,List.not_mem_nil,or_false] at eb
    rcases eb with rfl|rfl|rfl
    · rw [native_row_request]
      have b := (h.request t.request etc.1).2
      grind
    · rw [native_row_arc]
      have b := (h.arc t.edge etc.2.1).2
      grind
    · rw [native_row_slot]
      exact h.slot t.slot

theorem available_weight_bounds {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η : Rat} (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (ω : Address v g→Bool) (e : Fin (availableTickets R Q allow ω).length) :
    0≤availableWeight R Q allow ω a d e ∧ availableWeight R Q allow ω a d e≤4/(d*d*d)/(v:Rat) := by
  let x := (availableIndices R Q allow ω)[e.val]'(by simpa only [availableTickets,List.length_map] using e.isLt)
  have h : x∈availableIndices R Q allow ω := List.getElem_mem _
  have edge := (polarized_index_mem.mp (List.mem_filter.mp h).1).1
  exact ⟨native_weight_nonneg L d0 d1 η1 edge _,native_weight_bound L d0 d1 η1 edge _⟩

theorem scaled_coverage {δ y : Rat} (δ0 : 0≤δ) (h : 1-δ≤y) :
    1-2*δ≤(1+δ)⁻¹*y := by
  have s : 0<1+δ := by grind
  apply Rat.le_of_mul_le_mul_right _ s
  have eq := Rat.inv_mul_cancel (1+δ) (Rat.ne_of_gt s)
  have e : ((1+δ)⁻¹*y)*(1+δ)=y := by grind
  rw [e]
  have calc' : (1-2*δ)*(1+δ)=1-δ-2*(δ*δ) := by grind
  rw [calc']
  have d := Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.mul_nonneg δ0 δ0)
  grind

/-- Uniform rescaling creates a legal fractional ticket frame. The
lower bounds on covered tokens and native switch witnesses are
preserved quantitatively, not supplied as extra premises. -/
theorem native_normalization {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η : Rat} (L : NativeBinary R Q allow a d η)
    (d0 : 0<d) (d1 : d≤1) (η1 : η≤1) (ω : Address v g→Bool) (δ ζ : Rat)
    (δ0 : 0≤δ) (δ1 : δ≤1) (ζ0 : 0≤ζ) (raw : RawReceipts R Q allow ω a d δ ζ) :
    let T := availableTickets R Q allow ω
    let w := fun e => (1+δ)⁻¹*availableWeight R Q allow ω a d e
    (∀ e,0≤w e ∧ w e≤4/(d*d*d)/(v:Rat)) ∧
    (∀ x,rowStock (initial (ticketHypergraph T)) x w≤1) ∧
    (∀ q∈Q,1-2*δ≤rowStock (initial (ticketHypergraph T)) (requestCode q) w) ∧
    (∀ e∈sampleArcs R ω,1-2*δ≤rowStock (initial (ticketHypergraph T)) (arcCode e g) w) ∧
    (∀ t : Ticket v g,t.request∈Q → t.edge∈sampleArcs R ω →
      (ζ/2)*(v:Rat)≤witnessStock T (sampleArcs R ω) allow (reservation ω) w t) := by
  let c := (1+δ)⁻¹
  have s : 0<1+δ := by grind
  have s1 : 1≤1+δ := by grind
  have c0 := Rat.le_of_lt (Rat.inv_pos.mpr s)
  have ci := Rat.inv_mul_cancel (1+δ) (Rat.ne_of_gt s)
  have c1 : c≤1 := by
    have g := Rat.mul_le_mul_of_nonneg_left s1 c0
    rwa [Rat.mul_one,ci] at g
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    obtain ⟨l,h⟩ := available_weight_bounds L d0 d1 η1 ω e
    have g := Rat.mul_le_mul_of_nonneg_right c1 l
    rw [Rat.one_mul] at g
    exact ⟨Rat.mul_nonneg c0 l,Rat.le_trans g h⟩
  · intro x
    rw [row_scale]
    have g := Rat.mul_le_mul_of_nonneg_left (native_stock_vector_bound R Q allow ω a d δ ζ δ0 raw x) c0
    rwa [ci] at g
  · intro q hq
    rw [row_scale,native_row_request]
    have b := (raw.request q hq).1
    exact scaled_coverage δ0 (by grind)
  · intro e he
    rw [row_scale,native_row_arc]
    have b := (raw.arc e he).1
    exact scaled_coverage δ0 (by grind)
  · intro t ht hu
    rw [witness_stock_scale,native_witness_reference]
    have g := Rat.mul_le_mul_of_nonneg_left (raw.witness t ht hu) c0
    have v0 : 0≤(v:Rat) := Rat.natCast_nonneg
    have half := div_le_of_denominator (Rat.mul_nonneg ζ0 v0) s (show 1+δ≤2 by grind)
    have E : (ζ/2)*(v:Rat)=(ζ*(v:Rat))/2 := by simp only [Rat.div_def]; grind
    rw [E]
    have eq : c*(ζ*(v:Rat))=(ζ*(v:Rat))/(1+δ) := by simp only [c,Rat.div_def]; apply Rat.mul_comm
    rw [←eq] at half
    exact Rat.le_trans half g

end BHPT.TerminalMoments
