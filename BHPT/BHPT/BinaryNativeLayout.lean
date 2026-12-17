module
public import BHPT.BinaryLayoutAddresses

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

def eligible (Q : List (Request v g)) (allow : Fin g×Fin v→Bool) (t : EdgeTag v)
    (i : Fin g) : Bool := decide ((t.arc.1,i)∈Q) && allow (i,t.arc.2)

def guestsAt (Q : List (Request v g)) (allow : Fin g×Fin v→Bool) (t : EdgeTag v) :
    List (Fin g) :=
  (List.finRange g).filter (eligible Q allow t)

def commonTags (R : Graph v) (allow : Fin g×Fin v→Bool) (y : Fin v) (i j : Fin g) :
    List (EdgeTag v) :=
  (incidentTags R y).filter (fun t => allow (i,t.arc.2) && allow (j,t.arc.2))

def directionMass (a : EdgeTag v→Fin g→Rat) (t : EdgeTag v) : Rat :=
  ((List.finRange g).map (a t)).sum

def undirectedMass (a : EdgeTag v→Fin g→Rat) (e : Edge v) : Rat :=
  directionMass a (e,true)+directionMass a (e,false)

def requestMass (R : Graph v) (a : EdgeTag v→Fin g→Rat) (y : Fin v) (i : Fin g) : Rat :=
  ((incidentTags R y).map (fun t => a t i)).sum

def slotMass (R : Graph v) (a : EdgeTag v→Fin g→Rat) (x : Fin v) (i : Fin g) : Rat :=
  ((incidentTags R x).map (fun t => a t.flip i)).sum

def retainedNeighbors (R : Graph v) (y z : Fin v) : List (Fin v) :=
  ((List.finRange v).filter (fun t => decide ((incidentTags R y).any (fun e => e.arc.2==t) = true ∧
    (incidentTags R z).any (fun e => e.arc.2==t) = true)))

/-- The native rational array of the binary switching lemma. Its only
asymptotic ingredients are below, as exact finite inequalities. Tagged
arcs carry the direction of a simple physical edge, not an independent
copy of that edge. In particular, a legal triple carries the binary
request at the literal common tail. -/
structure NativeBinary (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (a : EdgeTag v→Fin g→Rat) (d η : Rat) : Prop where
  requests_nd : Q.Nodup
  guest_size : g≤2*v
  exact_total : Q.length=R.edges.length
  zero : ∀ t i,eligible Q allow t i=false → a t i=0
  legal_range : ∀ t : EdgeTag v,t.1∈R.edges→∀ i,eligible Q allow t i=true →
    d/(v:Rat)≤a t i ∧ a t i≤1/(d*(v:Rat))
  request_sum : ∀ r∈Q,1-η≤requestMass R a r.1 r.2 ∧ requestMass R a r.1 r.2≤1+η
  edge_sum : ∀ e∈R.edges,1-η≤undirectedMass a e ∧ undirectedMass a e≤1+η
  slot_sum : ∀ i x,slotMass R a x i≤1-d
  legal_guests : ∀ t : EdgeTag v,t.1∈R.edges→d*(v:Rat)≤((guestsAt Q allow t).length:Rat)
  masks : ∀ y i j,d*(v:Rat)≤((commonTags R allow y i j).length:Rat)
  two_paths : ∀ y z,y≠z→d*(v:Rat)≤((retainedNeighbors R y z).length:Rat)

def nativeEdgeProb (a : EdgeTag v→Fin g→Rat) (e : Edge v) : Rat :=
  directionMass a (e,true)/undirectedMass a e

def nativeTerm (a : EdgeTag v→Fin g→Rat) (t : EdgeTag v) (i : Fin g) : Term v g :=
  ⟨t.1,t.2,i,t.arc.2,a t i⟩

theorem retained_neighbor_mem {R : Graph v} {y z x : Fin v} :
    x∈retainedNeighbors R y z ↔ R.Adj y x ∧ R.Adj z x := by
  unfold retainedNeighbors
  simp only [List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and,List.any_eq_true,
    beq_iff_eq,neighbor_tag_exact]

theorem raw_nonneg {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η : Rat} (L : NativeBinary R Q allow a d η) (d0 : 0≤d)
    {t : EdgeTag v} (ht : t.1∈R.edges) (i : Fin g) : 0≤a t i := by
  cases h : eligible Q allow t i
  · rw [L.zero t i h]
    exact Rat.le_refl
  · have v0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr
      (Nat.zero_lt_of_lt (t.arc.1.isLt))))
    exact Rat.le_trans (Rat.mul_nonneg d0 v0) (L.legal_range t ht i h).1

theorem mass_dir_lower {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η : Rat} (L : NativeBinary R Q allow a d η) (d0 : 0≤d)
    {t : EdgeTag v} (ht : t.1∈R.edges) : d*d≤directionMass a t := by
  have vpos : 0<(v:Rat) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt (t.arc.1.isLt))
  have p0 : 0≤d/(v:Rat) := Rat.mul_nonneg d0 (Rat.le_of_lt (Rat.inv_pos.mpr vpos))
  have good := rat_sum_map_le (guestsAt Q allow t) (fun _ => d/(v:Rat)) (a t)
    (fun i hi => (L.legal_range t ht i (List.mem_filter.mp hi).2).1)
  rw [rat_sum_const] at good
  have x : directionMass a t=((guestsAt Q allow t).map (a t)).sum := by
    unfold directionMass guestsAt
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    cases h : eligible Q allow t i
    · simp [L.zero t i h]
    · simp
  have h := Rat.mul_le_mul_of_nonneg_right (L.legal_guests t ht) p0
  have c := Rat.div_mul_cancel (a := d) (Rat.ne_of_gt vpos)
  rw [x]
  exact Rat.le_trans (show d*d≤_ by grind) good

theorem native_term_ratio (a : EdgeTag v→Fin g→Rat) (t : EdgeTag v) (i : Fin g)
    (p : 0<undirectedMass a t.1) :
    (nativeTerm a t i).dirProb (nativeEdgeProb a)=directionMass a t/undirectedMass a t.1 := by
  obtain ⟨e,b⟩ := t
  cases b
  · change 1-directionMass a (e,true)/undirectedMass a e=directionMass a (e,false)/undirectedMass a e
    have h := Rat.div_mul_cancel (a := directionMass a (e,true)) (Rat.ne_of_gt p)
    have k := Rat.div_mul_cancel (a := directionMass a (e,false)) (Rat.ne_of_gt p)
    have q := Rat.inv_mul_cancel (undirectedMass a e) (Rat.ne_of_gt p)
    unfold undirectedMass at *
    simp only [Rat.div_def] at *
    grind
  · rfl

theorem native_probability_bounds {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η : Rat} (L : NativeBinary R Q allow a d η) (d0 : 0<d) (ηsmall : η≤1)
    {t : EdgeTag v} (ht : t.1∈R.edges) (i : Fin g) :
    d*d/2≤(nativeTerm a t i).dirProb (nativeEdgeProb a) ∧
    (nativeTerm a t i).dirProb (nativeEdgeProb a)≤1 := by
  let b := directionMass a t
  let z := undirectedMass a t.1
  have sq := Rat.mul_pos d0 d0
  have both := mass_dir_lower L (Rat.le_of_lt d0) ht
  have flip := mass_dir_lower L (Rat.le_of_lt d0) (t := t.flip) ht
  have pivot : z=b+directionMass a t.flip := by
    obtain ⟨e,s⟩ := t
    cases s
    · exact Rat.add_comm .. 
    · rfl
  have z0 : 0<z := by grind
  have upper := (L.edge_sum t.1 ht).2
  have hinv := Rat.le_of_lt (Rat.inv_pos.mpr z0)
  have good := Rat.mul_le_mul_of_nonneg_right both hinv
  have compare := div_le_of_denominator (Rat.le_of_lt sq) z0 (show z≤2 by dsimp [z]; grind)
  have bound := Rat.div_mul_cancel (a := b) (Rat.ne_of_gt z0)
  rw [native_term_ratio _ _ _ z0]
  refine ⟨Rat.le_trans compare good,?_⟩
  apply Rat.le_of_mul_le_mul_right _ z0
  rw [Rat.one_mul,bound]
  grind

end BHPT.TerminalMoments
