module
public import BHPT.BinaryNativeSampling

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

/-- Re-express the actual switched orientation as bits on the original
physical names, without changing any reservation bits. -/
def correctedCoins (ω : Address v g→Bool) (B : List (Directed v)) : Address v g→Bool
  | .inl e => if directed e (ω (.inl e))∈B then !(ω (.inl e)) else ω (.inl e)
  | .inr b => ω (.inr b)

theorem directed_reversed (e : Edge v) (p : Bool) : directed e (!p)=(directed e p).swap := by
  cases p <;> rfl

theorem corrected_agrees {R : Graph v} (ω : Address v g→Bool) {D H F}
    (B : Orientation.Repair (sampleArcs R ω) D H F) :
    (sampleArcs R (correctedCoins ω B.flipped)).Perm B.arcs := by
  have br : B.arcs.Nodup := List.Pairwise.of_map Orientation.name
    (fun a b h e => h (congrArg Orientation.name e)) B.simple
  apply (List.perm_ext_iff_of_nodup (sample_arcs_nd R _) br).mpr
  intro t
  constructor
  · intro ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    have he' : directed e (ω (.inl e))∈sampleArcs R ω := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [B.literal,List.mem_append]
    by_cases hp : directed e (ω (.inl e))∈B.flipped
    · have e' : directed e (correctedCoins ω B.flipped (.inl e))=(directed e (ω (.inl e))).swap := by
        exact (congrArg (directed e) (ite_eq_left hp)).trans (directed_reversed _ _)
      rw [e']
      exact .inl (List.mem_map.mpr ⟨_,hp,rfl⟩)
    · have e' : directed e (correctedCoins ω B.flipped (.inl e))=directed e (ω (.inl e)) := by
        exact congrArg (directed e) (ite_eq_right hp)
      rw [e']
      exact .inr (List.mem_filter.mpr ⟨he',by simpa using hp⟩)
  · intro ht
    rw [B.literal,List.mem_append] at ht
    rcases ht with h|h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (B.oldSubset hq)
      apply List.mem_map.mpr
      refine ⟨e,he,?_⟩
      change directed e (if directed e (ω (.inl e))∈B.flipped then !(ω (.inl e)) else ω (.inl e))=_
      rw [ite_eq_left hq,directed_reversed]
    · obtain ⟨hq,no⟩ := List.mem_filter.mp h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
      apply List.mem_map.mpr
      refine ⟨e,he,?_⟩
      have hp : directed e (ω (.inl e))∉B.flipped := by simpa using no
      change directed e (if directed e (ω (.inl e))∈B.flipped then !(ω (.inl e)) else ω (.inl e))=_
      rw [ite_eq_right hp]

theorem corrected_balanced {R : Graph v} (ω : Address v g→Bool) {D H F}
    (B : Orientation.Repair (sampleArcs R ω) D H F) (y : Fin v) :
    Orientation.out (sampleArcs R (correctedCoins ω B.flipped)) y=D y :=
  (load_perm (corrected_agrees ω B) Prod.fst y).trans (B.calibrated y)

theorem raw_outdegree_cap {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η ε : Rat} (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η0 : 0≤η) (η1 : η≤1) (ω : Address v g→Bool) (y : Fin v)
    (raw : Box ((NativeExposureLabel.degree y).test L d0 d1 η1 ω-
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        ((NativeExposureLabel.degree y).test L d0 d1 η1)) ε) :
    Box (((Orientation.out (sampleArcs R ω) y:Nat):Rat)-
      ((load Q Prod.fst y:Nat):Rat)) ((ε+3*η)*(v:Rat)) := by
  have h := (raw.add (native_degree_mean L d0 η0 η1 y))
  change Box ((score (degreeTest R g y) ω-
    expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g) (score (degreeTest R g y)))+
    (expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g) (score (degreeTest R g y))-
      ((load Q Prod.fst y:Nat):Rat)/(v:Rat))) _ at h
  rw [degree_test_exact] at h
  have disp (u w z : Rat) : u-w+(w-z)=u-z := by grind
  rw [disp] at h
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have h' := h.mul (Box.abs_self (v:Rat))
  rw [Rat.abs_of_nonneg (Rat.le_of_lt vp)] at h'
  have x := Rat.div_mul_cancel (a := ((Orientation.out (sampleArcs R ω) y:Nat):Rat)) (Rat.ne_of_gt vp)
  have z := Rat.div_mul_cancel (a := ((load Q Prod.fst y:Nat):Rat)) (Rat.ne_of_gt vp)
  have e : ((((Orientation.out (sampleArcs R ω) y:Nat):Rat)/(v:Rat))-
      ((load Q Prod.fst y:Nat):Rat)/(v:Rat))*(v:Rat)=
      ((Orientation.out (sampleArcs R ω) y:Nat):Rat)-((load Q Prod.fst y:Nat):Rat) := by grind
  rwa [e] at h'

theorem box_nat_discrepancy {a b H : Nat} {z : Rat}
    (h : Box ((a:Rat)-(b:Rat)) z) (le : z≤(H:Rat)) :
    a-b+(b-a)≤H := by
  have hh := h.weaken le
  by_cases order : a≤b
  · rw [Nat.sub_eq_zero_of_le order,Nat.zero_add]
    apply Rat.natCast_le_natCast.mp
    have h : ((b-a:Nat):Rat)+(a:Rat)=(b:Rat) := by rw [←Rat.natCast_add,Nat.sub_add_cancel order]
    have e := hh.1
    grind
  · have bo : b≤a := by omega
    rw [Nat.sub_eq_zero_of_le bo,Nat.add_zero]
    apply Rat.natCast_le_natCast.mp
    have h : ((a-b:Nat):Rat)+(b:Rat)=(a:Rat) := by rw [←Rat.natCast_add,Nat.sub_add_cancel bo]
    have e := hh.2
    grind

theorem raw_path_supply {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η ε : Rat} (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (ω : Address v g→Bool) (y z : Fin v) (ne : y≠z)
    (raw : Box ((NativeExposureLabel.path (y,z)).test L d0 d1 η1 ω-
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        ((NativeExposureLabel.path (y,z)).test L d0 d1 η1)) ε) :
    (d*d*d*d*d/4-ε)*(v:Rat)≤((Orientation.candidates (sampleArcs R ω) (y,z)).length:Rat) := by
  let f : (Address v g→Bool)→Rat := if y=z then fun _ => 0 else score (pathTest R y z g)
  change Box (f ω-expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g) f) ε at raw
  dsimp [f] at raw
  rw [ite_eq_right ne] at raw
  rw [path_test_exact] at raw
  have h := path_test_lower R y z L d0 η1 ne
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have e := raw.1
  have p : d*d*d*d*d/4-ε≤((Orientation.candidates (sampleArcs R ω) (y,z)).length:Rat)/(v:Rat) := by grind
  have le := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt vp)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt vp)] at le

theorem correct_native_sample {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {a : EdgeTag v→Fin g→Rat} {d η ε : Rat} (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η0 : 0≤η) (η1 : η≤1) (ω : Address v g→Bool) (H F S : Nat)
    (raw : ∀ j : NativeExposureLabel R g,Box (j.test L d0 d1 η1 ω-
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        (j.test L d0 d1 η1)) ε)
    (largeH : (ε+3*η)*(v:Rat)≤(H:Rat)) (stock : v*H<F*(S+1))
    (supply : ((2*H+4*F+S:Nat):Rat)<(d*d*d*d*d/4-ε)*(v:Rat)) :
    Nonempty (Orientation.Repair (sampleArcs R ω) (load Q Prod.fst) H F) := by
  let A := sampleArcs R ω
  let D := load Q Prod.fst
  have disc x : Orientation.out A x-D x+(D x-Orientation.out A x)≤H :=
    box_nat_discrepancy (raw_outdegree_cap L d0 d1 η0 η1 ω x (raw (.degree x))) largeH
  have stock' : Series (fun x => Orientation.out A x-D x)≤v*H := by
    rw [Orientation.series_map]
    have h := DegreeLedger.sum_map_le (List.finRange v) (fun x => Orientation.out A x-D x) (fun _ => H)
      (fun x _ => by have b := disc x; omega)
    rwa [DegreeLedger.sum_map_const,List.length_finRange,Nat.mul_comm] at h
  have mass : Series D=A.length := by
    rw [Orientation.series_map]
    exact (sum_all_load Q Prod.fst).trans (by simpa only [A,sampleArcs,List.length_map] using L.exact_total)
  refine Orientation.correct A D H F S (sample_names_nd R ω) (fun e he => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    exact directed_loopless t _) mass disc (by omega) ?_
  intro u w hu hw
  have ne : u≠w := by intro e; subst w; omega
  have h := raw_path_supply L d0 d1 η1 ω u w ne (raw (.path (u,w)))
  apply Rat.natCast_lt_natCast.mp
  apply Classical.byContradiction
  intro no
  exact Rat.not_lt.mpr (Rat.le_trans h (Rat.not_lt.mp no)) supply

end BHPT.TerminalMoments
