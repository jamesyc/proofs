module
public import BHPT.AtomBulkFinishBlocks
public import BHPT.AtomHubIncidenceRoster

@[expose] public section

/-! # From concrete hub balls to separated physical reads

The union at a fixed boundary includes the guest and each fixed host.
For a new variable we mask only that union and the small lists supplied
by each *other* free host. Radius and deterministic additional exclusions
are separate summands in the width, so no claim of independence is made
about the extra exclusions. All the remaining native reads, including
those with a shared literal endpoint, have the required pair geometry.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern

variable {v g c r D b : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
  {J : BulkMenu S P}

def bulkBase (S : AtomTemplate v g) : List (Name v g) :=
  Sum.inr S.guest :: ((List.finRange S.fixed).map S.anchor).map Sum.inl

def spread (home : Fin g→Fin v→Prop) (r : Nat) (L : List (Name v g)) : Prop :=
  ∀ x∈L,∀ y∈L,x≠y→¬ Within (hubIncidence home) r x y

structure BulkGround (home : Fin g→Fin v→Prop) (r : Nat) where
  banned : Name v g→List (Fin v)
  flip : ∀ x y,x∈banned (.inl y)→y∈banned (.inl x)
  inside : ∀ a y,Within (hubIncidence home) r a (.inl y)→y∈banned a

namespace BulkGround

variable {home : Fin g→Fin v→Prop}

def exclusions (Q : BulkGround home r) (S : AtomTemplate v g) : BulkBlock v where
  unary := (bulkBase S).flatMap Q.banned
  pair x := Q.banned (.inl x)
  flip := Q.flip
  loop x := Q.inside _ x (radius_self _ _ _)

theorem base_mem (Q : BulkGround home r) {x : Name v g} {y : Fin v}
    (m : x∈bulkBase S) (p : Within (hubIncidence home) r x (.inl y)) :
    y∈(Q.exclusions S).unary :=
  List.mem_flatMap.mpr ⟨x,m,Q.inside _ _ p⟩

theorem static (Q : BulkGround home r) (mask : ∀ X,J.mask X=(Q.exclusions S).pass X)
    (inj : ∀ i k,S.anchor i=S.anchor k→i=k) : J.Static (Q.exclusions S) :=
  ⟨mask,fun i => Q.base_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨S.anchor i,
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩)) (radius_self _ _ _),inj⟩

theorem width (Q : BulkGround home r) (cap : ∀ a,(Q.banned a).length≤b)
    (boundary : S.fixed≤2) :
    (Q.exclusions S).unary.length≤3*b ∧ ∀ x,((Q.exclusions S).pair x).length≤b := by
  have n : (bulkBase S).length≤3 := by
    simp only [bulkBase,List.length_cons,List.length_map,List.length_finRange]
    omega
  exact ⟨Nat.le_trans (flatMap_length_bound _ _ _ (fun x _ => cap x))
    (Nat.mul_le_mul_right b n),fun x => cap (.inl x)⟩

theorem apart (Q : BulkGround home r) (base : spread home r (bulkBase S))
    {X : Trace v} (ok : (Q.exclusions S).pass X=true) :
    spread home r (bulkBase S ++ X.map Sum.inl) := by
  obtain ⟨no,distinct⟩ := ((Q.exclusions S).spec X).mp ok
  have joint : X.Pairwise (fun x y => x≠y→x∉(Q.exclusions S).pair y) :=
    distinct.imp (S := fun x y => x≠y→x∉(Q.exclusions S).pair y) (fun h _ => h)
  have opposite : X.Pairwise (fun y x => x≠y→x∉(Q.exclusions S).pair y) :=
    distinct.imp (S := fun y x => x≠y→x∉(Q.exclusions S).pair y)
      (fun h _ q => h (Q.flip _ _ q))
  intro x hx y hy ne p
  rcases List.mem_append.mp hx with x0|x1 <;> rcases List.mem_append.mp hy with y0|y1
  · exact base x x0 y y0 ne p
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp y1
    exact no t mt (Q.base_mem x0 p)
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp x1
    exact no t mt (Q.base_mem y0 (radius_reverse (hub_incidence_symm home) p))
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp x1
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp y1
    exact joint.forall_of_forall_of_flip (fun _ _ h => False.elim (h rfl)) opposite
      mu mt (fun eq => ne (congrArg Sum.inl eq.symm)) (Q.inside _ u p)

end BulkGround

namespace BulkSlice

/-- No step averaging is used here. We index a written tuple by all
of its fixed letters only to identify exactly which names its ports use. -/
theorem literal_pairs (C : BulkSlice J) (zero : holes C.shape=0)
    {home : Fin g→Fin v→Prop} (dist : spread home r C.names) :
    (J.reads (plug C.shape C.witness)).Pairwise fun a b =>
      ¬ PairWithin (hubIncidence home) r
        (atomPair (literalPort a.1)) (atomPair (literalPort b.1)) := by
  have read (t : Tip v g) (a : Name v g) (ok : C.tipOK t)
      (e : readTip C.witness t=some a) : a∈C.names := by
    cases t with
    | inl w => exact Option.some.inj e ▸ ok
    | inr i =>
      change i<holes C.shape at ok
      omega
  let port (p : ActiveProbe v g c) := literalPort (p.addr C.witness)
  have sites (p : ActiveProbe v g c) (m : p∈C.probes) :
      (atomPair (port p)).1∈C.names ∧ (atomPair (port p)).2∈C.names := by
    obtain ⟨u,w⟩ := C.well_typed p m
    obtain ⟨a,b,ea,eb,eq⟩ := C.probes_law C.size C.legal p m
    have a0 := read _ a u ea
    have b0 := read _ b w eb
    dsimp only [port]
    rcases eq with eq|eq
    · rw [eq];exact ⟨a0,b0⟩
    · rw [eq];exact ⟨b0,a0⟩
  rw [trace_reads]
  apply List.pairwise_map.mpr
  apply (List.pairwise_map.mp (C.probes_distinct C.size C.legal)).imp_of_mem
  intro u w mu mw ne
  exact actual_atom_tag_separation _ _ C.names dist (port u) (port w)
    (fun e => ne (literal_port_inj e))
    (sites u mu).1 (sites u mu).2 (sites w mw).1 (sites w mw).2

theorem pin_all (X : Trace v) :
    holes (X.map some)=0 ∧ pins (X.map some)=X ∧ plug (X.map some) []=X := by
  induction X with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x X ih =>
    change holes (X.map some)=0 ∧ x::pins (X.map some)=x::X ∧
      x::plug (X.map some) []=x::X
    exact ⟨ih.1,congrArg (List.cons x) ih.2.1,congrArg (List.cons x) ih.2.2⟩

end BulkSlice

theorem BulkGround.far {home : Fin g→Fin v→Prop} (Q : BulkGround home r)
    (base : spread home r (bulkBase S)) (h : J.Static (Q.exclusions S)) :
    J.far home r := by
  intro X m ok
  have len := label_tuple_length m
  have dist := Q.apart base ((h.pass_iff len).mp ok)
  obtain ⟨zero,fixed,hit⟩ := BulkSlice.pin_all X
  let C : BulkSlice J :=
    ⟨X.map some,(by rwa [List.length_map]),[],zero.symm,by rwa [hit]⟩
  have sub : C.names ⊆ bulkBase S ++ X.map Sum.inl := by
    unfold BulkSlice.names
    change Sum.inr S.guest :: (pins (X.map some) ++ _).map Sum.inl ⊆ _
    rw [fixed,List.map_append]
    intro y hy
    rcases List.mem_cons.mp hy with eq|p
    · subst y; exact List.mem_append_left _ (List.mem_cons_self ..)
    rcases List.mem_append.mp p with p|p
    · exact List.mem_append_right _ p
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ p)
  have e : plug C.shape C.witness=X := hit
  have t := C.literal_pairs zero (fun x m y n => dist x (sub m) y (sub n))
  rwa [e] at t

/-! The next construction charges every role its exact ball size and an
independent list of missing-palette or sparse deterministic exceptions. -/
open Classical in
noncomputable def bulkBallHosts (home : Fin g→Fin v→Prop) (r : Nat) (x : Name v g) :
    List (Fin v) :=
  (List.finRange v).filter fun y => decide (Within (hubIncidence home) r x (.inl y))

theorem in_bulk_ball {home : Fin g→Fin v→Prop} {x : Name v g} {y : Fin v} :
    y∈bulkBallHosts home r x ↔ Within (hubIncidence home) r x (.inl y) := by
  simp [bulkBallHosts]

theorem bulk_ball_cap (H : List (HubPlacement v g)) (r : Nat)
    (cap : ∀ a,(rosterIncidence H a).length≤D) (a : Name v g) :
    (bulkBallHosts (rosterHome H) r a).length≤(D+1)^r := by
  let U := (walkBall (rosterIncidence H) r a).filterMap (fun q => match q with
    | .inl y => some y
    | .inr _ => none)
  have sub : bulkBallHosts (rosterHome H) r a ⊆ U := by
    intro y m
    exact List.mem_filterMap.mpr ⟨.inl y,within_walk_ball (rosterIncidence H)
      (fun q => roster_incidence_coverage H q) r a _ (in_bulk_ball.mp m),rfl⟩
  have n : (bulkBallHosts (rosterHome H) r a).Nodup := (List.nodup_finRange v).filter _
  exact Nat.le_trans (n.length_le_of_subset sub)
    (Nat.le_trans (List.length_filterMap_le ..) (walk_ball_length _ _ cap _ _))

structure SparsePalette (v g : Nat) where
  forbidden : Name v g→List (Fin v)
  symmetric : ∀ x y,x∈forbidden (.inl y) → y∈forbidden (.inl x)

noncomputable def SparsePalette.ground (A : SparsePalette v g)
    (H : List (HubPlacement v g)) (r : Nat) : BulkGround (rosterHome H) r where
  banned a := bulkBallHosts (rosterHome H) r a ++ A.forbidden a
  flip x y m := by
    rcases List.mem_append.mp m with m|m
    · exact List.mem_append_left _ (in_bulk_ball.mpr
        (radius_reverse (hub_incidence_symm _) (in_bulk_ball.mp m)))
    · exact List.mem_append_right _ (A.symmetric x y m)
  inside _ _ p := List.mem_append_left _ (in_bulk_ball.mpr p)

theorem SparsePalette.width (A : SparsePalette v g) (H : List (HubPlacement v g))
    (r : Nat) (cap : ∀ a,(rosterIncidence H a).length≤D)
    (thin : ∀ a,(A.forbidden a).length≤b) (boundary : S.fixed≤2) :
    let W := (A.ground H r).exclusions S
    let d := (D+1)^r+b
    W.unary.length≤3*d ∧ ∀ x,(W.pair x).length≤d := by
  apply (A.ground H r).width _ boundary
  intro a
  exact Nat.le_trans (Nat.le_of_eq (List.length_append))
    (Nat.add_le_add (bulk_ball_cap H r cap a) (thin a))

/-- Include a bounded list of earlier neighbors of the primary. These
are names to avoid, not extra color tags on the atom. -/
noncomputable def SparsePalette.withEarlier (A : SparsePalette v g)
    (H : List (HubPlacement v g)) (r : Nat) (prior : List (Fin v)) : SparsePalette v g where
  forbidden
    | .inl x => A.forbidden (.inl x)
    | .inr i => A.forbidden (.inr i) ++
      prior.flatMap (fun y => bulkBallHosts (rosterHome H) r (.inl y))
  symmetric := A.symmetric

theorem SparsePalette.earlier_budget (A : SparsePalette v g) (H : List (HubPlacement v g))
    (r : Nat) (prior : List (Fin v)) (small : prior.length≤2)
    (cap : ∀ a,(rosterIncidence H a).length≤D) (thin : ∀ a,(A.forbidden a).length≤b)
    (a : Name v g) : ((A.withEarlier H r prior).forbidden a).length ≤ b+2*(D+1)^r := by
  cases a with
  | inl x => exact Nat.le_trans (thin (.inl x)) (Nat.le_add_right ..)
  | inr i =>
    apply Nat.le_trans (Nat.le_of_eq List.length_append)
    exact Nat.add_le_add (thin (.inr i))
      (Nat.le_trans (flatMap_length_bound _ _ _ (fun y _ =>
        bulk_ball_cap H r cap (.inl y))) (Nat.mul_le_mul_right _ small))

theorem SparsePalette.earlier_avoided (A : SparsePalette v g) (H : List (HubPlacement v g))
    (r : Nat) (prior : List (Fin v)) {x y : Fin v} (p : x∈prior)
    (close : Within (hubIncidence (rosterHome H)) r (.inl x) (.inl y)) :
    y∈(((A.withEarlier H r prior).ground H r).exclusions S).unary :=
  List.mem_flatMap.mpr ⟨.inr S.guest, List.mem_cons_self ..,
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x,p,in_bulk_ball.mpr close⟩))⟩

end BHPT.AtomPrep.PinMerge
