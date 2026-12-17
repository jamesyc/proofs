module
public import Std

@[expose] public section

/-! Literal marked-edge rounds from Potential-nibble: collide-and-delete
is separate from the set of isolated proposals committed to the matching. -/
namespace BHPT.Nibble

structure Hypergraph (v m : Nat) where
  support : Fin m→List (Fin v)
  vertexNodup : ∀ e, (support e).Nodup
  present : ∀ e, (support e) ≠ []

variable {v m : Nat} {G : Hypergraph v m}

def Away (G : Hypergraph v m) (a b : Fin m) : Prop :=
  ∀ x∈G.support a, x∉G.support b

theorem Away.symm {a b : Fin m} (h : Away G a b) : Away G b a :=
  fun x hx ha => h x ha hx

def clash (G : Hypergraph v m) (a b : Fin m) : Bool :=
  (G.support a).any fun x => decide (x∈G.support b)

theorem clash_iff (G : Hypergraph v m) {a b : Fin m} :
    clash G a b=true ↔ ∃ x∈G.support a,x∈G.support b := by
  simp only [clash,List.any_eq_true,decide_eq_true_eq]

structure State (G : Hypergraph v m) where
  matching : List (Fin m)
  active : Fin v→Bool
  disjoint : matching.Pairwise (Away G)
  unused : ∀ e∈matching, ∀ x∈G.support e, active x=false

def initial (G : Hypergraph v m) : State G :=
  ⟨[],fun _ => true,by simp,by simp⟩

def proposed (S : State G) (hold : Fin m→Bool) (e : Fin m) : Bool :=
  hold e && ((G.support e).all S.active)

theorem proposed_active {S : State G} {hold : Fin m→Bool} {e : Fin m}
    (h : proposed S hold e=true) {x : Fin v} (hx : x∈G.support e) : S.active x=true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hx

def isolated (S : State G) (hold : Fin m→Bool) (e : Fin m) : Bool :=
  proposed S hold e &&
    !((List.finRange m).any fun f => decide (f≠e) && (proposed S hold f && clash G e f))

def selected (S : State G) (hold : Fin m→Bool) : List (Fin m) :=
  (List.finRange m).filter (isolated S hold)

theorem selected_proposed {S : State G} {hold : Fin m→Bool} {e : Fin m}
    (h : e∈selected S hold) : proposed S hold e=true :=
  (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1

theorem selected_away {S : State G} {hold : Fin m→Bool} {a b : Fin m}
    (ha : a∈selected S hold) (hb : b∈selected S hold) (ne : a≠b) : Away G a b := by
  intro x hax hbx
  have hb' := selected_proposed hb
  have hh := (Bool.and_eq_true_iff.mp (List.mem_filter.mp ha).2).2
  have hit : ((List.finRange m).any fun f => decide (f≠a) && (proposed S hold f && clash G a f))=true :=
    List.any_eq_true.mpr ⟨b,List.mem_finRange b, Bool.and_eq_true_iff.mpr ⟨
      decide_eq_true (fun he => ne he.symm),
      Bool.and_eq_true_iff.mpr ⟨hb',(clash_iff G).mpr ⟨x,hax,hbx⟩⟩⟩⟩
  rw [hit] at hh
  cases hh

def swept (S : State G) (hold : Fin m→Bool) (x : Fin v) : Bool :=
  (List.finRange m).any fun e => proposed S hold e && decide (x∈G.support e)

def remaining (S : State G) (hold : Fin m→Bool) (drop : Fin v→Bool) (x : Fin v) : Bool :=
  S.active x && (!swept S hold x && !drop x)

theorem swept_of_proposed {S : State G} {hold : Fin m→Bool} {e : Fin m}
    (p : proposed S hold e=true) {x : Fin v} (hx : x∈G.support e) :
    swept S hold x=true :=
  List.any_eq_true.mpr ⟨e,List.mem_finRange e,Bool.and_eq_true_iff.mpr ⟨p,decide_eq_true hx⟩⟩

/-- Arbitrary raw marks and extra drops give an exact next state. In
particular collided proposals cannot reappear through an already swept
vertex, even though none is counted as matched. -/
def step (S : State G) (hold : Fin m→Bool) (drop : Fin v→Bool) : State G where
  matching := S.matching++selected S hold
  active := remaining S hold drop
  disjoint := by
    apply List.pairwise_append.mpr
    refine ⟨S.disjoint,?_,?_⟩
    · exact ((List.nodup_finRange m).filter _).imp_of_mem
        (fun ha hb ne => selected_away ha hb ne)
    · intro a ha b hb x hax hbx
      have unused := S.unused a ha x hax
      have active := proposed_active (selected_proposed hb) hbx
      rw [unused] at active
      cases active
  unused := by
    intro e he x hx
    rcases List.mem_append.mp he with h|h
    · simp [remaining,S.unused e h x hx]
    · simp [remaining,swept_of_proposed (selected_proposed h) hx]

theorem next_subset (S : State G) (hold : Fin m→Bool) (drop : Fin v→Bool)
    {x : Fin v} (hx : (step S hold drop).active x=true) : S.active x=true :=
  (Bool.and_eq_true_iff.mp hx).1

theorem selected_exhausts (S : State G) (hold : Fin m→Bool) (drop : Fin v→Bool)
    {e : Fin m} (he : proposed S hold e=true) {x : Fin v} (hx : x∈G.support e) :
    (step S hold drop).active x=false := by
  change remaining S hold drop x=false
  simp [remaining,swept_of_proposed he hx]

theorem matching_unique (S : State G) : S.matching.Nodup := by
  apply S.disjoint.imp
  intro e f disj eq
  subst f
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (G.present e)
  exact disj x hx hx

def run (S : State G) : List ((Fin m→Bool)×(Fin v→Bool)) → State G
  | [] => S
  | (mark,drop)::L => run (step S mark drop) L

/-- Finite iteration returns a matching permitted by the original host
token system, without any probabilistic assumption on the input marks. -/
theorem run_matching (G : Hypergraph v m) (R : List ((Fin m→Bool)×(Fin v→Bool))) :
    ((run (initial G) R).matching).Nodup ∧
      ((run (initial G) R).matching).Pairwise (Away G) :=
  ⟨matching_unique _,(run (initial G) R).disjoint⟩

end BHPT.Nibble
