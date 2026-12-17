module
public import BHPT.PathChestProbe

@[expose] public section

/-! Deterministic transfer of all local conjunctions across exact
outdegree correction. Charge the other label of each flipped edge,
not the whole neighbourhood or a multiple of its degree. -/

namespace BHPT.PathCase
open Orientation
variable {b j : Nat}

def opposite (x : Fin b) (e : Arc b) : Fin b := if e.1 = x then e.2 else e.1

@[simp] theorem opposite_name (x z : Fin b) : opposite x (name (x,z)) = z := by
  unfold name
  split
  · simp [opposite]
  · simp [opposite]
    grind

theorem edge_opposite (x : Fin b) (e : Edge b)
    (h : x = e.low ∨ x = e.high) : name (x, opposite x e.val) = e.val := by
  have hn : name e.val = e.val := ite_eq_left (Nat.le_of_lt e.property)
  rcases h with h | h
  · have he : e.val.1 = x := h.symm
    rw [opposite, ite_eq_left he, ← he]
    exact hn
  · have he : e.val.2 = x := h.symm
    have hd : e.val.1 ≠ x := fun k => e.low_ne_high (k.trans he.symm)
    rw [opposite, ite_eq_right hd, ← he]
    exact (name_swap e.val).trans hn

theorem SideProbe.single_raw (C : Chest b j) (s : Bool) (x : Fin b) :
    (single s x).raw C = (C.side s).degree x := by
  let G := C.side s
  let E := G.edges.filter (fun e => decide (x = e.low ∨ x = e.high))
  let k := fun e : Edge b => opposite x e.val
  have hold (e : Edge b) (he : e ∈ E) : name (x,k e) = e.val :=
    edge_opposite x e (of_decide_eq_true (List.mem_filter.mp he).2)
  have nd : (E.map k).Nodup := by
    refine nodup_key (G.nodup.filter _) ?_
    intro a ha d hd eq
    exact Subtype.ext ((hold a ha).symm.trans ((congrArg (fun z => name (x,z)) eq).trans (hold d hd)))
  have perm : ((List.finRange b).filter ((single s x).before C)).Perm (E.map k) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd).mpr
    intro z
    have iff : (single s x).before C z = true ↔ name (x,z) ∈ G.edges.map Subtype.val := by
      simp [single, before, Pole.physical, G]
    rw [List.mem_filter, iff, and_iff_right (List.mem_finRange z)]
    constructor
    · intro h
      obtain ⟨e,he,eq⟩ := List.mem_map.mp h
      have touch : x = Edge.low e ∨ x = Edge.high e := by
        unfold Edge.low Edge.high
        rw [eq]
        unfold name
        split <;> simp
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he,decide_eq_true touch⟩,
        by dsimp [k]; rw [eq,opposite_name]⟩
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨e,(List.mem_filter.mp he).1,(hold e he).symm⟩
  rw [raw,List.countP_eq_length_filter,perm.length_eq,List.length_map]
  rfl

/-- Two-sided integer error envelope. -/
structure Window (a d e : Nat) : Prop where
  left : a ≤ d+e
  right : d ≤ a+e

namespace Window
variable {a d c e f : Nat}

theorem trans (p : Window a d e) (q : Window d c f) : Window a c (e+f) := by
  rcases p with ⟨_,_⟩
  rcases q with ⟨_,_⟩
  constructor <;> omega

theorem scale (p : Window a d e) (k : Nat) : Window (k*a) (k*d) (k*e) := by
  constructor
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ p.left
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ p.right

theorem enlarge (p : Window a d e) (h : e ≤ f) : Window a d f :=
  ⟨Nat.le_trans p.left (Nat.add_le_add_left h _),
    Nat.le_trans p.right (Nat.add_le_add_left h _)⟩

end Window

namespace Switches

def touched (F : Direction b) (p : Pole b) : List (Fin b) :=
  ((F p.plus).filter (attached p.base)).map (opposite p.base)

theorem touched_either {F : Direction b} {p : Pole b} {z : Fin b}
    (h : p.ray z ∈ F p.plus ∨ (p.ray z).swap ∈ F p.plus) :
    z ∈ touched F p := by
  have a : attached p.base (p.ray z) = true := by
    unfold Pole.ray
    split <;> simp [attached]
  have d : opposite p.base (p.ray z) = z := by
    unfold Pole.ray
    split <;> simp [opposite] <;> grind
  rcases h with h | h
  · exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h,a⟩,d⟩
  · have f : attached p.base (p.ray z).swap = true := by
      simpa only [attached,Prod.fst_swap,Prod.snd_swap,or_comm] using a
    have k : opposite p.base (p.ray z).swap = z := by
      unfold Pole.ray
      split <;> simp [opposite] <;> grind
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h,f⟩,k⟩

variable {A : Direction b} {d : Bool → Fin b → Nat} {H F : Nat}
    (R : ∀ s, Repair (A s) (d s) H F)

def output : Direction b := fun s => (R s).arcs
def flips : Direction b := fun s => (R s).flipped

theorem unchanged (p : Pole b) (z : Fin b) (away : z ∉ touched (flips R) p) :
    p.sees A z = p.sees (output R) z := by
  have n : p.ray z ∉ (R p.plus).flipped :=
    fun h => away (touched_either (.inl h))
  have m : (p.ray z).swap ∉ (R p.plus).flipped :=
    fun h => away (touched_either (.inr h))
  have ns : p.ray z ∉ (R p.plus).flipped.map Prod.swap := by
    intro h
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
    apply m
    rw [← eq, Prod.swap_swap]
    exact hu
  apply Bool.eq_iff_iff.mpr
  simp [Pole.sees,output,(R p.plus).literal,ns,Binary.complement,n]

theorem loss (T : SideProbe b) :
    Window (T.hits A) (T.hits (output R)) (T.poles.length*(H+2*F)) := by
  let bad := T.poles.flatMap (touched (flips R))
  have bound : bad.length ≤ T.poles.length*(H+2*F) := by
    have h := DegreeLedger.sum_map_le T.poles (fun p => (touched (flips R) p).length)
      (fun _ => H+2*F) (fun p _ => by
        rw [touched,List.length_map]
        exact (R p.plus).touchBound p.base)
    rw [DegreeLedger.sum_map_const,Nat.mul_comm] at h
    simpa only [bad,List.length_flatMap,Function.comp_def] using h
  have agree (z : Fin b) (hz : z ∉ bad) : T.after A z = T.after (output R) z := by
    have eq (p : Pole b) (hp : p ∈ T.poles) : p.sees A z = p.sees (output R) z :=
      unchanged R p z (fun m => hz (List.mem_flatMap.mpr ⟨p,hp,m⟩))
    apply Bool.eq_iff_iff.mpr
    simp only [SideProbe.after,Bool.and_eq_true_iff,List.all_eq_true]
    exact ⟨fun h => ⟨h.1,fun p hp => (eq p hp) ▸ h.2 p hp⟩,
      fun h => ⟨h.1,fun p hp => (eq p hp).symm ▸ h.2 p hp⟩⟩
  have one (X Y : Direction b)
      (h : ∀ z, z ∉ bad → T.after X z = T.after Y z) :
      T.hits X ≤ T.hits Y + bad.length := by
    unfold SideProbe.hits
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,← List.length_append]
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
    intro z hz
    by_cases hb : z ∈ bad
    · exact List.mem_append.mpr (.inr hb)
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr
       ⟨List.mem_finRange _, (h z hb) ▸ (List.mem_filter.mp hz).2⟩))
  exact (Window.mk (one A _ agree) (one _ A fun z h => (agree z h).symm)).enlarge bound

end Switches
end BHPT.PathCase
