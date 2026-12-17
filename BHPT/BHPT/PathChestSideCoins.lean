module
public import BHPT.PathChestRepair
public import BHPT.BinaryExposureControls

@[expose] public section

/-! One fair coin per unordered side edge.  Different tests may
reuse a coin; within a single test the surviving candidate indices
inspect disjoint sets of coins. -/

namespace BHPT.PathCase
open Orientation TerminalMoments Coins
variable {b j : Nat}

abbrev SideCoin (b : Nat) := Bool × Arc b

namespace SideCoin
variable (C : Chest b j)

def addresses (s : Bool) : List (SideCoin b) :=
  (C.side s).edges.map fun e => (s,e.val)

def table : List (SideCoin b) := addresses C false ++ addresses C true

theorem nd : (table C).Nodup := by
  have h (s : Bool) : (addresses C s).Nodup :=
    nodup_key (C.side s).nodup fun _ _ _ _ e => Subtype.ext (congrArg Prod.snd e)
  refine List.nodup_append.mpr ⟨h false,h true,?_⟩
  intro a ha d hd eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd
  cases eq

def sample (ω : SideCoin b → Bool) : Direction b :=
  fun s => (C.side s).edges.map fun e => directed e (ω (s,e.val))

theorem actual (ω : SideCoin b → Bool) (s : Bool) :
    Orients (C.side s) (sample C ω s) := by
  unfold Orients sample
  rw [List.map_map]
  exact List.Perm.of_eq (List.map_congr_left fun e _ => directed_names e _)

def bit (a : Arc b) := decide (a.1.val < a.2.val)

theorem directed_bit (e : Edge b) (t : Bool) : bit (directed e t) = t := by
  have h : e.low.val < e.high.val := e.property
  cases t
  · exact decide_eq_false (Nat.not_lt_of_le (Nat.le_of_lt h))
  · exact decide_eq_true h

theorem reconstruct {a : Arc b} {e : Edge b} (h : name a = e.val) :
    directed e (bit a) = a := by
  have n : e.low.val < e.high.val := e.property
  unfold name at h
  split at h
  · rw [h]
    have d : bit e.val = true := decide_eq_true e.property
    rw [d]
    rfl
  · have h' : a = e.val.swap := by rw [← h,Prod.swap_swap]
    rw [h']
    have d : bit e.val.swap = false := decide_eq_false (Nat.not_lt_of_le (Nat.le_of_lt n))
    rw [d]
    rfl

theorem realized (s : Bool) {a : Arc b}
    (ok : name a ∈ (C.side s).edges.map Subtype.val) (ω : SideCoin b → Bool) :
    a ∈ sample C ω s ↔ bit a = ω (s,name a) := by
  constructor
  · intro h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    rw [directed_bit,directed_names]
  · intro h
    obtain ⟨e,he,hv⟩ := List.mem_map.mp ok
    rw [← hv] at h
    exact List.mem_map.mpr ⟨e,he,by rw [← h,reconstruct hv.symm]⟩

end SideCoin

namespace Pole
variable {C : Chest b j}

def request (p : Pole b) (z : Fin b) : SideCoin b × Bool :=
  ((p.plus,name (p.base,z)),SideCoin.bit (p.ray z))

theorem request_mem {p : Pole b} {z : Fin b} (ok : p.physical C z = true) :
    (p.request z).1 ∈ SideCoin.table C := by
  obtain ⟨e,he,hv⟩ := List.mem_map.mp (of_decide_eq_true ok)
  have m : (p.request z).1 ∈ SideCoin.addresses C p.plus :=
    List.mem_map.mpr ⟨e,he,Prod.ext rfl hv⟩
  apply List.mem_append.mpr
  cases h : p.plus
  · exact .inl (h ▸ m)
  · exact .inr (h ▸ m)

theorem request_agree {p : Pole b} {z : Fin b} (ok : p.physical C z = true)
    (ω : SideCoin b → Bool) :
    validBit (some (p.request z).2) (ω (p.request z).1) =
      p.sees (SideCoin.sample C ω) z := by
  have m : name (p.ray z) ∈ (C.side p.plus).edges.map Subtype.val := by
    rw [p.name_ray]
    exact of_decide_eq_true ok
  apply Bool.eq_iff_iff.mpr
  simp only [request,validBit,beq_iff_eq,sees,decide_eq_true_eq,
    SideCoin.realized _ _ m, name_ray]

theorem same_address {p q : Pole b} {z : Fin b}
    (e : (p.request z).1 = (q.request z).1) : p.label = q.label := by
  have h := congrArg Prod.snd e
  change name (p.base,z) = name (q.base,z) at h
  have hz (x : Fin b) : opposite z (name (x,z)) = x :=
    (congrArg (opposite z) (name_swap (z,x))).trans (opposite_name z x)
  have g : p.plus = q.plus := congrArg (fun a : SideCoin b => a.1) e
  exact Prod.ext g
    ((hz _).symm.trans ((congrArg (opposite z) h).trans (hz _)))

end Pole

namespace SideProbe
variable (T : SideProbe b) (C : Chest b j)

def alive := (List.finRange b).filter (T.before C)
def wishes (z : Fin b) := T.poles.map (fun p => p.request z)

theorem raw_length : (T.alive C).length = T.raw C :=
  List.countP_eq_length_filter.symm

theorem raw_bound : (T.alive C).length ≤ b := by
  simpa only [alive,List.length_finRange] using List.length_filter_le (T.before C) (List.finRange b)

theorem checked {z : Fin b} (hz : z ∈ T.alive C) {p : Pole b}
    (hp : p ∈ T.poles) : p.physical C z = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hz).2).2 p hp

theorem wishes_nd (z : Fin b) : ((T.wishes z).map Prod.fst).Nodup := by
  rw [wishes,List.map_map]
  refine nodup_key (nodup_of_key T.separate) ?_
  intro p hp q hq e
  exact key_injective T.separate hp hq (Pole.same_address e)

theorem wishes_sub {z : Fin b} (hz : z ∈ T.alive C) :
    (T.wishes z).map Prod.fst ⊆ SideCoin.table C := by
  rw [wishes,List.map_map]
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact Pole.request_mem (T.checked C hz hp)

theorem wishes_unique {z w : Fin b} {a : SideCoin b}
    (hz : z ∈ T.alive C) (u : a ∈ (T.wishes z).map Prod.fst)
    (v : a ∈ (T.wishes w).map Prod.fst) : z = w := by
  rw [wishes,List.map_map] at u v
  obtain ⟨p,_,eq⟩ := List.mem_map.mp u
  obtain ⟨q,hq,eq'⟩ := List.mem_map.mp v
  have n : z ≠ q.base := Pole.available (T.checked C hz hq)
  have h := congrArg Prod.snd (eq.trans eq'.symm)
  change name (p.base,z) = name (q.base,w) at h
  unfold name at h
  split at h <;> split at h <;> simp at h <;> grind

theorem takes_iff {z : Fin b} (hz : z ∈ T.alive C) (ω : SideCoin b → Bool) :
    takes (T.wishes z) ω = T.after (SideCoin.sample C ω) z := by
  have gate : T.gate z = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hz).2).1
  apply Bool.eq_iff_iff.mpr
  simp only [takes,wishes,List.all_map,Function.comp_def,after,gate,Bool.true_and,List.all_eq_true]
  constructor
  · intro h p hp
    rw [← Pole.request_agree (T.checked C hz hp)]
    exact h p hp
  · intro h p hp
    rw [Pole.request_agree (T.checked C hz hp)]
    exact h p hp

end SideProbe

end BHPT.PathCase
