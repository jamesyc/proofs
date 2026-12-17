module
public import BHPT.PathChestAnnulus

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

/-! An upper bound on both incidence projections of an arbitrary
part of the annulus, even if the already selected tips depend on the
previous choices. -/
def ban (B : List (Chip b)) (r : Bool) (u : Site b) : List (Fin b) :=
  (B.filter (fun a => decide (source r a.1 = u))).map Prod.snd

theorem ban_mass (B : List (Chip b)) (r : Bool) (u : Site b) :
    mass (ban B r u) = mass (fan (B.map Prod.fst) r u) := by
  unfold mass ban fan
  rw [List.length_map,List.filter_map,List.length_map]
  rfl

theorem ban_mem {B : List (Chip b)} {a : Chip b} (h : a ∈ B)
    (r) (eq : source r a.1 = u) : a.2 ∈ ban B r u :=
  List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨h,decide_eq_true eq⟩,rfl⟩

def localCap (E : ArcStock b) (O : List (Fin b)) (ε : Rat) :=
  ∀ c, ∀ s ∈ sites O, c ≠ s.1 → Round.neighbours E c O [s] ≤ ε

theorem ban_bound {B : List (Chip b)} (h : localCap E O ε) (uO : u.2 ∈ O)
    (ok : Valid E) (nd : (B.map Prod.fst).Nodup)
    (sub : B.map Prod.fst ⊆ rim O E) (r) : mass (ban B r u) ≤ ε := by
  rw [ban_mass]
  exact Rat.le_trans (fan_bound r u ok nd sub) (h _ _ (at_site.mpr uO) (opposite_side r u))

def compatible (a d : Chip b) := ∀ r, source r a.1 = source r d.1 → a.2 ≠ d.2

def acceptable (E : ArcStock b) (I : List (Fin b)) (a : Chip b) :=
  a.2 ∈ I ∧ canSee E a.1.1.1.prev [a.1.1,a.1.2] a.2 = true

theorem rat_append {α : Type} (s t : List α) :
    mass (s++t) = mass s + mass t := by simp [mass,Rat.natCast_add]

def rich (E : ArcStock b) (I O : List (Fin b)) (ε : Rat) :=
  ∀ e ∈ rim O E, ε+ε < Round.neighbours E e.1.1.prev I [e.1,e.2]

theorem choose_tip (h : localCap E O ε) (ok : Valid E) (nd : I.Nodup)
    (many : rich E I O ε) {e : Rim b} (he : e ∈ rim O E)
    {B : List (Chip b)} (simple : (B.map Prod.fst).Nodup)
    (sub : B.map Prod.fst ⊆ rim O E) :
    ∃ t, acceptable E I (e,t) ∧ ∀ a ∈ B, compatible (e,t) a := by
  have ho := (rim_iff.mp he).2
  let block := ban B true e.1 ++ ban B false e.2
  have bound : mass block ≤ ε+ε := by
    unfold block
    rw [rat_append]
    have p := ban_bound h ho.1 ok simple sub true
    have q := ban_bound h ho.2 ok simple sub false
    grind only
  let good := I.filter (canSee E e.1.1.prev [e.1,e.2])
  have gap : mass block < mass good := by
    have q := many e he
    unfold Round.neighbours at q
    rw [List.countP_eq_length_filter] at q
    change ε+ε < mass good at q
    grind only
  have ex : ∃ t ∈ good, t ∉ block := by
    apply Classical.byContradiction
    intro fail
    have sub' : good ⊆ block := fun t ht => Classical.byContradiction (fun k => fail ⟨t,ht,k⟩)
    have rev : mass good ≤ mass block := Rat.natCast_le_natCast.mpr
      (List.Nodup.length_le_of_subset (show good.Nodup from nd.filter _) sub')
    grind only
  obtain ⟨t,ht,no⟩ := ex
  refine ⟨t,List.mem_filter.mp ht,?_⟩
  intro a ha r eq same
  change t = a.2 at same
  apply no
  rw [same]
  cases r
  · exact List.mem_append_right _ (ban_mem ha false eq.symm)
  · exact List.mem_append_left _ (ban_mem ha true eq.symm)

end BHPT.PathCase.Engine.Clear
