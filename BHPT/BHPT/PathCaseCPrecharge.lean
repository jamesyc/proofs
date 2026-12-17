module
public import BHPT.PathCaseCProtectedMenu
public import BHPT.PathCaseMaskTrim
public import BHPT.PathCaseDHall

@[expose] public section

/-! Real C chronological precharges. The exceptional odd star has
its own witness; other labels are charged at most twice per actual
visit. Future prespecified visits are never mistaken for newly free
labels, and their incidence budget is added only once. -/

namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

variable {v : Nat} {G : Graph v}

structure Entry (G : Graph v) (g : Nat) where
  guest : Fin g
  length : Nat
  route : Run G length
  fixed : List (Fin (length+1))

def sites {g : Nat} (A : Entry G g) : List (Fin v) :=
  (List.finRange (A.length+1)).map A.route.site

def held {g : Nat} (A : Entry G g) : List (Fin v) := A.fixed.map A.route.site

def visits {g : Nat} (W : List (Entry G g)) : List (Fin v) := W.flatMap sites
def planned {g : Nat} (W : List (Entry G g)) : List (Fin v) := W.flatMap held
def physical {g : Nat} (W : List (Entry G g)) : List (Edge v) := W.flatMap fun A => A.route.edges

theorem sites_nd {g : Nat} (A : Entry G g) : (sites A).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne h => ne (A.route.inj h))

theorem sites_visits {g : Nat} (A : Entry G g) (x : Fin v) : x∈sites A ↔ A.route.visits x=true := by
  rw [A.route.visits_iff]
  simp [sites]

theorem fixed_or_new {g : Nat} (A : Entry G g) (x : Fin v) (h : x∈sites A) :
    x∈held A ∨ ∃ i∉A.fixed,A.route.site i=x := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  by_cases f : i∈A.fixed
  · exact .inl (List.mem_map.mpr ⟨i,f,rfl⟩)
  · exact .inr ⟨i,f,rfl⟩

theorem site_charge {g : Nat} (W : List (Entry G g)) (A : Entry G g) (cap : Nat)
    (old : ∀ x,column (visits W) x≤cap+column (planned W) x)
    (fresh : ∀ i∉A.fixed,column (visits W) (A.route.site i)<cap) :
    ∀ x,column (visits (A::W)) x≤cap+column (planned (A::W)) x := by
  intro x
  have c := DHall.column_one (sites_nd A) x
  have h := old x
  change column (sites A++visits W) x≤cap+column (held A++planned W) x
  simp only [column,List.countP_append] at c h ⊢
  by_cases seen : x∈sites A
  · rcases fixed_or_new A x seen with fixed|new
    · have z : 1≤(held A).countP (· == x) := List.countP_pos_iff.mpr ⟨x,fixed,by simp⟩
      omega
    · obtain ⟨i,hi,rfl⟩ := new
      have r := fresh i hi
      unfold column at r
      omega
  · have z : (sites A).countP (· == x)=0 := List.countP_eq_zero.mpr
      (fun a ha e => seen ((beq_iff_eq.mp e) ▸ ha))
    omega

theorem paid_incidence {g : Nat} (W : List (Entry G g)) (x : Fin v) :
    edgeIncidence x (physical W)≤2*column (visits W) x := by
  induction W with
  | nil => simp [physical,edgeIncidence,column,visits]
  | cons A W ih =>
    rw [physical,List.flatMap_cons,edgeIncidence_append]
    change _≤2*column (sites A++visits W) x
    have p : column (sites A++visits W) x=column (sites A) x+column (visits W) x := List.countP_append
    rw [p]
    change edgeIncidence x A.route.edges+edgeIncidence x (physical W)≤_
    by_cases y : x∈sites A
    · have b : 0<column (sites A) x := List.countP_pos_iff.mpr ⟨x,y,by simp⟩
      have c := A.route.incidence_le_two x
      omega
    · have h : A.route.visits x=false := by
        cases e : A.route.visits x
        · rfl
        · exact False.elim (y ((sites_visits A x).mpr e))
      have c := A.route.incidence_zero_of_away x h
      omega

def hot {g : Nat} (W : List (Entry G g)) (cap : Nat) : List (Fin v) :=
  fullColumns (visits W) cap

theorem hot_length {g : Nat} (W : List (Entry G g)) (cap h k : Nat)
    (lengths : ∀ A∈W,A.length+1≤k) (budget : W.length*k<(h+1)*cap) :
    (hot W cap).length≤h := by
  have s : (visits W).length≤W.length*k := by
    unfold visits
    rw [List.length_flatMap]
    have d := DegreeLedger.sum_map_le W (fun A => (sites A).length) (fun _ => k)
      (fun A h => by simpa [sites] using lengths A h)
    rwa [DegreeLedger.sum_map_const,Nat.mul_comm] at d
  exact fullColumns_bound _ _ _ (Nat.lt_of_le_of_lt s budget)

def guestBan {g : Nat} (W : List (Entry G g)) (i : Fin g) : List (Fin v) :=
  (W.filter fun a => a.guest==i).flatMap sites

theorem guestBan_length {g : Nat} (W : List (Entry G g)) (i : Fin g) (K k : Nat)
    (len : ∀ A∈W,A.length+1≤k) (row : (W.filter fun a => a.guest==i).length≤K) :
    (guestBan W i).length≤K*k := by
  rw [guestBan,List.length_flatMap]
  have d := DegreeLedger.sum_map_le (W.filter (fun a => a.guest==i))
    (fun A => (sites A).length) (fun _ => k) (fun A h => by
      simpa [sites] using len A (List.mem_filter.mp h).1)
  rw [DegreeLedger.sum_map_const,Nat.mul_comm] at d
  exact Nat.le_trans d (Nat.mul_le_mul_right k row)

end BHPT.PathCase.CPrecharge
