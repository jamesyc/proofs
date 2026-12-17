module
public import BHPT.PathCaseCPrecharge
public import BHPT.OriginalStock

@[expose] public section

/-! Pick the actual available guest and remaining original path for
one reserved C edge. Previous occupied sites and saturated guests
are charged from the real already-paid request list. -/

namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

variable {v g : Nat} {G : Graph v}

def users (W : List (Entry G g)) (x : Fin v) : List (Fin g) :=
  (W.filter fun a => a.route.visits x).map Entry.guest

theorem users_length (W : List (Entry G g)) (x : Fin v) :
    (users W x).length≤column (visits W) x := by
  unfold users column visits
  rw [List.length_map,List.countP_flatMap]
  have e := DegreeLedger.sum_map_le W (fun A => if A.route.visits x then 1 else 0)
    (fun A => (sites A).countP (· == x)) (fun A _ => by
      by_cases b : A.route.visits x
      · rw [ite_eq_left b]
        exact List.countP_pos_iff.mpr ⟨x,(sites_visits A x).mpr b,by simp⟩
      · simp [b])
  have h := DegreeLedger.sum_filter_as_weight W (fun A => A.route.visits x) (fun _ => 1)
  rw [DegreeLedger.sum_map_const,Nat.one_mul] at h
  rwa [h]

theorem guestBan_user (W : List (Entry G g)) (i : Fin g) (x : Fin v) :
    x∈guestBan W i ↔ i∈users W x := by
  unfold guestBan users
  simp only [List.mem_flatMap,List.mem_filter,List.mem_map,beq_iff_eq]
  constructor
  · rintro ⟨A,⟨h,e⟩,m⟩
    exact ⟨A,⟨h,(sites_visits A x).mp m⟩,e⟩
  · rintro ⟨A,⟨h,m⟩,e⟩
    exact ⟨A,⟨h,e⟩,(sites_visits A x).mpr m⟩

/-- The actual two endpoint vacancies, not upper proxies. -/
theorem choose_guest (W : List (Entry G g)) (x y : Fin v) (free : Fin g→Fin v→Bool)
    (rowCap xCap yCap sCap : Nat)
    (payX : column (visits W) x≤xCap) (payY : column (visits W) y≤yCap)
    (mass : W.length<(sCap+1)*rowCap)
    (stock : xCap+yCap+sCap<((List.finRange g).filter fun i => free i x&&free i y).length) :
    ∃ a : Fin g, free a x=true ∧ free a y=true ∧ x∉guestBan W a ∧ y∉guestBan W a ∧
      column (W.map Entry.guest) a<rowCap := by
  let U := (List.finRange g).filter fun i => free i x && free i y
  let S := fullColumns (W.map Entry.guest) rowCap
  let R := users W x++users W y++S
  have sLen := fullColumns_bound (W.map Entry.guest) rowCap sCap (by simpa using mass)
  have rLen : R.length≤xCap+yCap+sCap := by
    simp only [R,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans (users_length W x) payX)
      (Nat.le_trans (users_length W y) payY)) sLen
  obtain ⟨a,am,away⟩ := fresh_of_length_lt ((List.nodup_finRange _).filter _)
    (Nat.lt_of_le_of_lt rLen stock)
  have m := Bool.and_eq_true_iff.mp (List.mem_filter.mp (show a∈U from am)).2
  refine ⟨a,m.1,m.2,?_,?_,?_⟩
  · exact fun h => away (List.mem_append_left _ (List.mem_append_left _ ((guestBan_user W a x).mp h)))
  · exact fun h => away (List.mem_append_left _ (List.mem_append_right _ ((guestBan_user W a y).mp h)))
  · apply Classical.byContradiction
    intro h
    exact away (List.mem_append_right _
      (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by omega)⟩))

private theorem banned_count {t : Nat} (I : List (Fin t)) (nd : I.Nodup)
    (p : Fin t→Fin v) (inj : ∀ {a b},p a=p b→a=b) (B : List (Fin v)) :
    (I.filter fun i => decide (p i∈B)).length≤B.length := by
  let R := I.filter fun i => decide (p i∈B)
  have n : (R.map p).Nodup := List.pairwise_map.mpr ((nd.filter _).imp fun ne h => ne (inj h))
  have b : R.map p⊆B := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  simpa only [List.length_map] using n.length_le_of_subset b

/-- A hot host excludes at most one entry in each original endpoint
map, and paid IDs are charged as a separate finite collection. -/
theorem choose_request {t : Nat} (I : List (Fin t)) (nd : I.Nodup)
    (used : List (Fin t)) (A Z : Fin t→Fin v) (hot : List (Fin v))
    (injA : ∀ {a b},A a=A b→a=b) (injZ : ∀ {a b},Z a=Z b→a=b)
    (stock : used.length+2*hot.length<I.length) :
    ∃ a∈I,a∉used ∧ A a∉hot ∧ Z a∉hot := by
  let left := I.filter fun i => decide (A i∈hot)
  let right := I.filter fun i => decide (Z i∈hot)
  let B := used++left++right
  have x := banned_count I nd A injA hot
  have y := banned_count I nd Z injZ hot
  have b : B.length≤used.length+2*hot.length := by
    simp only [B,List.length_append]
    change left.length≤hot.length at x
    change right.length≤hot.length at y
    omega
  obtain ⟨a,ha,f⟩ := fresh_of_length_lt nd (Nat.lt_of_le_of_lt b stock)
  refine ⟨a,ha,fun h => f (List.mem_append_left _ (List.mem_append_left _ h)),?_,?_⟩
  · exact fun h => f (List.mem_append_left _ (List.mem_append_right _
      (List.mem_filter.mpr ⟨ha,decide_eq_true h⟩)))
  · exact fun h => f (List.mem_append_right _ (List.mem_filter.mpr ⟨ha,decide_eq_true h⟩))

end BHPT.PathCase.CPrecharge
