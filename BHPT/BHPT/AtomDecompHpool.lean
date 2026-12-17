module
public import BHPT.AtomDecompHpath

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp PathCase

variable {n g c K w l j u : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}

structure Groups (g : Nat) where
  first : List (Fin g)
  second : List (Fin g)
  third : List (Fin g)
  distinct : (first++second++third).Nodup

namespace Groups

variable (J : Groups g)

def rows := J.first++J.second++J.third

theorem split (L : List (Fin g)) (d : L.Nodup) (a b : Nat) (room : a+b≤L.length) :
    ∃ J : Groups g,J.rows=L ∧ J.first.length=a ∧ J.second.length=b ∧
      J.third.length=L.length-a-b := by
  have e : L.take a ++ (L.drop a).take b ++ (L.drop a).drop b=L := by
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  refine ⟨⟨_,_,_,e.symm ▸ d⟩,e,?_,?_,?_⟩
  · exact (List.length_take).trans (Nat.min_eq_left (by omega))
  · exact (List.length_take).trans (Nat.min_eq_left (by rw [List.length_drop];omega))
  · simp only [List.length_drop]

def amount (i : Fin g) :=
  if i∈J.first then J.rows.length else
  if i∈J.second then J.second.length else
  if i∈J.third then J.rows.length else 0

def shape (i : Fin g) : CropKind :=
  if i∈J.third then .seven else .eleven

theorem active {i} (h : 0<J.amount i) : i∈J.rows := by
  unfold amount at h
  unfold rows
  rw [List.mem_append,List.mem_append]
  split at h
  · exact .inl (.inl ‹_›)
  split at h
  · exact .inl (.inr ‹_›)
  split at h
  · exact .inr ‹_›
  omega

theorem max_amount (i) : J.amount i≤J.rows.length := by
  have x : J.second.length≤J.rows.length := by
    unfold rows
    rw [List.length_append,List.length_append]
    omega
  unfold amount
  split
  · omega
  split
  · omega
  split <;> omega

theorem in_first {i} (h : i∈J.first) :
    J.amount i=J.rows.length ∧ J.shape i=.eleven :=
  ⟨ite_eq_left h,ite_eq_right (fun t =>
    (List.nodup_append.mp J.distinct).2.2 _ (List.mem_append_left _ h) _ t rfl)⟩

theorem in_second {i} (h : i∈J.second) :
    J.amount i=J.second.length ∧ J.shape i=.eleven := by
  have d := List.nodup_append.mp J.distinct
  have n : i∉J.first := fun t => (List.nodup_append.mp d.1).2.2 _ t _ h rfl
  exact ⟨(ite_eq_right n).trans (ite_eq_left h),
    ite_eq_right (fun t => d.2.2 _ (List.mem_append_right _ h) _ t rfl)⟩

theorem in_third {i} (h : i∈J.third) :
    J.amount i=J.rows.length ∧ J.shape i=.seven := by
  have n : i∉J.first++J.second := fun t => (List.nodup_append.mp J.distinct).2.2 _ t _ h rfl
  have a : i∉J.first := fun t => n (List.mem_append_left _ t)
  have b : i∉J.second := fun t => n (List.mem_append_right _ t)
  exact ⟨(ite_eq_right a).trans ((ite_eq_right b).trans (ite_eq_left h)),ite_eq_left h⟩

end Groups

/-- Core, pool and parity tips are fixed *before* the exceptional
set and the order among the reserve rows are known. -/
structure Deck {F : Family g} (P : (i : Fin g)→BarePacking (F i)) (c n j u : Nat) where
  pool : List (Fin g)
  unique : pool.Nodup
  large : pool.length=2*j
  rich : pool ⊆ richRows (hostOrder n) c (fun i => (P i).count)
  batch : Batch F
  seats : batch.ids.length=hostOrder n+u
  stay : ∀ i∈pool,batch.rows i=Row.fixed _

namespace Deck

theorem exists_deck (s : NormalStock n F) (big : 3≤n) (pos : 0<c)
    (stock : hostBudget n≤162*c*bareStock F P)
    (small : 32768*c*j≤hostOrder n) (us : 2*u≤n) :
    Nonempty (Deck P c n j u) := by
  let L := richRows (hostOrder n) c (fun i => (P i).count)
  have m := rich_bare s P stock
  have enough : 2*j≤L.length := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<972*c by omega)
    have p : 972*c*(2*j)≤32768*c*j := by
      rw [Nat.mul_left_comm (972*c),←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right j (by omega)
    exact Nat.le_trans p (Nat.le_trans small m)
  let pool := L.take (2*j)
  have size : pool.length=2*j := List.length_take.trans (Nat.min_eq_left enough)
  have jsmall : 32768*j≤hostOrder n := by
    apply Nat.le_trans _ small
    exact Nat.mul_le_mul_right _ (by omega)
  have room : (hostOrder n+u)+2*pool.length≤2*(hostOrder n-1) := by
    unfold hostOrder at jsmall ⊢
    omega
  obtain ⟨W,actual,untouched⟩ := Batch.quota s big pool (hostOrder n+u) room
  exact ⟨⟨pool,((List.nodup_finRange _).filter _).take,size,List.take_subset _ _,
    W,actual,untouched⟩⟩

variable (L : Deck P c n j u)

def Use (bad : List (Fin g)) (J : Groups g) :=
  J.rows⊆L.pool ∧ J.rows.length=j ∧ ∀ i∈J.rows,i∉bad

theorem after_exclusions (bad : List (Fin g)) (few : bad.length≤j)
    (a b : Nat) (fit : a+b≤j) :
    ∃ J : Groups g,L.Use bad J ∧ J.first.length=a ∧ J.second.length=b ∧ J.third.length=j-a-b := by
  let test := fun i => decide (i∈bad)
  let seats := L.pool.filter (fun i => !test i)
  have h : (L.pool.filter test).length≤bad.length := (show (L.pool.filter test).Nodup from L.unique.filter _).length_le_of_subset
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  have available : j ≤ seats.length := by
    have d : (L.pool.filter test).length+seats.length=L.pool.length := Graph.length_filter_split _ test
    have := L.large
    omega
  have siz : (seats.take j).length=j := List.length_take.trans (Nat.min_eq_left available)
  obtain ⟨J,m,x,y,z⟩ := Groups.split (seats.take j) (L.unique.filter _).take a b (by omega)
  refine ⟨J,⟨?_,by rw [m,siz],?_⟩,x,y,?_⟩
  · rw [m]
    exact List.Subset.trans (List.take_subset _ _) (fun _ z => (List.mem_filter.mp z).1)
  · intro i v
    rw [m] at v
    have t : i∈seats := List.mem_of_mem_take v
    simpa [test] using (List.mem_filter.mp t).2
  · rwa [siz] at z

def source := L.batch.adapt P L.pool (fun i h => congrArg Row.body (L.stay i h))

theorem protected_source {i} (h : i∈L.pool) :
    (L.source i).count=(P i).count ∧ (L.batch.rows i).gone=[] := by
  constructor
  · unfold source
    exact (L.batch.adapt_size P L.pool (fun i m => congrArg Row.body (L.stay i m)) i).trans (ite_eq_left h)
  · rw [L.stay i h]
    rfl

def Quotas (J : Groups g) (C : Plans L.source) : Prop :=
  ∀ i,(C i).count=J.amount i ∧ ∀ a,(C i).kind a=J.shape i

theorem choose (S : Program L.batch K w l (hostOrder n))
    (big : 1944*c≤w) (pos : 0<c) (small : 32768*c*j≤hostOrder n)
    {bad} {J} (h : L.Use bad J) :
    ∃ C : Plans L.source,(∀ i,(S.plans i).Allowed (C i)) ∧ L.Quotas J C := by
  have active (i) (positive : 0<J.amount i) :
      i∈richRows (hostOrder n) c (fun i => (L.source i).count) ∧ (L.batch.rows i).gone=[] := by
    have v := h.1 (J.active positive)
    have u := L.protected_source v
    refine ⟨List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ?_⟩,u.2⟩
    have old : hostOrder n≤1944*c*(P i).count :=
      of_decide_eq_true (List.mem_filter.mp (L.rich v)).2
    change hostOrder n≤1944*c*(L.source i).count
    rwa [u.1]
  have lim (i) : 3888*c*J.amount i≤hostOrder n := by
    apply Nat.le_trans _ small
    exact Nat.mul_le_mul (by omega) (Nat.le_trans (J.max_amount _) (Nat.le_of_eq h.2.1))
  obtain ⟨C,safe,e⟩ := S.selected L.source J.amount (fun i _ => J.shape i) big pos active lim
  exact ⟨C,safe,fun i => ⟨(e i).choose,(e i).choose_spec⟩⟩

end Deck
end BHPT.AtomPrep.Parity
