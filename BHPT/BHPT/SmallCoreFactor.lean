module
public import BHPT.SmallCorePay

@[expose] public section

/-! Bipartite capacities with parallel physical copies. A literal edge
claims either an unused slot at its left endpoint or a used slot at its
right endpoint. This reduction needs only finite Hall: all slots are
saturated by an exact total-size identity. -/
namespace BHPT.SmallCore

private theorem indicator_mass [DecidableEq α] (X : List α) (nd : X.Nodup) (x : α) :
    mass X (fun y => if x=y then 1 else 0) = (if x∈X then 1 else 0) := by
  induction X with
  | nil => simp [mass]
  | cons y X ih =>
    have nd' := List.nodup_cons.mp nd
    have h := ih nd'.2
    change (if x=y then 1 else 0) + mass X (fun y => if x=y then 1 else 0) = _
    rw [h]
    by_cases eq : x=y
    · subst y
      simp [nd'.1]
    · simp [eq]

/-- Counting each member of a duplicate-free label set exactly once. -/
theorem mass_bucket [DecidableEq α] (X : List α) (nd : X.Nodup)
    (L : List β) (key : β→α) :
    mass X (fun x => (bucket L key x).length) =
      (L.filter fun e => decide (key e∈X)).length := by
  induction L with
  | nil =>
    change mass X (fun _ => 0) = 0
    rw [mass_const,Nat.zero_mul]
  | cons e L ih =>
    have step : (fun x => (bucket (e::L) key x).length) =
        fun x => (if key e=x then 1 else 0)+(bucket L key x).length := by
      funext x
      by_cases eq : key e=x <;> simp [bucket,eq,Nat.add_comm]
    rw [step,mass_add,indicator_mass X nd,ih]
    by_cases h : key e∈X <;> simp [h,Nat.add_comm]

structure BipartiteCopies (l r p : Nat) where
  left : Fin p → Fin l
  right : Fin p → Fin r

namespace BipartiteCopies

variable {l r p : Nat} (G : BipartiteCopies l r p)

def leftDegree (x : Fin l) : Nat := (bucket (List.finRange p) G.left x).length

def crossing (X : List (Fin l)) (Y : List (Fin r)) : List (Fin p) :=
  (List.finRange p).filter fun e => decide (G.left e∈X ∧ G.right e∉Y)

abbrev Port (l r : Nat) := Sum (Fin l × Nat) (Fin r × Nat)

def Ports (a : Fin l → Nat) (b : Fin r → Nat) : List (Port l r) :=
  (slotsFor (List.finRange l) a).map Sum.inl ++ (slotsFor (List.finRange r) b).map Sum.inr

theorem port_lengths (a : Fin l → Nat) (b : Fin r → Nat) :
    (Ports a b).length = mass (List.finRange l) a + mass (List.finRange r) b := by
  simp [Ports,slots_length]

theorem port_inl_mem (a : Fin l → Nat) (b : Fin r → Nat) (s : Fin l × Nat) :
    Sum.inl s ∈ Ports a b ↔ s.2 < a s.1 := by
  simp [Ports,mem_slotsFor]

theorem port_inr_mem (a : Fin l → Nat) (b : Fin r → Nat) (s : Fin r × Nat) :
    Sum.inr s ∈ Ports a b ↔ s.2 < b s.1 := by
  simp [Ports,mem_slotsFor]

theorem ports_nodup (a : Fin l → Nat) (b : Fin r → Nat) : (Ports a b).Nodup := by
  unfold Ports
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · exact List.pairwise_map.mpr
      ((slots_nodup _ a (List.nodup_finRange _)).imp (fun ne h => ne (Sum.inl.inj h)))
  · exact List.pairwise_map.mpr
      ((slots_nodup _ b (List.nodup_finRange _)).imp (fun ne h => ne (Sum.inr.inj h)))
  · intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    intro eq
    cases eq

def admissible (e : Fin p) : Port l r → Prop
  | .inl s => G.left e = s.1
  | .inr s => G.right e = s.1

instance (e : Fin p) (s : Port l r) : Decidable (G.admissible e s) := by
  cases s <;> unfold admissible <;> infer_instance

def unused (k : Fin l → Nat) (x : Fin l) : Nat := G.leftDegree x - k x

structure PortMatching (k : Fin l → Nat) (j : Fin r → Nat) where
  assign : Fin p → Port l r
  legal : ∀ e, G.admissible e (assign e)
  within : ∀ e, assign e∈Ports (G.unused k) j
  injective : ∀ {e f}, assign e = assign f → e=f
  exhaustive : ∀ s ∈ Ports (G.unused k) j, ∃ e, assign e=s

/-- Sum the physically distinct left degrees over a queried subset. -/
theorem left_mass (X : List (Fin l)) (nd : X.Nodup) :
    mass X G.leftDegree =
      ((List.finRange p).filter fun e => decide (G.left e∈X)).length :=
  mass_bucket X nd _ G.left

theorem unused_mass (X : List (Fin l)) (k : Fin l → Nat)
    (room : ∀ x, k x ≤ G.leftDegree x) :
    mass X (G.unused k) + mass X k = mass X G.leftDegree := by
  rw [← mass_add]
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have hx := room x
  unfold unused
  omega

/-- The standard bipartite (k)-factor cuts realized as a perfect
matching of physical edge copies to these two kinds of port. -/
theorem book_ports (k : Fin l → Nat) (j : Fin r → Nat)
    (room : ∀ x, k x ≤ G.leftDegree x)
    (eq : mass (List.finRange l) k = mass (List.finRange r) j)
    (cut : ∀ X Y, X.Nodup → Y.Nodup →
      mass X k ≤ (G.crossing X Y).length + mass Y j) :
    Nonempty (G.PortMatching k j) := by
  let R := Ports (G.unused k) j
  let E := List.finRange p
  have rn : R.Nodup := ports_nodup _ _
  have en : E.Nodup := List.nodup_finRange _
  have exactMass : R.length = p := by
    have h := G.unused_mass (List.finRange l) k room
    rw [G.left_mass _ (List.nodup_finRange _)] at h
    have all : (List.finRange p).filter (fun e => decide (G.left e ∈ List.finRange l)) =
        List.finRange p := List.filter_eq_self.mpr (fun _ _ =>
          decide_eq_true (List.mem_finRange _))
    rw [all,List.length_finRange] at h
    change (Ports (G.unused k) j).length = _
    rw [port_lengths,← eq]
    exact h
  have hcut : Hall.CutCondition G.admissible E R := by
    intro S nd inside
    let X := (List.finRange l).filter fun x => S.any fun e => decide (G.left e=x)
    let Y := (List.finRange r).filter fun y => S.any fun e => decide (G.right e=y)
    have mx (x : Fin l) : x ∈ X ↔ ∃ e∈S,G.left e=x := by
      simp [X,List.any_eq_true]
    have my (y : Fin r) : y ∈ Y ↔ ∃ e∈S,G.right e=y := by
      simp [Y,List.any_eq_true]
    have xn : X.Nodup := (List.nodup_finRange _).filter _
    have yn : Y.Nodup := (List.nodup_finRange _).filter _
    have q := cut X Y xn yn
    have occupancy := G.unused_mass X k room
    let Z := (List.finRange p).filter fun e => decide (G.left e∈X)
    have degree : mass X G.leftDegree = Z.length := G.left_mass X xn
    let C := G.crossing X Y
    have fromC {e : Fin p} (he : e∈C) : G.left e∈X ∧ G.right e∉Y :=
      of_decide_eq_true (List.mem_filter.mp he).2
    have joined : (S++C).Nodup := by
      refine List.nodup_append.mpr ⟨nd,(List.nodup_finRange _).filter _,?_⟩
      intro e he f hf ne
      subst f
      exact (fromC hf).2 ((my _).mpr ⟨e,he,rfl⟩)
    have insideZ : S++C ⊆ Z := by
      intro e he
      refine List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ?_⟩
      rcases List.mem_append.mp he with hs | hc
      · exact (mx _).mpr ⟨e,hs,rfl⟩
      · exact (fromC hc).1
    have together := joined.length_le_of_subset insideZ
    rw [List.length_append] at together
    change S.length+C.length ≤ Z.length at together
    change mass X k ≤ C.length+mass Y j at q
    have available : S.length ≤ mass X (G.unused k)+mass Y j := by omega
    let O : List (Port l r) :=
      (slotsFor X (G.unused k)).map Sum.inl ++ (slotsFor Y j).map Sum.inr
    have on : O.Nodup := by
      refine List.nodup_append.mpr ⟨?_,?_,?_⟩
      · exact List.pairwise_map.mpr
          ((slots_nodup X _ xn).imp (fun ne h => ne (Sum.inl.inj h)))
      · exact List.pairwise_map.mpr
          ((slots_nodup Y _ yn).imp (fun ne h => ne (Sum.inr.inj h)))
      · intro x hx y hy
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        intro eq
        cases eq
    have openPorts : O ⊆ Hall.neighbors G.admissible S R := by
      intro t ht
      apply (Hall.mem_neighbors G.admissible).mpr
      rcases List.mem_append.mp ht with lt | rt
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp lt
        have h := (mem_slotsFor X (G.unused k) s).mp hs
        obtain ⟨e,he,left⟩ := (mx s.1).mp h.1
        exact ⟨(port_inl_mem _ _ _).mpr h.2,e,he,left⟩
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp rt
        have h := (mem_slotsFor Y j s).mp hs
        obtain ⟨e,he,right⟩ := (my s.1).mp h.1
        exact ⟨(port_inr_mem _ _ _).mpr h.2,e,he,right⟩
    have le := on.length_le_of_subset openPorts
    change ((slotsFor X (G.unused k)).map Sum.inl ++ (slotsFor Y j).map Sum.inr).length ≤ _ at le
    rw [List.length_append,List.length_map,List.length_map,slots_length,slots_length] at le
    exact Nat.le_trans available le
  obtain ⟨selected⟩ := Hall.solve G.admissible en rn hcut
  let f : Fin p → Port l r := fun e => selected.pick ⟨e,List.mem_finRange _⟩
  have legal (e : Fin p) := (selected.legal ⟨e,List.mem_finRange e⟩).2
  have within (e : Fin p) := (selected.legal ⟨e,List.mem_finRange e⟩).1
  have inj {e f' : Fin p} : f e=f f' → e=f' := fun h =>
    congrArg Subtype.val (selected.injective h)
  let L := E.map f
  have ndL : L.Nodup := List.pairwise_map.mpr (en.imp (fun ne eq => ne (inj eq)))
  have sub : L ⊆ R := by
    intro s hs
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hs
    exact within e
  have remaining := Hall.length_without rn ndL sub
  have whole : L.length = R.length := by simp [L,E,exactMass]
  have nobody : Hall.without R L = [] := List.length_eq_zero_iff.mp (by omega)
  refine ⟨⟨f,legal,within,inj,?_⟩⟩
  intro s hs
  have hin : s∈L := by
    by_cases h : s∈L
    · exact h
    · have hh := Hall.mem_without.mpr ⟨hs,h⟩
      rw [nobody] at hh
      exact False.elim (List.not_mem_nil hh)
  obtain ⟨e,_,he⟩ := List.mem_map.mp hin
  exact ⟨e,he⟩

namespace PortMatching

variable {G : BipartiteCopies l r p} {k : Fin l → Nat} {j : Fin r → Nat}
  (M : G.PortMatching k j)

def used (e : Fin p) : Bool :=
  match M.assign e with
  | .inl _ => false
  | .inr _ => true

def kept : List (Fin p) := (List.finRange p).filter M.used
def omitted : List (Fin p) := (List.finRange p).filter fun e => !M.used e

/-- Any duplicate-free set of actual booked ports has exactly its
cardinality in matched physical edge copies. -/
theorem quota_exact (L : List (Port l r)) (ln : L.Nodup)
    (inside : L ⊆ Ports (G.unused k) j) :
    ((List.finRange p).filter fun e => decide (M.assign e∈L)).length = L.length := by
  let E := (List.finRange p).filter fun e => decide (M.assign e∈L)
  have ndE : E.Nodup := (List.nodup_finRange _).filter _
  have ndM : (E.map M.assign).Nodup := List.pairwise_map.mpr
    (ndE.imp (fun ne eq => ne (M.injective eq)))
  have both (s : Port l r) : s ∈ E.map M.assign ↔ s∈L := by
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact of_decide_eq_true (List.mem_filter.mp he).2
    · intro hs
      obtain ⟨e,eq⟩ := M.exhaustive s (inside hs)
      exact List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (eq.symm ▸ hs)⟩,eq⟩
  have len := ((List.perm_ext_iff_of_nodup ndM ln).mpr both).length_eq
  simpa only [List.length_map] using len

theorem kept_right_exact (y : Fin r) :
    (bucket M.kept G.right y).length = j y := by
  let L : List (Port l r) := (List.range (j y)).map fun i => Sum.inr (y,i)
  have mem (s : Port l r) : s∈L ↔ ∃ i < j y, Sum.inr (y,i)=s := by simp [L]
  have nd : L.Nodup := List.pairwise_map.mpr (List.nodup_range.imp
    (fun ne eq => ne (congrArg Prod.snd (Sum.inr.inj eq))))
  have within : L ⊆ Ports (G.unused k) j := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := (mem s).mp hs
    exact (port_inr_mem _ _ _).mpr hi
  have h := M.quota_exact L nd within
  have filt : bucket M.kept G.right y =
      (List.finRange p).filter fun e => decide (M.assign e∈L) := by
    unfold bucket kept
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    cases eq : M.assign e with
    | inl s =>
      have no : Sum.inl s ∉ L := by simp [L]
      simp [used,eq,no]
    | inr s =>
      obtain ⟨z,i⟩ := s
      have right : G.right e=z := by
        have h := M.legal e
        rw [eq] at h
        exact h
      have full : i<j z := (port_inr_mem _ _ _).mp (eq ▸ M.within e)
      by_cases zY : z=y
      · have iFits : i<j y := by rw [← zY]; exact full
        have yes : Sum.inr (y,i)∈L := (mem _).mpr ⟨i,iFits,rfl⟩
        simp [used,eq,right,zY,yes]
      · have no : Sum.inr (z,i)∉L := by
          intro h
          obtain ⟨a,_,eq⟩ := (mem _).mp h
          exact zY (congrArg Prod.fst (Sum.inr.inj eq)).symm
        simp [used,eq,right,zY,no]
  rw [filt,h]
  simp [L]

theorem omitted_left_exact (x : Fin l) :
    (bucket M.omitted G.left x).length = G.unused k x := by
  let L : List (Port l r) := (List.range (G.unused k x)).map fun i => Sum.inl (x,i)
  have mem (s : Port l r) : s∈L ↔ ∃ i < G.unused k x, Sum.inl (x,i)=s := by simp [L]
  have nd : L.Nodup := List.pairwise_map.mpr (List.nodup_range.imp
    (fun ne eq => ne (congrArg Prod.snd (Sum.inl.inj eq))))
  have within : L ⊆ Ports (G.unused k) j := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := (mem s).mp hs
    exact (port_inl_mem _ _ _).mpr hi
  have h := M.quota_exact L nd within
  have filt : bucket M.omitted G.left x =
      (List.finRange p).filter fun e => decide (M.assign e∈L) := by
    unfold bucket omitted
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    cases eq : M.assign e with
    | inr s =>
      have no : Sum.inr s ∉ L := by simp [L]
      simp [used,eq,no]
    | inl s =>
      obtain ⟨z,i⟩ := s
      have left : G.left e=z := by
        have h := M.legal e
        rw [eq] at h
        exact h
      have full : i<G.unused k z := (port_inl_mem _ _ _).mp (eq ▸ M.within e)
      by_cases zX : z=x
      · have iFits : i<G.unused k x := by rw [← zX]; exact full
        have yes : Sum.inl (x,i)∈L := (mem _).mpr ⟨i,iFits,rfl⟩
        simp [used,eq,left,zX,yes]
      · have no : Sum.inl (z,i)∉L := by
          intro h
          obtain ⟨a,_,eq⟩ := (mem _).mp h
          exact zX (congrArg Prod.fst (Sum.inl.inj eq)).symm
        simp [used,eq,left,zX,no]
  rw [filt,h]
  simp [L]

theorem kept_left_exact (x : Fin l) (room : k x ≤ G.leftDegree x) :
    (bucket M.kept G.left x).length = k x := by
  have split := Graph.length_filter_split (bucket (List.finRange p) G.left x) M.used
  have first : (bucket (List.finRange p) G.left x).filter M.used =
      bucket M.kept G.left x := by
    simp [bucket,kept,List.filter_filter,Bool.and_comm]
  have second : (bucket (List.finRange p) G.left x).filter (fun e => !M.used e) =
      bucket M.omitted G.left x := by
    simp [bucket,omitted,List.filter_filter,Bool.and_comm]
  rw [first,second,M.omitted_left_exact x] at split
  change (bucket M.kept G.left x).length + G.unused k x = G.leftDegree x at split
  unfold unused at split
  omega

end PortMatching

structure Factor (k : Fin l → Nat) (j : Fin r → Nat) where
  copies : List (Fin p)
  unique : copies.Nodup
  leftExact : ∀ x, (bucket copies G.left x).length = k x
  rightExact : ∀ y, (bucket copies G.right y).length = j y

/-- The integral bipartite cut theorem, on edge identifiers and not on
a boolean adjacency matrix. Each parallel copy is a distinct resource. -/
theorem exact_factor (k : Fin l → Nat) (j : Fin r → Nat)
    (eq : mass (List.finRange l) k = mass (List.finRange r) j)
    (cut : ∀ X Y, X.Nodup → Y.Nodup →
      mass X k ≤ (G.crossing X Y).length + mass Y j) :
    Nonempty (G.Factor k j) := by
  have room (x : Fin l) : k x ≤ G.leftDegree x := by
    have raw := cut [x] [] (by simp) (by simp)
    simpa [mass,crossing,leftDegree,bucket] using raw
  obtain ⟨M⟩ := G.book_ports k j room eq cut
  exact ⟨⟨M.kept,(List.nodup_finRange _).filter _,
    fun x => M.kept_left_exact x (room x),M.kept_right_exact⟩⟩

/-- The regular version used by both variable blocks and spread donors. -/
theorem regular_factor {m p : Nat} (G : BipartiteCopies m m p) (d : Nat)
    (cut : ∀ X Y, X.Nodup → Y.Nodup →
      d*(X.length-Y.length) ≤ (G.crossing X Y).length) :
    Nonempty (G.Factor (fun _ => d) (fun _ => d)) := by
  apply G.exact_factor _ _ rfl
  intro X Y x y
  rw [mass_const,mass_const]
  have h := cut X Y x y
  by_cases le : X.length ≤ Y.length
  · exact Nat.le_trans (Nat.mul_le_mul_left d le) (Nat.le_add_left _ _)
  · have plus : (X.length-Y.length)+Y.length = X.length := by omega
    have equal := congrArg (fun x => d*x) plus
    rw [Nat.mul_add] at equal
    omega

end BipartiteCopies
end BHPT.SmallCore
