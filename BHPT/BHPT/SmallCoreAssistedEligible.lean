module
public import BHPT.SmallCoreAssistedSourcePrefix

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

private theorem partition_mass (L : List α) (test : α→Bool) (f : α→Nat) :
    mass L f=mass (L.filter test) f+mass (L.filter (fun u => !test u)) f := by
  induction L with
  | nil => rfl
  | cons u R ih =>
    cases h : test u <;> simp [h,mass] at * <;> omega

private theorem side_heavy (L : List α) (test : α→Bool) (f : α→Nat) :
    ∃ b : Bool,mass L f≤2*mass (L.filter (fun u => test u==b)) f := by
  have p := partition_mass L test f
  by_cases more : mass (L.filter test) f≤mass (L.filter (fun u => !test u)) f
  · refine ⟨false,?_⟩
    have eq : L.filter (fun u => test u==false)=L.filter (fun u => !test u) :=
      List.filter_congr (fun u _ => by cases test u <;> rfl)
    rw [eq]
    omega
  · refine ⟨true,?_⟩
    have eq : L.filter (fun u => test u==true)=L.filter test :=
      List.filter_congr (fun u _ => by cases test u <;> rfl)
    rw [eq]
    omega

/-- Remove original sites whose leaf weight is below K₀ or whose true
induced-core degree is too expensive. Then choose the larger original
bipartition class, and optionally the larger heavy/light subclass
specified by the inherited mixed strategy. -/
theorem eligible_independent (T : Tree) (root : Fin T.order) (n bound K q : Nat)
    (large : 2≤T.size) (size : n≤2*T.size) (boundPos : 0<bound)
    (core : T.coreLabels.length≤bound) (cost : T.coreGraph.edges.length≤bound)
    (tiny : 100*bound≤n) (Ktiny : 100*(K*bound)≤n)
    (below : ∀ x∈T.coreLabels,tipCount T x<q)
    (classify : Fin T.order→Bool) :
    ∃ L : List (Fin T.order),L.Nodup ∧ L⊆T.coreLabels ∧
      (∀ x∈L,∀ y∈L,¬T.graph.Adj x y) ∧
      (∀ x∈L,K≤tipCount T x ∧ tipCount T x<q ∧
        n*T.coreGraph.degree x≤100*bound*tipCount T x) ∧
      (∃ b : Bool,∀ x∈L,classify x=b) ∧ n≤10*mass L (tipCount T) := by
  classical
  let w := tipCount T
  let d := T.coreGraph.degree
  let L := T.coreLabels
  let C := fun x : Fin T.order => decide (K≤w x)
  let D := fun x : Fin T.order => decide (n*d x≤100*bound*w x)
  let X := L.filter C
  let Y := X.filter D
  have nd : L.Nodup := (List.nodup_finRange _).filter _
  have deg := T.coreGraph.degree_sum L nd (fun e h =>
    (((T.graph.mem_induce L e).mp h).2))
  have degreeTotal : mass L d≤2*bound := by
    change mass L d=2*T.coreGraph.edges.length at deg
    omega
  have peelWeight : mass (L.filter (fun u => !C u)) w≤K*bound := by
    let B := L.filter (fun u => !C u)
    have lose (x : Fin T.order) (xm : x∈B) : w x≤K := by
      have no : (!C x)=true := (List.mem_filter.mp xm).2
      change (!decide (K≤w x))=true at no
      have k : ¬K≤w x := by simpa using no
      omega
    have sums : mass B w≤mass B (fun _ => K) := DegreeLedger.sum_map_le B _ _ lose
    rw [mass_const] at sums
    have len : B.length≤bound := Nat.le_trans (List.length_filter_le _ _) core
    exact Nat.le_trans sums (Nat.mul_le_mul_left _ len)
  have degreeWeight : 50*mass (X.filter (fun u => !D u)) w≤n := by
    let B := X.filter (fun u => !D u)
    have px (x : Fin T.order) (xm : x∈B) : (100*bound)*w x≤n*d x := by
      have no : (!D x)=true := (List.mem_filter.mp xm).2
      change (!decide (n*d x≤100*bound*w x))=true at no
      have k : ¬n*d x≤100*bound*w x := by simpa using no
      omega
    have sum : mass B (fun x => (100*bound)*w x)≤mass B (fun x => n*d x) :=
      DegreeLedger.sum_map_le B _ _ px
    rw [mass_scale,mass_scale] at sum
    have subtotal : mass B d≤mass L d := by
      let G := X.filter (fun u => !D u)
      have h : mass X d=mass Y d+mass G d := partition_mass X D d
      have eq : mass L d=mass X d+mass (L.filter (fun u => !C u)) d := partition_mass L C d
      change mass G d≤mass L d
      omega
    have m := Nat.le_trans subtotal degreeTotal
    have t := Nat.mul_le_mul_left n m
    have all := Nat.le_trans sum t
    have factor : (100*bound)*mass B w=(2*bound)*(50*mass B w) := by
      simp only [←Nat.mul_assoc]
      rw [Nat.mul_comm (2*bound) 50,Nat.mul_assoc 50 2]
    rw [factor,Nat.mul_comm n (2*bound)] at all
    exact Nat.le_of_mul_le_mul_left all (by omega)
  have first := partition_mass L C w
  have second := partition_mass X D w
  have edgeSum : mass L w+T.coreGraph.edges.length=T.size := tip_partition T large
  have goodMass : 4*n≤10*mass Y w := by
    have a := peelWeight
    have b := degreeWeight
    change mass L w=mass X w+_ at first
    change mass X w=mass Y w+_ at second
    omega
  obtain ⟨sideId,fits⟩ := side_heavy Y (side T root) w
  let Z := Y.filter (fun u => side T root u==sideId)
  obtain ⟨classId,more⟩ := side_heavy Z classify w
  let R := Z.filter (fun u => classify u==classId)
  have yIn (u : Fin T.order) (um : u∈R) : u∈Y :=
    (List.mem_filter.mp (List.mem_filter.mp um).1).1
  have row (u : Fin T.order) (um : u∈R) : u∈L ∧ K≤w u ∧ n*d u≤100*bound*w u := by
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp (yIn u um)
    obtain ⟨l,k⟩ := List.mem_filter.mp h₁
    exact ⟨l,of_decide_eq_true k,of_decide_eq_true h₂⟩
  have sideEq (u : Fin T.order) (um : u∈R) : side T root u=sideId :=
    beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp um).1).2
  refine ⟨R,(((nd.filter _).filter _).filter _).filter _,fun _ h => (row _ h).1,?_,
    fun u um => ⟨(row u um).2.1,below u (row u um).1,(row u um).2.2⟩,
    ⟨classId,fun u um => beq_iff_eq.mp (List.mem_filter.mp um).2⟩,?_⟩
  · intro u um v vm edge
    obtain ⟨e,em,⟨a,b⟩|⟨a,b⟩⟩ := edge
    · exact original_edge_opposite_sides T root e em (a ▸ (b ▸ (sideEq u um).trans (sideEq v vm).symm))
    · exact original_edge_opposite_sides T root e em (a ▸ (b ▸ (sideEq v vm).trans (sideEq u um).symm))
  · change mass Y w≤2*mass Z w at fits
    change mass Z w≤2*mass R w at more
    change n≤10*mass R w
    omega

end BHPT.SmallCore.Assisted
